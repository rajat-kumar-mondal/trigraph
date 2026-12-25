// Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later
//! Changing a database by merging (design: docs/trigraph-merge.md).
//!
//! The old database O and a small database D built from the added files are read forward together, and the new
//! database N is written forward. Nothing is sorted again and no term is looked up by a hash: every registry is in
//! sorted order and an ID is a rank in it, so the way from old ranks to new ranks keeps their order, and a sorted
//! table stays sorted when its numbers go through that way.
//!
//! Held in memory: for each term of O and D the place it gets in N (4 bytes), the same for the keys of table 3,
//! and what the change itself needs (the triples that leave, the statements that are there twice).

use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::fs::{self, File};
use std::io::{BufReader, BufWriter, Read, Write};
use std::path::Path;
use std::time::Instant;

use super::{bits_for, put, varint, Col, FileStats, Merged, Sorter, Stats};
use crate::registry::*;
use crate::store::{Arr, Store, Table};
use crate::term::Term;

const DEAD: u32 = u32::MAX;
/// What `merge` answers when the change is one it does not do. The caller then builds the database anew.
pub const NOT_BY_MERGE: &str = "\u{0}not by merge";
/// Below this many statements a database is built anew: that takes no time, and writes the summary of small data.
const SMALL: u64 = 100_000;

/// The IDs of the new database: a datatype and the rank among the terms of that datatype.
struct Ids {
    starts: Vec<Vec<usize>>,
    nb: u32,
}

impl Ids {
    #[inline]
    fn of(&self, role: usize, place: u32) -> u64 {
        let s = &self.starts[role];
        let k = place as usize;
        let dt = s.partition_point(|x| *x <= k) - 1;
        ((dt as u64) << self.nb) | (k - s[dt] + 1) as u64
    }
}

/// The new ID of a term of O or D given by its ID there; None when the term is not in N. 0 (the default graph) stays.
#[inline]
fn moved(st: &Store, to: &[Vec<u32>], ids: &Ids, role: usize, id: u64) -> Option<u64> {
    if id == 0 {
        return Some(0);
    }
    match to[role][st.entry_of(role, id)] {
        DEAD => None,
        place => Some(ids.of(role, place)),
    }
}

/// A table reached through a registry entry, read forward: (entry, key index, key, value).
struct Two<'a> {
    t: &'a Table,
    entries: usize,
    started: bool,
    e: usize,
    i: usize,
    ie: usize,
    key_at: usize,
    key: u64,
    j: usize,
    je: usize,
}

impl<'a> Two<'a> {
    fn new(t: &'a Table, entries: usize) -> Two<'a> {
        Two { t, entries, started: false, e: 0, i: 0, ie: 0, key_at: 0, key: 0, j: 0, je: 0 }
    }

    fn next(&mut self) -> Option<(usize, usize, u64, u64)> {
        loop {
            if self.j < self.je {
                let v = self.t.vals.get(self.j);
                self.j += 1;
                return Some((self.e, self.key_at, self.key, v));
            }
            if self.i < self.ie {
                self.key_at = self.i;
                self.key = self.t.keys.get(self.i);
                (self.j, self.je) = self.t.values(self.i);
                self.i += 1;
                continue;
            }
            if self.started {
                self.e += 1;
            }
            self.started = true;
            if self.e >= self.entries {
                return None;
            }
            (self.i, self.ie) = self.t.keys_of(self.e);
        }
    }
}

/// Sorted rows that are to be left out: `has` is asked with rising rows.
struct Leave<const N: usize> {
    rows: Merged<N>,
    at: Option<[u64; N]>,
}

impl<const N: usize> Leave<N> {
    fn new(mut rows: Merged<N>) -> Leave<N> {
        let at = rows.next();
        Leave { rows, at }
    }

    fn has(&mut self, row: [u64; N]) -> bool {
        while self.at.is_some_and(|a| a < row) {
            self.at = self.rows.next();
        }
        self.at == Some(row)
    }
}

/// Reads two sorted streams together. Each key is given once, in order, with what each stream had under it.
fn join<K: Ord + Copy, A, B>(mut a: impl FnMut() -> Result<Option<(K, A)>, String>, mut b: impl FnMut() -> Result<Option<(K, B)>, String>,
                             mut f: impl FnMut(K, Option<A>, Option<B>) -> Result<(), String>) -> Result<(), String> {
    let (mut x, mut y) = (a()?, b()?);
    loop {
        let order = match (&x, &y) {
            (None, None) => return Ok(()),
            (Some(_), None) => Ordering::Less,
            (None, Some(_)) => Ordering::Greater,
            (Some(p), Some(q)) => p.0.cmp(&q.0),
        };
        match order {
            Ordering::Less => {
                let (k, v) = x.take().unwrap();
                f(k, Some(v), None)?;
                x = a()?;
            }
            Ordering::Greater => {
                let (k, v) = y.take().unwrap();
                f(k, None, Some(v))?;
                y = b()?;
            }
            Ordering::Equal => {
                let ((k, v), (_, w)) = (x.take().unwrap(), y.take().unwrap());
                f(k, Some(v), Some(w))?;
                x = a()?;
                y = b()?;
            }
        }
    }
}

/// A table reached through a registry entry, written forward (as the builder's write_two_level writes it).
struct TwoOut {
    start: Vec<u64>,
    keys: Col,
    offs: Col,
    vals: Col,
    last: Option<(u64, u64)>,
}

impl TwoOut {
    fn new(out: &Path, name: &str, entries: usize, id_wide: bool, offs_wide: bool) -> std::io::Result<TwoOut> {
        Ok(TwoOut {
            start: vec![0u64; entries + 1],
            keys: Col::new(out.join(format!("{name}.keys")), id_wide)?,
            offs: Col::new(out.join(format!("{name}.offs")), offs_wide)?,
            vals: Col::new(out.join(format!("{name}.vals")), id_wide)?,
            last: None,
        })
    }

    /// Adds a row; rows come sorted by (entry, key, value). Returns the index of the row's key.
    fn push(&mut self, entry: u64, key: u64, value: u64) -> std::io::Result<u64> {
        if self.last != Some((entry, key)) {
            self.keys.put(key)?;
            self.offs.put(self.vals.n)?;
            self.start[entry as usize + 1] += 1;
            self.last = Some((entry, key));
        }
        self.vals.put(value)?;
        Ok(self.keys.n - 1)
    }

    /// Closes the files; the number of keys.
    fn done(mut self, out: &Path, name: &str) -> std::io::Result<u64> {
        self.offs.put(self.vals.n)?;
        for e in 0..self.start.len() - 1 {
            self.start[e + 1] += self.start[e];
        }
        let n = self.keys.n;
        put(&out.join(format!("{name}.start")), self.start.iter().copied(), n > u32::MAX as u64)?;
        self.keys.done()?;
        self.offs.done()?;
        self.vals.done()?;
        Ok(n)
    }
}

/// One registry of O or D read forward: the entries that are in N, each with its List in N's graph numbers.
struct Terms<'a> {
    st: &'a Store,
    role: usize,
    k: usize,
    head: Option<(u8, u16, String)>,
    list: Vec<(u32, u32)>,
}

/// One role's registry files of N, written forward.
struct RoleOut {
    number: Col,
    prefix: BufWriter<File>,
    mask: BufWriter<File>,
    data: BufWriter<File>,
    dataoff: Col,
    lists: Col,
    listoff: Col,
    n: usize,
    written: u64,
    before: Vec<u8>,
    block: usize,
    per_dt: Vec<usize>,
    next_number: u64,
}

/// Changes the database `old` into a new one in `out`: without the statements of the graphs `gone` (and of the
/// default graph when `gone_default`), and with the statements of `delta`, a database built from the added files
/// with `build_after(.., Some(old))`. Err(NOT_BY_MERGE) when this change has to be made by building anew.
pub fn merge(old_dir: &Path, delta_dir: Option<&Path>, gone: &[Term], gone_default: bool, statements: &[[u64; 4]], out: &Path,
             sort_mb: usize) -> Result<Stats, String> {
    let io = |e: std::io::Error| e.to_string();
    let old = Store::open(old_dir)?;
    let delta = match delta_dir {
        Some(d) => Some(Store::open(d)?),
        None => None,
    };
    // TRIGRAPH_MERGE_FROM: another least size, for the checks (0: merge whatever the size)
    let small = std::env::var("TRIGRAPH_MERGE_FROM").ok().and_then(|v| v.parse::<u64>().ok()).unwrap_or(SMALL);
    if !old.named || old.quads < small || old.tg.is_none() {
        return Err(NOT_BY_MERGE.to_string());
    }
    let mut stats = Stats {
        lines: 0, quads: 0, repeated: 0, rejected: Vec::new(), role_terms: [0; 4], datatypes: 0, prefixes: 0,
        cross_terms: 0, triples: 0, table_keys: [0; 3], bytes: 0, id_bits: [0; 3], id_bytes: 0, text_grams: 0, seconds: Vec::new(),
        notes: crate::turtle::Notes::default(), files: Vec::new(), merged: true,
    };
    let t = Instant::now();
    let number_file = |dir: &Path, st: &Store, role: usize| Arr::open(&dir.join(format!("{}.number", ROLES[role])), None, Some(st.count(role)));

    // ---- 0. what the change itself needs

    // the graphs that go, by ID and by the number the Lists name them with (0: the default graph)
    let old_graph_numbers = number_file(old_dir, &old, GRAPH)?;
    let mut gone_ids: HashSet<u64> = HashSet::new();
    let mut gone_numbers: HashSet<u32> = HashSet::new();
    if gone_default {
        gone_ids.insert(0);
        gone_numbers.insert(0);
    }
    for g in gone {
        if let Some(id) = old.lookup(GRAPH, g) {
            gone_ids.insert(id);
            gone_numbers.insert(old_graph_numbers.get(old.entry_of(GRAPH, id)) as u32);
        }
    }
    // the single statements that go (graph, subject, predicate, object as IDs of O): those O has, in graphs that stay
    let mut statements: Vec<[u64; 4]> = statements.iter().copied()
        .filter(|q| !gone_ids.contains(&q[0]) && old.has_statement(q[0], q[1], q[2], q[3])).collect();
    statements.sort_unstable();
    statements.dedup();
    let statements = statements;
    let goes = |q: [u64; 4]| !statements.is_empty() && statements.binary_search(&q).is_ok();
    let number_of = |g: u64| if g == 0 { 0 } else { old_graph_numbers.get(old.entry_of(GRAPH, g)) as u32 };
    // what each term's List loses by them: (role, entry in O, graph number) -> statements
    let mut less: HashMap<(usize, u32, u32), u32> = HashMap::new();
    for q in &statements {
        let n = number_of(q[0]);
        for (role, id) in [(GRAPH, q[0]), (SUBJECT, q[1]), (PREDICATE, q[2]), (OBJECT, q[3])] {
            if id != 0 {
                *less.entry((role, old.entry_of(role, id) as u32, n)).or_insert(0) += 1;
            }
        }
    }
    let graphs_left = (0..old.count(GRAPH)).filter(|k| {
        let n = old_graph_numbers.get(*k) as u32;
        // (a graph all of whose statements go is gone too)
        !gone_numbers.contains(&n)
            && old.list_at(GRAPH, *k).iter().map(|(_, c)| *c as u64).sum::<u64>() > less.get(&(GRAPH, *k as u32, n)).copied().unwrap_or(0) as u64
    }).count();
    if graphs_left + delta.as_ref().map_or(0, |d| d.count(GRAPH)) == 0 {
        return Err(NOT_BY_MERGE.to_string()); // no named graph would be left: such a database is laid out otherwise
    }
    // the numbers of D's graphs in N: a graph O has keeps its number there, a new one gets the next free number
    let mut highest_number = (0..old.count(GRAPH)).map(|k| old_graph_numbers.get(k)).max().unwrap_or(0);
    let mut delta_graph_number: HashMap<u32, u32> = HashMap::from([(0, 0)]);
    let mut new_graph_number: Vec<u64> = Vec::new(); // for each graph entry of D: its number in N
    if let (Some(d), Some(dir)) = (&delta, delta_dir) {
        let numbers = number_file(dir, d, GRAPH)?;
        for k in 0..d.count(GRAPH) {
            let term = d.term(GRAPH, d.id_at(GRAPH, k));
            // a graph O has keeps its number, also when it is emptied here and filled again from D
            let n = match old.lookup(GRAPH, &term) {
                Some(id) => old_graph_numbers.get(old.entry_of(GRAPH, id)),
                None => {
                    highest_number += 1;
                    highest_number
                }
            };
            new_graph_number.push(n);
            delta_graph_number.insert(numbers.get(k) as u32, n as u32);
        }
    }
    fs::create_dir_all(out).map_err(io)?;
    let tmp = out.join("build-tmp");
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).map_err(io)?;
    let cap = |numbers: usize| (sort_mb.max(16) << 20) / 5 / (numbers * 8);

    // R: the triples that leave the union of all graphs. A triple of a graph that goes stays when a graph that
    // stays has it too; the subject's List says which graphs can.
    let number_to_id = |n: u32| if n == 0 { Some(0) } else { old.graph_numbers.get(&n).copied() };
    let mut leave2: Sorter<3> = Sorter::new(&tmp, "leave2", cap(3)); // subject, predicate, object: the order of table 2
    let mut leave3: Sorter<3> = Sorter::new(&tmp, "leave3", cap(3)); // predicate, object, subject: the order of table 3
    let mut removed = 0u64;
    {
        let mut ids: Vec<u64> = gone_ids.iter().copied().collect();
        ids.sort_unstable();
        for g in ids {
            let (lo, hi) = old.graph_keys(g);
            for k in lo..hi {
                let (s, p) = old.graph_key(k);
                let elsewhere: Vec<u64> = old.list(SUBJECT, s).iter().filter(|(n, _)| !gone_numbers.contains(n))
                    .filter_map(|(n, _)| number_to_id(*n)).collect();
                let (a, b) = old.graph_values(k);
                for j in a..b {
                    let o = old.graph_value(j);
                    removed += 1;
                    if !elsewhere.iter().any(|g2| old.in_graph(*g2, s, p, o) && !goes([*g2, s, p, o])) {
                        leave2.push([s, p, o]).map_err(io)?;
                        leave3.push([p, o, s]).map_err(io)?;
                    }
                }
            }
        }
        // the single statements: the triple leaves the union when no other graph that stays keeps it
        for &[g, s, p, o] in &statements {
            removed += 1;
            let kept_elsewhere = old.list(SUBJECT, s).iter().filter(|(n, _)| !gone_numbers.contains(n))
                .filter_map(|(n, _)| number_to_id(*n))
                .any(|g2| g2 != g && old.in_graph(g2, s, p, o) && !goes([g2, s, p, o]));
            if !kept_elsewhere {
                leave2.push([s, p, o]).map_err(io)?;
                leave3.push([p, o, s]).map_err(io)?;
            }
        }
    }
    // The statements of D that O has already in a graph that stays: they are in N once, so the Lists count them once.
    let mut twice: HashMap<(usize, u32, u32), u32> = HashMap::new(); // (role, entry in O, graph number) -> how often too many
    let mut repeated = 0u64;
    if let Some(d) = &delta {
        let mut known: Vec<Vec<u64>> = (0..4).map(|role| vec![u64::MAX; d.count(role)]).collect(); // entry of D -> ID in O (0: not there)
        d.each_quad(&mut |g, s, p, o| {
            let mut there = [0u64; 4];
            for (i, (role, id)) in [(GRAPH, g), (SUBJECT, s), (PREDICATE, p), (OBJECT, o)].into_iter().enumerate() {
                if role == GRAPH && id == 0 {
                    continue;
                }
                let at = d.entry_of(role, id);
                if known[role][at] == u64::MAX {
                    known[role][at] = old.lookup(role, &d.term(role, id)).unwrap_or(0);
                }
                if known[role][at] == 0 {
                    return Ok(());
                }
                there[i] = known[role][at];
            }
            if !gone_ids.contains(&there[0]) && old.in_graph(there[0], there[1], there[2], there[3]) && !goes(there) {
                repeated += 1;
                let n = if there[0] == 0 { 0 } else { old_graph_numbers.get(old.entry_of(GRAPH, there[0])) as u32 };
                for (role, id) in [(GRAPH, there[0]), (SUBJECT, there[1]), (PREDICATE, there[2]), (OBJECT, there[3])] {
                    if id != 0 {
                        *twice.entry((role, old.entry_of(role, id) as u32, n)).or_insert(0) += 1;
                    }
                }
            }
            Ok(())
        })?;
    }
    stats.seconds.push(("what the change needs", t.elapsed().as_secs_f64()));

    // ---- 1. the registries: all four roles of O and of D read forward at once
    let t = Instant::now();
    let datatypes = delta.as_ref().map_or(&old.datatypes, |d| &d.datatypes);
    if datatypes.names.len() < old.datatypes.names.len() || datatypes.names[..old.datatypes.names.len()] != old.datatypes.names[..] {
        return Err("the added files were not built after this database (their datatypes are numbered otherwise)".to_string());
    }
    let kinds: Vec<SortKind> = (0..256).map(|d| datatypes.kind(d as u8)).collect();
    let prefixes = &old.prefixes.list;
    let ptext = |p: u16| if p == 0 { "" } else { prefixes[p as usize - 1].as_str() };
    let order = |a: &(u8, u16, String), b: &(u8, u16, String)| -> Ordering {
        a.0.cmp(&b.0).then_with(|| {
            if a.0 == DT_IRI {
                compare_split((ptext(a.1), &a.2), (ptext(b.1), &b.2))
            } else {
                compare_data(kinds[a.0 as usize], (&a.2, a.1), (&b.2, b.1))
            }
        })
    };
    // readers 0 to 3: the roles of O; 4 to 7: the roles of D
    let mut readers: Vec<Option<Terms>> = (0..8).map(|i| {
        let st = if i < 4 { Some(&old) } else { delta.as_ref() };
        st.map(|st| Terms { st, role: i % 4, k: 0, head: None, list: Vec::new() })
    }).collect();
    let mut to_old: Vec<Vec<u32>> = (0..4).map(|role| vec![DEAD; old.count(role)]).collect();
    let mut to_delta: Vec<Vec<u32>> = (0..4).map(|role| vec![DEAD; delta.as_ref().map_or(0, |d| d.count(role))]).collect();
    // Reads on to the next entry that is in N. For O that is one whose List still names a graph that stays.
    let step = |r: &mut Terms, from_old: bool| {
        r.head = None;
        while r.k < r.st.count(r.role) {
            let mut list = r.st.list_at(r.role, r.k);
            if from_old {
                list.retain(|(g, _)| !gone_numbers.contains(g));
                if !less.is_empty() {
                    for pair in list.iter_mut() {
                        if let Some(n) = less.get(&(r.role, r.k as u32, pair.0)) {
                            pair.1 = pair.1.saturating_sub(*n);
                        }
                    }
                    list.retain(|(_, c)| *c > 0);
                }
            } else {
                for pair in list.iter_mut() {
                    pair.0 = delta_graph_number.get(&pair.0).copied().unwrap_or(pair.0);
                }
            }
            if !list.is_empty() {
                r.head = Some(r.st.entry_parts(r.role, r.k));
                r.list = list;
                return;
            }
            r.k += 1;
        }
    };
    for (i, r) in readers.iter_mut().enumerate() {
        if let Some(r) = r {
            step(r, i < 4);
        }
    }
    let old_numbers: Vec<Arr> = (0..4).map(|role| number_file(old_dir, &old, role)).collect::<Result<_, _>>()?;
    // a List has a pair for each graph a term is in: never more pairs in a role than there are statements
    let lists_wide = old.quads + delta.as_ref().map_or(0, |d| d.quads) > u32::MAX as u64;
    let mut outs: Vec<RoleOut> = Vec::new();
    for role in 0..4 {
        let name = ROLES[role];
        let p = |ext: &str| out.join(format!("{name}.{ext}"));
        let data_most = old.data_bytes(role) as u64 + delta.as_ref().map_or(0, |d| d.data_bytes(role) as u64);
        let highest = (0..old.count(role)).map(|k| old_numbers[role].get(k)).max().unwrap_or(0);
        outs.push(RoleOut {
            number: Col::new(p("number"), false).map_err(io)?,
            prefix: BufWriter::with_capacity(1 << 16, File::create(p("prefix")).map_err(io)?),
            mask: BufWriter::with_capacity(1 << 16, File::create(p("roles")).map_err(io)?),
            data: BufWriter::with_capacity(1 << 20, File::create(p("data")).map_err(io)?),
            dataoff: Col::new(p("dataoff"), 2 * data_most + (16 << 20) > u32::MAX as u64).map_err(io)?,
            lists: Col::new(p("lists"), false).map_err(io)?,
            listoff: Col::new(p("listoff"), lists_wide).map_err(io)?,
            n: 0, written: 0, before: Vec::new(), block: front_block(role), per_dt: vec![0; 256],
            next_number: if role == GRAPH { 0 } else { highest },
        });
    }
    // the cross rows, as places for now: an ID needs the number of terms of each datatype, known at the end
    let mut cross_tmp: Vec<Option<BufWriter<File>>> = (0..16).map(|_| None).collect();
    let mut shared = [0usize; 16];
    let mut piece: Vec<u8> = Vec::new();
    loop {
        // the smallest term any reader stands at
        let mut least: Option<usize> = None;
        for i in 0..8 {
            if let Some(h) = readers[i].as_ref().and_then(|r| r.head.as_ref()) {
                let smaller = match least {
                    None => true,
                    Some(l) => order(h, readers[l].as_ref().unwrap().head.as_ref().unwrap()) == Ordering::Less,
                };
                if smaller {
                    least = Some(i);
                }
            }
        }
        let Some(least) = least else { break };
        let term = readers[least].as_ref().unwrap().head.clone().unwrap();
        let at: Vec<bool> = (0..8).map(|i| {
            readers[i].as_ref().and_then(|r| r.head.as_ref()).is_some_and(|h| order(h, &term) == Ordering::Equal)
        }).collect();
        let in_role: Vec<bool> = (0..4).map(|role| at[role] || at[role + 4]).collect();
        let roles_in = in_role.iter().filter(|x| **x).count();
        let mask: u8 = if roles_in > 1 { (0..4).filter(|r| in_role[*r]).map(|r| 1u8 << r).sum() } else { 0 };
        if roles_in > 1 {
            stats.cross_terms += 1;
        }
        let mut places = [DEAD; 4];
        for role in 0..4 {
            if !in_role[role] {
                continue;
            }
            let w = &mut outs[role];
            let place = w.n as u32;
            places[role] = place;
            // its number: the one it has in O; for a new term the next one, for a new graph the one worked out before
            let number = if at[role] {
                let k = readers[role].as_ref().unwrap().k;
                to_old[role][k] = place;
                old_numbers[role].get(k)
            } else if role == GRAPH {
                new_graph_number[readers[4].as_ref().unwrap().k]
            } else {
                w.next_number += 1;
                w.next_number
            };
            if at[role + 4] {
                to_delta[role][readers[role + 4].as_ref().unwrap().k] = place;
            }
            w.number.put(number).map_err(io)?;
            w.prefix.write_all(&term.1.to_le_bytes()).map_err(io)?;
            w.mask.write_all(&[mask]).map_err(io)?;
            // Data, front coded as the builder does it
            let bytes = term.2.as_bytes();
            piece.clear();
            if w.n % w.block == 0 {
                w.dataoff.put(w.written).map_err(io)?;
                varint(&mut piece, bytes.len() as u64);
                piece.extend_from_slice(bytes);
            } else {
                let same = w.before.iter().zip(bytes).take_while(|(a, b)| a == b).count();
                varint(&mut piece, same as u64);
                varint(&mut piece, (bytes.len() - same) as u64);
                piece.extend_from_slice(&bytes[same..]);
            }
            w.data.write_all(&piece).map_err(io)?;
            w.written += piece.len() as u64;
            w.before.clear();
            w.before.extend_from_slice(bytes);
            // its List: what O has of it in the graphs that stay, and what D has, a statement of both counted once
            let mut list: Vec<(u32, u32)> = Vec::new();
            for side in [role, role + 4] {
                if at[side] {
                    for (g, c) in &readers[side].as_ref().unwrap().list {
                        match list.iter_mut().find(|(g2, _)| g2 == g) {
                            Some(pair) => pair.1 += c,
                            None => list.push((*g, *c)),
                        }
                    }
                }
            }
            if at[role] && at[role + 4] && !twice.is_empty() {
                let k = readers[role].as_ref().unwrap().k as u32;
                for pair in list.iter_mut() {
                    if let Some(n) = twice.get(&(role, k, pair.0)) {
                        pair.1 -= n;
                    }
                }
            }
            list.sort_unstable();
            w.listoff.put(w.lists.n / 2).map_err(io)?;
            for (g, c) in list {
                w.lists.put(g as u64).map_err(io)?;
                w.lists.put(c as u64).map_err(io)?;
            }
            w.per_dt[term.0 as usize] += 1;
            w.n += 1;
        }
        if roles_in > 1 {
            for from in 0..4 {
                for to in 0..4 {
                    if from != to && in_role[from] && in_role[to] {
                        let f = &mut cross_tmp[from * 4 + to];
                        if f.is_none() {
                            *f = Some(BufWriter::with_capacity(1 << 16, File::create(tmp.join(format!("cross{from}{to}"))).map_err(io)?));
                        }
                        let f = f.as_mut().unwrap();
                        f.write_all(&places[from].to_le_bytes()).and_then(|_| f.write_all(&places[to].to_le_bytes())).map_err(io)?;
                        shared[from * 4 + to] += 1;
                    }
                }
            }
        }
        for i in 0..8 {
            if at[i] {
                let r = readers[i].as_mut().unwrap();
                r.k += 1;
                step(r, i < 4);
            }
        }
    }
    drop(readers);
    let mut starts: Vec<Vec<usize>> = Vec::new();
    let mut n_of = [0usize; 4];
    for (role, mut w) in outs.into_iter().enumerate() {
        w.dataoff.put(w.written).map_err(io)?;
        w.listoff.put(w.lists.n / 2).map_err(io)?;
        w.prefix.flush().map_err(io)?;
        w.mask.flush().map_err(io)?;
        w.data.flush().map_err(io)?;
        w.number.done().map_err(io)?;
        w.dataoff.done().map_err(io)?;
        w.lists.done().map_err(io)?;
        w.listoff.done().map_err(io)?;
        let mut at = vec![0usize; 257];
        for dt in 0..256 {
            at[dt + 1] = at[dt] + w.per_dt[dt];
        }
        put(&out.join(format!("{}.bynumoff", ROLES[role])), at.iter().map(|x| *x as u64), true).map_err(io)?;
        n_of[role] = w.n;
        starts.push(at);
    }
    let most = starts.iter().flat_map(|s| (0..256).map(|d| (s[d + 1] - s[d]) as u64)).max().unwrap_or(1);
    let max_dt = datatypes.names.len() as u64 - 1;
    let nb = bits_for(most);
    let wide = bits_for(max_dt) + nb > 32;
    stats.id_bits = [bits_for(max_dt), nb, bits_for(prefixes.len() as u64)];
    stats.id_bytes = if wide { 8 } else { 4 };
    let ids = Ids { starts, nb };
    // the cross files: for a term of one role its ID in another, dense or as pairs, as the builder chooses
    for from in 0..4 {
        for to in 0..4 {
            let Some(mut f) = cross_tmp[from * 4 + to].take() else { continue };
            f.flush().map_err(io)?;
            drop(f);
            let path = tmp.join(format!("cross{from}{to}"));
            let mut r = BufReader::with_capacity(1 << 16, File::open(&path).map_err(io)?);
            let mut row = [0u8; 8];
            let name = format!("cross.{}{}", &ROLES[from][..1], &ROLES[to][..1]);
            let n = n_of[from];
            let mut next_row = |r: &mut BufReader<File>| -> Result<Option<(u64, u64)>, String> {
                match r.read_exact(&mut row) {
                    Ok(()) => Ok(Some((u32::from_le_bytes(row[..4].try_into().unwrap()) as u64,
                                       ids.of(to, u32::from_le_bytes(row[4..].try_into().unwrap()))))),
                    Err(e) if e.kind() == std::io::ErrorKind::UnexpectedEof => Ok(None),
                    Err(e) => Err(e.to_string()),
                }
            };
            if shared[from * 4 + to] * 8 >= n {
                let mut dense = Col::new(out.join(format!("{name}.dense")), wide).map_err(io)?;
                let mut next = 0u64;
                while let Some((p, id)) = next_row(&mut r)? {
                    while next < p {
                        dense.put(0).map_err(io)?;
                        next += 1;
                    }
                    dense.put(id).map_err(io)?;
                    next = p + 1;
                }
                while next < n as u64 {
                    dense.put(0).map_err(io)?;
                    next += 1;
                }
                dense.done().map_err(io)?;
            } else {
                let mut sparse = Col::new(out.join(format!("{name}.pairs")), true).map_err(io)?;
                while let Some((p, id)) = next_row(&mut r)? {
                    sparse.put(p).map_err(io)?;
                    sparse.put(id).map_err(io)?;
                }
                sparse.done().map_err(io)?;
            }
            let _ = fs::remove_file(path);
        }
    }
    stats.seconds.push(("registries", t.elapsed().as_secs_f64()));

    // ---- 2. the text index: each trigram's entries of O, through the way, and of D
    let t = Instant::now();
    {
        let gaps = |bytes: &[u8], to: &[u32], into: &mut Vec<u32>| {
            let (mut at, mut entry) = (0usize, 0u64);
            while at < bytes.len() {
                let (mut gap, mut shift) = (0u64, 0);
                loop {
                    let b = bytes[at];
                    at += 1;
                    gap |= ((b & 0x7f) as u64) << shift;
                    if b & 0x80 == 0 || at >= bytes.len() {
                        break;
                    }
                    shift += 7;
                }
                entry += gap;
                if to[entry as usize] != DEAD {
                    into.push(to[entry as usize]);
                }
            }
        };
        fn side(st: Option<&Store>) -> Option<(&Arr, &Arr, &crate::store::Bytes, usize)> {
            st.and_then(|s| s.text.as_ref()).map(|(keys, offs, post)| (keys, offs, post, keys.len()))
        }
        let (a, b) = (side(Some(&old)), side(delta.as_ref()));
        let most = a.as_ref().map_or(0, |x| x.1.get(x.3)) + b.as_ref().map_or(0, |x| x.1.get(x.3));
        let mut keys = Col::new(out.join("text.keys"), true).map_err(io)?;
        let mut offs = Col::new(out.join("text.offs"), 2 * most > u32::MAX as u64).map_err(io)?;
        let mut post = BufWriter::with_capacity(1 << 20, File::create(out.join("text.post")).map_err(io)?);
        let (mut i, mut j, mut written) = (0usize, 0usize, 0u64);
        let (na, nb_) = (a.as_ref().map_or(0, |x| x.3), b.as_ref().map_or(0, |x| x.3));
        let mut places: Vec<u32> = Vec::new();
        let mut list: Vec<u8> = Vec::new();
        while i < na || j < nb_ {
            let ka = if i < na { Some(a.as_ref().unwrap().0.get(i)) } else { None };
            let kb = if j < nb_ { Some(b.as_ref().unwrap().0.get(j)) } else { None };
            let key = match (ka, kb) {
                (Some(x), Some(y)) => x.min(y),
                (Some(x), None) => x,
                (None, Some(y)) => y,
                (None, None) => unreachable!(),
            };
            places.clear();
            if ka == Some(key) {
                let (_, o, p, _) = a.as_ref().unwrap();
                gaps(p.get(o.get(i) as usize, o.get(i + 1) as usize), &to_old[OBJECT], &mut places);
                i += 1;
            }
            let first_of_b = places.len();
            if kb == Some(key) {
                let (_, o, p, _) = b.as_ref().unwrap();
                gaps(p.get(o.get(j) as usize, o.get(j + 1) as usize), &to_delta[OBJECT], &mut places);
                j += 1;
            }
            if first_of_b > 0 && first_of_b < places.len() {
                places.sort_unstable();
                places.dedup();
            }
            if places.is_empty() {
                continue;
            }
            list.clear();
            let mut last = 0u32;
            for p in &places {
                varint(&mut list, (*p - last) as u64);
                last = *p;
            }
            keys.put(key).map_err(io)?;
            offs.put(written).map_err(io)?;
            post.write_all(&list).map_err(io)?;
            written += list.len() as u64;
            stats.text_grams += 1;
        }
        offs.put(written).map_err(io)?;
        post.flush().map_err(io)?;
        keys.done().map_err(io)?;
        offs.done().map_err(io)?;
    }
    stats.seconds.push(("text index", t.elapsed().as_secs_f64()));

    // ---- 3. the tables
    let t = Instant::now();
    let empty: Vec<Vec<u32>> = vec![Vec::new(); 4];
    let (ns, np, no) = (n_of[SUBJECT], n_of[PREDICATE], n_of[OBJECT]);
    let triples_most = old.triples + delta.as_ref().map_or(0, |d| d.triples);
    let quads_most = old.quads + delta.as_ref().map_or(0, |d| d.quads);
    let offs_wide = triples_most > u32::MAX as u64;
    let lost = || "a statement that stays names a term that does not; the database is damaged".to_string();

    // table 2, by subject, predicate, object. A key of O that loses all its objects and gets none from D dies: it is
    // noted for table 1, which holds each (predicate, subject) once.
    let mut dead_keys: Sorter<2> = Sorter::new(&tmp, "deadkeys", cap(2)); // (place of the predicate, new ID of the subject)
    {
        let mut leave = Leave::new(leave2.finish().map_err(io)?);
        let mut a = Two::new(&old.t2, old.count(SUBJECT));
        let mut key_of_a: Option<(usize, u64)> = None; // the key of O being read: subject entry and predicate ID
        let mut key_gave = true;
        let mut candidates: Vec<(usize, u64)> = Vec::new();
        let mut from_old = || -> Result<Option<([u64; 3], ())>, String> {
            loop {
                let Some((e, _, p, o)) = a.next() else {
                    if !key_gave {
                        candidates.push(key_of_a.unwrap());
                    }
                    key_gave = true;
                    return Ok(None);
                };
                if key_of_a != Some((e, p)) {
                    if !key_gave {
                        candidates.push(key_of_a.unwrap());
                    }
                    key_of_a = Some((e, p));
                    key_gave = false;
                }
                let s = old.id_at(SUBJECT, e);
                if leave.has([s, p, o]) {
                    continue;
                }
                key_gave = true;
                let place = to_old[SUBJECT][e];
                if place == DEAD {
                    return Err(lost());
                }
                return Ok(Some(([place as u64, moved(&old, &to_old, &ids, PREDICATE, p).ok_or_else(lost)?,
                                 moved(&old, &to_old, &ids, OBJECT, o).ok_or_else(lost)?], ())));
            }
        };
        let mut b = delta.as_ref().map(|d| Two::new(&d.t2, d.count(SUBJECT)));
        let mut from_delta = || -> Result<Option<([u64; 3], ())>, String> {
            let (Some(d), Some(b)) = (delta.as_ref(), b.as_mut()) else { return Ok(None) };
            match b.next() {
                None => Ok(None),
                Some((e, _, p, o)) => Ok(Some(([to_delta[SUBJECT][e] as u64, moved(d, &to_delta, &ids, PREDICATE, p).ok_or_else(lost)?,
                                               moved(d, &to_delta, &ids, OBJECT, o).ok_or_else(lost)?], ()))),
            }
        };
        let mut w = TwoOut::new(out, "table2", ns, wide, offs_wide).map_err(io)?;
        let mut triples = 0u64;
        join(&mut from_old, &mut from_delta, |row, _, _| {
            triples += 1;
            w.push(row[0], row[1], row[2]).map(|_| ()).map_err(io)
        })?;
        stats.triples = triples;
        stats.table_keys[1] = w.done(out, "table2").map_err(io)? as usize;
        // a key noted as dead is alive after all when D has it
        for (e, p) in candidates {
            let place = to_old[SUBJECT][e];
            if place == DEAD {
                continue; // the subject itself is gone
            }
            if to_old[PREDICATE][old.entry_of(PREDICATE, p)] == DEAD {
                continue;
            }
            let in_delta = delta.as_ref().is_some_and(|d| {
                match (d.lookup(SUBJECT, &old.term(SUBJECT, old.id_at(SUBJECT, e))), d.lookup(PREDICATE, &old.term(PREDICATE, p))) {
                    (Some(s2), Some(p2)) => d.any(Some(s2), Some(p2), None),
                    _ => false,
                }
            });
            if !in_delta {
                dead_keys.push([to_old[PREDICATE][old.entry_of(PREDICATE, p)] as u64, ids.of(SUBJECT, place)]).map_err(io)?;
            }
        }
    }

    // table 3, by predicate, object, subject. Each key of O and of D gets the place of its key in N, for table 4.
    let mut keys3_old: Vec<u32> = vec![DEAD; old.t3.keys.len()];
    let mut keys3_delta: Vec<u32> = vec![DEAD; delta.as_ref().map_or(0, |d| d.t3.keys.len())];
    {
        let mut leave = Leave::new(leave3.finish().map_err(io)?);
        let mut a = Two::new(&old.t3, old.count(PREDICATE));
        let mut from_old = || -> Result<Option<([u64; 3], usize)>, String> {
            loop {
                let Some((e, key_at, o, s)) = a.next() else { return Ok(None) };
                if leave.has([old.id_at(PREDICATE, e), o, s]) {
                    continue;
                }
                let place = to_old[PREDICATE][e];
                if place == DEAD {
                    return Err(lost());
                }
                return Ok(Some(([place as u64, moved(&old, &to_old, &ids, OBJECT, o).ok_or_else(lost)?,
                                 moved(&old, &to_old, &ids, SUBJECT, s).ok_or_else(lost)?], key_at)));
            }
        };
        let mut b = delta.as_ref().map(|d| Two::new(&d.t3, d.count(PREDICATE)));
        let mut from_delta = || -> Result<Option<([u64; 3], usize)>, String> {
            let (Some(d), Some(b)) = (delta.as_ref(), b.as_mut()) else { return Ok(None) };
            match b.next() {
                None => Ok(None),
                Some((e, key_at, o, s)) => Ok(Some(([to_delta[PREDICATE][e] as u64, moved(d, &to_delta, &ids, OBJECT, o).ok_or_else(lost)?,
                                                    moved(d, &to_delta, &ids, SUBJECT, s).ok_or_else(lost)?], key_at))),
            }
        };
        let mut w = TwoOut::new(out, "table3", np, wide, offs_wide).map_err(io)?;
        join(&mut from_old, &mut from_delta, |row, x, y| {
            let key = w.push(row[0], row[1], row[2]).map_err(io)?;
            if key >= DEAD as u64 {
                return Err(NOT_BY_MERGE.to_string());
            }
            if let Some(k) = x {
                keys3_old[k] = key as u32;
            }
            if let Some(k) = y {
                keys3_delta[k] = key as u32;
            }
            Ok(())
        })?;
        stats.table_keys[2] = w.done(out, "table3").map_err(io)? as usize;
    }
    let keys3 = stats.table_keys[2] as u64;
    stats.table_keys[0] = np;

    // Reads the entries of one role of O and of D in the order of N: (place in N, entry in O, entry in D).
    let both = |role: usize| {
        let (a, b) = (&to_old[role], if delta.is_some() { &to_delta[role] } else { &empty[role] });
        let (mut i, mut j) = (0usize, 0usize);
        std::iter::from_fn(move || {
            while i < a.len() && a[i] == DEAD {
                i += 1;
            }
            let (x, y) = (a.get(i).copied(), b.get(j).copied());
            match (x, y) {
                (None, None) => None,
                (Some(p), Some(q)) if p == q => {
                    i += 1;
                    j += 1;
                    Some((p, Some(i - 1), Some(j - 1)))
                }
                (Some(p), q) if q.is_none_or(|q| p < q) => {
                    i += 1;
                    Some((p, Some(i - 1), None))
                }
                (_, Some(q)) => {
                    j += 1;
                    Some((q, None, Some(j - 1)))
                }
                _ => None,
            }
        })
    };

    // table 4: for each object its predicates, each with the place of that (predicate, object) key in table 3
    {
        let mut start = vec![0u64; no + 1];
        let mut vals = Col::new(out.join("table4.vals"), wide).map_err(io)?;
        let mut at = Col::new(out.join("table4.at"), keys3 > u32::MAX as u64).map_err(io)?;
        let mut rows: Vec<(u64, u32)> = Vec::new();
        for (place, in_old, in_delta) in both(OBJECT) {
            rows.clear();
            if let Some(k) = in_old {
                for j in old.t4start.get(k) as usize..old.t4start.get(k + 1) as usize {
                    let key = keys3_old[old.t4at.get(j) as usize];
                    if key != DEAD {
                        rows.push((moved(&old, &to_old, &ids, PREDICATE, old.t4vals.get(j)).ok_or_else(lost)?, key));
                    }
                }
            }
            let first_of_delta = rows.len();
            if let (Some(k), Some(d)) = (in_delta, delta.as_ref()) {
                for j in d.t4start.get(k) as usize..d.t4start.get(k + 1) as usize {
                    let key = keys3_delta[d.t4at.get(j) as usize];
                    rows.push((moved(d, &to_delta, &ids, PREDICATE, d.t4vals.get(j)).ok_or_else(lost)?, key));
                }
            }
            if first_of_delta > 0 && first_of_delta < rows.len() {
                rows.sort_unstable();
                rows.dedup();
            }
            for (p, key) in &rows {
                start[place as usize + 1] += 1;
                vals.put(*p).map_err(io)?;
                at.put(*key as u64).map_err(io)?;
            }
        }
        for k in 0..no {
            start[k + 1] += start[k];
        }
        put(&out.join("table4.start"), start.iter().copied(), keys3 > u32::MAX as u64).map_err(io)?;
        vals.done().map_err(io)?;
        at.done().map_err(io)?;
    }

    // table 1: for each predicate its subjects, as gaps between their IDs
    {
        let mut dead = Leave::new(dead_keys.finish().map_err(io)?);
        let mut counts1 = vec![0u64; np];
        let mut start = vec![0u64; np + 1];
        let mut w = BufWriter::with_capacity(1 << 20, File::create(out.join("table1.vals")).map_err(io)?);
        let mut written = 0u64;
        let mut gap: Vec<u8> = Vec::new();
        for (place, in_old, in_delta) in both(PREDICATE) {
            start[place as usize] = written;
            let mut a = in_old.map(|k| old.subjects_at_entry(k));
            let mut b = match (in_delta, delta.as_ref()) {
                (Some(k), Some(d)) => Some((d, d.subjects_at_entry(k))),
                _ => None,
            };
            let mut from_old = || -> Result<Option<(u64, ())>, String> {
                let Some(a) = a.as_mut() else { return Ok(None) };
                while let Some(s) = a.step() {
                    if let Some(id) = moved(&old, &to_old, &ids, SUBJECT, s) {
                        if !dead.has([place as u64, id]) {
                            return Ok(Some((id, ())));
                        }
                    }
                }
                Ok(None)
            };
            let mut from_delta = || -> Result<Option<(u64, ())>, String> {
                let Some((d, b)) = b.as_mut() else { return Ok(None) };
                match b.step() {
                    Some(s) => Ok(Some((moved(d, &to_delta, &ids, SUBJECT, s).ok_or_else(lost)?, ()))),
                    None => Ok(None),
                }
            };
            let mut before = 0u64;
            join(&mut from_old, &mut from_delta, |s, _, _| {
                gap.clear();
                varint(&mut gap, s - before);
                before = s;
                written += gap.len() as u64;
                counts1[place as usize] += 1;
                w.write_all(&gap).map_err(io)
            })?;
        }
        start[np] = written;
        w.flush().map_err(io)?;
        put(&out.join("table1.start"), start.iter().copied(), written > u32::MAX as u64).map_err(io)?;
        put(&out.join("table1.counts"), counts1.iter().copied(), stats.triples > u32::MAX as u64).map_err(io)?;
    }

    // the graph table, by graph, subject, predicate, object: O without the graphs that go, and D
    {
        let (keys_o, _, _) = old.tg.as_ref().unwrap();
        let (mut k, mut j, mut je) = (0usize, 0usize, 0usize);
        let mut key_in_old = [0u64; 3];
        // the key in N's IDs: made at its first object that stays (a key that loses all its objects may name terms
        // that are not in N)
        let mut key: Option<[u64; 3]> = None;
        let mut from_old = || -> Result<Option<([u64; 4], ())>, String> {
            loop {
                if j < je {
                    j += 1;
                    let o = old.graph_value(j - 1);
                    if goes([key_in_old[0], key_in_old[1], key_in_old[2], o]) {
                        continue;
                    }
                    let key = match key {
                        Some(key) => key,
                        None => {
                            let made = [moved(&old, &to_old, &ids, GRAPH, key_in_old[0]).ok_or_else(lost)?,
                                        moved(&old, &to_old, &ids, SUBJECT, key_in_old[1]).ok_or_else(lost)?,
                                        moved(&old, &to_old, &ids, PREDICATE, key_in_old[2]).ok_or_else(lost)?];
                            key = Some(made);
                            made
                        }
                    };
                    return Ok(Some(([key[0], key[1], key[2], moved(&old, &to_old, &ids, OBJECT, o).ok_or_else(lost)?], ())));
                }
                if k >= keys_o.len() / 3 {
                    return Ok(None);
                }
                let g = keys_o.get(k * 3);
                if !gone_ids.contains(&g) {
                    let (s, p) = old.graph_key(k);
                    key_in_old = [g, s, p];
                    key = None;
                    (j, je) = old.graph_values(k);
                }
                k += 1;
            }
        };
        // D with named graphs has a graph table; without, all it has is in the default graph, in the order of table 2
        let mut d_two = delta.as_ref().filter(|d| d.tg.is_none()).map(|d| Two::new(&d.t2, d.count(SUBJECT)));
        let (mut dk, mut dj, mut dje) = (0usize, 0usize, 0usize);
        let mut dkey = [0u64; 3];
        let mut from_delta = || -> Result<Option<([u64; 4], ())>, String> {
            let Some(d) = delta.as_ref() else { return Ok(None) };
            if let Some(two) = d_two.as_mut() {
                return match two.next() {
                    None => Ok(None),
                    Some((e, _, p, o)) => Ok(Some(([0, ids.of(SUBJECT, to_delta[SUBJECT][e]), moved(d, &to_delta, &ids, PREDICATE, p).ok_or_else(lost)?,
                                                    moved(d, &to_delta, &ids, OBJECT, o).ok_or_else(lost)?], ()))),
                };
            }
            let (keys_d, _, _) = d.tg.as_ref().unwrap();
            loop {
                if dj < dje {
                    dj += 1;
                    return Ok(Some(([dkey[0], dkey[1], dkey[2], moved(d, &to_delta, &ids, OBJECT, d.graph_value(dj - 1)).ok_or_else(lost)?], ())));
                }
                if dk >= keys_d.len() / 3 {
                    return Ok(None);
                }
                let (s, p) = d.graph_key(dk);
                dkey = [moved(d, &to_delta, &ids, GRAPH, keys_d.get(dk * 3)).ok_or_else(lost)?, moved(d, &to_delta, &ids, SUBJECT, s).ok_or_else(lost)?,
                        moved(d, &to_delta, &ids, PREDICATE, p).ok_or_else(lost)?];
                (dj, dje) = d.graph_values(dk);
                dk += 1;
            }
        };
        let mut keys = Col::new(out.join("tableg.keys"), wide).map_err(io)?;
        let mut offs = Col::new(out.join("tableg.offs"), quads_most > u32::MAX as u64).map_err(io)?;
        let mut vals = Col::new(out.join("tableg.vals"), wide).map_err(io)?;
        let mut last: Option<[u64; 3]> = None;
        let (mut quads, mut kept) = (0u64, 0u64);
        join(&mut from_old, &mut from_delta, |r, x, _| {
            if last != Some([r[0], r[1], r[2]]) {
                last = Some([r[0], r[1], r[2]]);
                for v in &r[..3] {
                    keys.put(*v).map_err(io)?;
                }
                offs.put(vals.n).map_err(io)?;
            }
            quads += 1;
            kept += x.is_some() as u64;
            vals.put(r[3]).map_err(io)
        })?;
        offs.put(vals.n).map_err(io)?;
        keys.done().map_err(io)?;
        offs.done().map_err(io)?;
        vals.done().map_err(io)?;
        stats.quads = quads;
        stats.files.push(FileStats { lines: 0, statements: kept, rejected: 0, notes: 0, seconds: 0.0 });
        stats.files.push(FileStats { lines: 0, statements: delta.as_ref().map_or(0, |d| d.quads), rejected: 0, notes: 0, seconds: 0.0 });
        if kept + removed != old.quads {
            return Err(format!("the graph table gave {kept} statements that stay and {removed} that go, of {}; the database is damaged", old.quads));
        }
    }
    stats.repeated = repeated;
    stats.seconds.push(("tables", t.elapsed().as_secs_f64()));

    // ---- 4. what is left
    let t = Instant::now();
    fs::write(out.join("datatypes.txt"), datatypes.names[1..].join("\n")).map_err(io)?;
    fs::write(out.join("prefixes.txt"), prefixes.join("\n")).map_err(io)?;
    stats.role_terms = n_of;
    stats.datatypes = datatypes.names.len() - 1;
    stats.prefixes = prefixes.len();
    let meta = format!(
        "{{\"format\": \"trigraph-0.2.9\", \"front_graph\": {}, \"front_subject\": {}, \"front_predicate\": {}, \"front_object\": {}, \"triples\": {}, \"id_bits\": {{\"datatype\": {}, \"number\": {}, \"prefix\": {}}}, \
         \"id_bytes\": {}, \"named_graphs\": true, \"quads\": {}, \"graphs\": {}, \"subjects\": {}, \"predicates\": {}, \
         \"objects\": {}, \"datatypes\": {}, \"prefixes\": {}, \"cross_terms\": {}, \"load\": {}}}\n",
        front_block(GRAPH), front_block(SUBJECT), front_block(PREDICATE), front_block(OBJECT), stats.triples, stats.id_bits[0], stats.id_bits[1], stats.id_bits[2],
        stats.id_bytes, stats.quads, n_of[0], n_of[1], n_of[2], n_of[3], stats.datatypes, stats.prefixes, stats.cross_terms, old.load);
    fs::write(out.join("meta.json"), meta).map_err(io)?;
    let _ = fs::remove_dir_all(&tmp);
    stats.seconds.push(("write", t.elapsed().as_secs_f64()));
    let t = Instant::now();
    Store::open(out)?.write_pair_counts(out)?;
    stats.seconds.push(("pair counts", t.elapsed().as_secs_f64()));
    stats.bytes = fs::read_dir(out).map_err(io)?.filter_map(|e| e.ok()).filter_map(|e| e.metadata().ok()).map(|m| m.len()).sum();
    Ok(stats)
}
