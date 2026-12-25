// Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later
//! Reading a TriGraph database (design note sections 4 to 7).
//!
//! Every file is read through memory mapping, so opening a database reads almost nothing and memory stays low.
//! - Term to ID: binary search in the sorted sub-registry of the term's datatype (step 4).
//! - ID to term: the ID gives datatype and rank; adding the datatype's start gives the entry; the entry gives Data.
//! - Triple patterns: table 2 (subject, predicate -> objects), table 3 (predicate, object -> subjects, objects in value
//!   order), table 1 (predicate -> subjects).
//! - Also read: table 4, the graph table of a database with named graphs, and the text index.
//! - A term used in two roles has an ID in each; the cross table translates between them during a join.

use std::cmp::Ordering;
use std::collections::HashMap;

use std::fs::{self, File};
use std::path::Path;

use memmap2::Mmap;

use crate::registry::{compare_data, compare_split, FRONT, float_of, fold, grams, Datatypes, Prefixes, SortKind, DT_BLANK, DT_IRI, GRAPH,
                      OBJECT, PREDICATE, ROLES, SUBJECT};
use crate::term::{parse_term, Term, XSD};

/// An array of 2-, 4- or 8-byte unsigned numbers in a file.
pub struct Arr {
    m: Option<Mmap>,
    w: usize,
    n: usize,
}

impl Arr {
    pub(crate) fn open(path: &Path, w: Option<usize>, n: Option<usize>) -> Result<Arr, String> {
        let f = File::open(path).map_err(|e| format!("{}: {}", path.display(), e))?;
        let len = f.metadata().map_err(|e| e.to_string())?.len() as usize;
        let w = match (w, n) {
            (Some(w), _) => w,
            (None, Some(n)) if n > 0 && len > 0 => len / n,
            _ => 4,
        };
        let m = if len == 0 { None } else { Some(unsafe { Mmap::map(&f) }.map_err(|e| e.to_string())?) };
        Ok(Arr { m, w, n: len / w })
    }

    #[inline]
    pub fn get(&self, i: usize) -> u64 {
        let m = self.m.as_ref().unwrap();
        match self.w {
            4 => u32::from_le_bytes(m[i * 4..i * 4 + 4].try_into().unwrap()) as u64,
            8 => u64::from_le_bytes(m[i * 8..i * 8 + 8].try_into().unwrap()),
            _ => u16::from_le_bytes(m[i * 2..i * 2 + 2].try_into().unwrap()) as u64,
        }
    }

    pub fn len(&self) -> usize {
        self.n
    }
}

pub(crate) struct Bytes(Option<Mmap>);

impl Bytes {
    fn open(path: &Path) -> Result<Bytes, String> {
        let f = File::open(path).map_err(|e| format!("{}: {}", path.display(), e))?;
        let len = f.metadata().map_err(|e| e.to_string())?.len();
        Ok(Bytes(if len == 0 { None } else { Some(unsafe { Mmap::map(&f) }.map_err(|e| e.to_string())?) }))
    }

    pub(crate) fn get(&self, a: usize, b: usize) -> &[u8] {
        match &self.0 {
            Some(m) => &m[a..b],
            None => &[],
        }
    }
}

/// One role's registry, in sorted order: datatype by datatype, and inside a datatype by value. An entry's place is
/// its index here, and so also its rank among the entries of its datatype.
struct RoleFiles {
    n: usize,
    /// each entry's prefix number (0: none)
    prefix: Arr,
    data: Bytes,
    dataoff: Arr,
    /// entries in one block of the front-coded Data (from meta.json; 1: each Data whole)
    block: usize,
    /// without named graphs: each entry's count; with them: the Lists [(graph, count)] and where each starts
    counts: Option<Arr>,
    lists: Option<(Arr, Arr)>,
    /// where each datatype starts in the registry (257 numbers, read into memory)
    starts: Vec<usize>,
}

/// One direction of the cross table: for a term of one role, its ID in another.
enum Cross {
    /// one ID for every entry of the first role (0: the term is not in the second role)
    Dense(Arr),
    /// (entry, ID) pairs in entry order
    Pairs(Arr),
}

/// The subjects of one predicate, read forward from table 1.
pub struct Subjects<'a> {
    bytes: &'a [u8],
    at: usize,
    /// the subject the reading stands at; 0 before the first, u64::MAX after the last
    id: u64,
}

impl Subjects<'_> {
    /// Reads on to the first subject at or after `id`. True when that subject is `id`. Asked with rising IDs, the
    /// whole list is read once at most.
    #[inline]
    pub fn reach(&mut self, id: u64) -> bool {
        while self.id < id {
            if self.at >= self.bytes.len() {
                self.id = u64::MAX;
                return false;
            }
            let (mut gap, mut shift) = (0u64, 0);
            loop {
                let byte = self.bytes[self.at];
                self.at += 1;
                gap |= ((byte & 0x7f) as u64) << shift;
                if byte & 0x80 == 0 || self.at >= self.bytes.len() {
                    break;
                }
                shift += 7;
            }
            self.id += gap;
        }
        self.id == id
    }

    /// The next subject of the list; None after the last.
    #[inline]
    pub fn step(&mut self) -> Option<u64> {
        if self.id == u64::MAX {
            return None;
        }
        let next = self.id + 1;
        self.reach(next);
        (self.id != u64::MAX).then_some(self.id)
    }

    /// True when the list is read to its end: no later subject can be in it.
    #[inline]
    pub fn ended(&self) -> bool {
        self.id == u64::MAX
    }
}

/// A table reached through a registry entry (table 2 by subject, table 3 by predicate): `start[e]..start[e + 1]` are
/// the keys of entry e, `offs[i]..offs[i + 1]` the values of key i. The entry's own ID is not stored again.
pub(crate) struct Table {
    pub(crate) start: Arr,
    pub(crate) keys: Arr,
    pub(crate) offs: Arr,
    pub(crate) vals: Arr,
}

impl Table {
    fn open(dir: &Path, name: &str, entries: usize, idw: usize) -> Result<Table, String> {
        let keys = Arr::open(&dir.join(format!("{name}.keys")), Some(idw), None)?;
        Ok(Table {
            start: Arr::open(&dir.join(format!("{name}.start")), None, Some(entries + 1))?,
            offs: Arr::open(&dir.join(format!("{name}.offs")), None, Some(keys.len() + 1))?,
            vals: Arr::open(&dir.join(format!("{name}.vals")), Some(idw), None)?,
            keys,
        })
    }

    /// The keys of an entry.
    #[inline]
    pub(crate) fn keys_of(&self, entry: usize) -> (usize, usize) {
        (self.start.get(entry) as usize, self.start.get(entry + 1) as usize)
    }

    /// The values of a key.
    #[inline]
    pub(crate) fn values(&self, i: usize) -> (usize, usize) {
        (self.offs.get(i) as usize, self.offs.get(i + 1) as usize)
    }
}

/// First index in [lo, hi) for which `before(i)` is false (the range is sorted so that `before` is true, then false).
fn first(mut lo: usize, mut hi: usize, before: impl Fn(usize) -> bool) -> usize {
    while lo < hi {
        let mid = (lo + hi) / 2;
        if before(mid) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

/// A fast hash for small keys of numbers (IDs): multiply and rotate, as in FxHash. The keys come from this program's
/// own tables, not from outside, so the standard slower hash that resists chosen keys is not needed.
#[derive(Default, Clone, Copy)]
pub struct QuickHasher(u64);

impl std::hash::Hasher for QuickHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for b in bytes {
            self.write_u64(*b as u64);
        }
    }
    fn write_u8(&mut self, i: u8) {
        self.write_u64(i as u64);
    }
    fn write_u32(&mut self, i: u32) {
        self.write_u64(i as u64);
    }
    fn write_usize(&mut self, i: usize) {
        self.write_u64(i as u64);
    }
    fn write_i64(&mut self, i: i64) {
        self.write_u64(i as u64);
    }
    fn write_u64(&mut self, i: u64) {
        self.0 = (self.0.rotate_left(5) ^ i).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
}

pub type Quick = std::hash::BuildHasherDefault<QuickHasher>;

/// A term position in a pattern after its text is resolved: a variable, or an ID in that position's role.
#[derive(Clone, Copy, Debug)]
pub enum Slot {
    Var(usize),
    Id(u64),
}

/// A bound variable: the role its ID belongs to, and the ID. role 255 means unbound.
pub type Cell = (u8, u64);
const UNBOUND: Cell = (255, 0);

pub struct Store {
    pub named: bool,
    pub quads: u64,
    pub(crate) load: u32,
    pub(crate) nb: u32,
    pub datatypes: Datatypes,
    kinds: Vec<SortKind>,
    /// for each datatype number: a string datatype (xsd:string or a language tag), whose rank order is text order
    texts: Vec<bool>,
    pub prefixes: Prefixes,
    roles: Vec<RoleFiles>,
    /// triples of the union of all graphs: what a query without GRAPH sees
    pub triples: u64,
    /// table 1: for each predicate entry, how many subjects it has, and the subjects themselves in rising ID order,
    /// written as the gaps between them in variable-length numbers (`t1vals`, from byte `t1start[entry]`)
    t1counts: Arr,
    t1start: Arr,
    t1vals: Bytes,
    /// table 2: subject entry -> predicates; (subject, predicate) -> objects, in ID order
    /// with named graphs: which graph holds what. Keys of three numbers (graph, subject, predicate) in rising order
    /// with 0 for the default graph, where each key's objects start, and the objects in rising order
    pub(crate) tg: Option<(Arr, Arr, Arr)>,
    /// a graph's first-seen number (as the Lists name it) and its ID
    pub(crate) graph_numbers: HashMap<u32, u64>,
    pub(crate) t2: Table,
    /// table 3: predicate entry -> objects in value order; (predicate, object) -> subjects, in ID order
    pub(crate) t3: Table,
    /// table 4: object entry -> its predicates in ID order (`t4start`, `t4vals`), each with the place of that
    /// (predicate, object) key in table 3 (`t4at`)
    pub(crate) t4start: Arr,
    pub(crate) t4vals: Arr,
    pub(crate) t4at: Arr,
    /// the cross table (solution 9): for the pair of roles (from, to), at from * 4 + to
    cross: Vec<Option<Cross>>,
    /// text index (solution 13): sorted trigrams, byte offsets, and each trigram's object entries as gaps written in
    /// variable-length numbers (7 bits a byte)
    pub(crate) text: Option<(Arr, Arr, Bytes)>,
    /// Counts for pairs of predicates (see pair_counts), when the database has them: the files pairs.ss, pairs.oo
    /// and pairs.so, each a sorted run of records (predicate entry, predicate entry, three counts).
    pairs: Option<[Bytes; 3]>,
}

/// Which join of two predicates: on their subjects, on their objects, or the subject of the first with the object
/// of the second.
const PAIR_SS: usize = 0;
const PAIR_OO: usize = 1;
const PAIR_SO: usize = 2;
const PAIR_FILES: [&str; 3] = ["pairs.ss", "pairs.oo", "pairs.so"];
/// Bytes of one record in those files: two predicate entries (4 bytes each) and three counts (8 bytes each).
const PAIR_RECORD: usize = 32;

fn meta_num(meta: &str, key: &str) -> Result<u64, String> {
    let at = meta.find(&format!("\"{key}\": ")).ok_or_else(|| format!("meta.json has no {key}"))? + key.len() + 4;
    let end = meta[at..].find([',', '}']).ok_or("bad meta.json")? + at;
    let v = meta[at..end].trim();
    match v {
        "true" => Ok(1),
        "false" => Ok(0),
        _ => v.parse::<u64>().map_err(|e| format!("meta.json {key}: {e}")),
    }
}

impl Store {
    pub fn open(dir: &Path) -> Result<Store, String> {
        let meta = fs::read_to_string(dir.join("meta.json")).map_err(|e| e.to_string())?;
        if !meta.contains("\"format\": \"trigraph-0.2.9\"") {
            return Err("this database folder was built by another TriGraph version (its file format differs); \
                        build it again from the source file".to_string());
        }
        let idw = meta_num(&meta, "id_bytes")? as usize;
        let named = meta_num(&meta, "named_graphs")? == 1;
        let lines = |f: &str| -> Result<Vec<String>, String> {
            let t = fs::read_to_string(dir.join(f)).map_err(|e| e.to_string())?;
            Ok(if t.is_empty() { Vec::new() } else { t.split('\n').map(|s| s.to_string()).collect() })
        };
        let datatypes = Datatypes::from_names(&lines("datatypes.txt")?);
        let kinds = (0..256).map(|d| datatypes.kind(d as u8)).collect();
        let texts = datatypes.names.iter().map(|n| crate::registry::is_text_datatype(n)).collect();
        let mut roles = Vec::new();
        for name in ROLES {
            let p = |ext: &str| dir.join(format!("{name}.{ext}"));
            let bynumoff = Arr::open(&p("bynumoff"), Some(8), None)?;
            let n = bynumoff.get(256) as usize;
            let block = meta_num(&meta, &format!("front_{name}"))? as usize;
            if block == 0 || block > FRONT {
                return Err(format!("meta.json: front_{name} must be 1 to {FRONT}"));
            }
            roles.push(RoleFiles {
                n,
                block,
                prefix: Arr::open(&p("prefix"), Some(2), None)?,
                data: Bytes::open(&p("data"))?,
                dataoff: Arr::open(&p("dataoff"), None, Some(n.div_ceil(block) + 1))?,
                counts: if named { None } else { Some(Arr::open(&p("counts"), Some(4), None)?) },
                lists: if named {
                    Some((Arr::open(&p("lists"), Some(4), None)?, Arr::open(&p("listoff"), None, Some(n + 1))?))
                } else {
                    None
                },
                starts: (0..257).map(|d| bynumoff.get(d) as usize).collect(),
            });
        }
        let (ns, np, no) = (roles[SUBJECT].n, roles[PREDICATE].n, roles[OBJECT].n);
        let t4vals = Arr::open(&dir.join("table4.vals"), Some(idw), None)?;
        let mut s = Store {
            named,
            quads: meta_num(&meta, "quads")?,
            triples: meta_num(&meta, "triples")?,
            load: meta_num(&meta, "load")? as u32,
            nb: meta_num(&meta, "number")? as u32,
            datatypes,
            kinds,
            texts,
            prefixes: Prefixes::new(lines("prefixes.txt")?)?,
            roles,
            t1counts: Arr::open(&dir.join("table1.counts"), None, Some(np))?,
            t1start: Arr::open(&dir.join("table1.start"), None, Some(np + 1))?,
            t1vals: Bytes::open(&dir.join("table1.vals"))?,
            graph_numbers: HashMap::new(),
            tg: if named && dir.join("tableg.keys").exists() {
                let keys = Arr::open(&dir.join("tableg.keys"), Some(idw), None)?;
                let offs = Arr::open(&dir.join("tableg.offs"), None, Some(keys.len() / 3 + 1))?;
                Some((keys, offs, Arr::open(&dir.join("tableg.vals"), Some(idw), None)?))
            } else {
                None
            },
            t2: Table::open(dir, "table2", ns, idw)?,
            t3: Table::open(dir, "table3", np, idw)?,
            t4start: Arr::open(&dir.join("table4.start"), None, Some(no + 1))?,
            t4at: Arr::open(&dir.join("table4.at"), None, Some(t4vals.len()))?,
            t4vals,
            cross: Vec::new(),
            text: None,
            pairs: None,
        };
        if s.tg.is_some() {
            let numbers = Arr::open(&dir.join("graph.number"), None, Some(s.roles[GRAPH].n))?;
            s.graph_numbers = (0..s.roles[GRAPH].n).map(|k| (numbers.get(k) as u32, s.id_at(GRAPH, k))).collect();
        }
        if PAIR_FILES.iter().all(|f| dir.join(f).exists()) {
            s.pairs = Some([Bytes::open(&dir.join(PAIR_FILES[0]))?, Bytes::open(&dir.join(PAIR_FILES[1]))?,
                            Bytes::open(&dir.join(PAIR_FILES[2]))?]);
        }
        if dir.join("text.post").exists() {
            let keys = Arr::open(&dir.join("text.keys"), Some(8), None)?;
            let n = keys.len();
            let offs = Arr::open(&dir.join("text.offs"), None, Some(n + 1))?;
            s.text = Some((keys, offs, Bytes::open(&dir.join("text.post"))?));
        }
        for from in 0..4 {
            for to in 0..4 {
                let name = format!("cross.{}{}", &ROLES[from][..1], &ROLES[to][..1]);
                let (dense, pairs) = (dir.join(format!("{name}.dense")), dir.join(format!("{name}.pairs")));
                s.cross.push(if dense.exists() {
                    Some(Cross::Dense(Arr::open(&dense, Some(idw), None)?))
                } else if pairs.exists() {
                    Some(Cross::Pairs(Arr::open(&pairs, Some(8), None)?))
                } else {
                    None
                });
            }
        }
        Ok(s)
    }

    // ---------------------------------------------------------------- IDs and terms

    // An ID is a datatype and the term's rank among the terms of that datatype in the sorted registry (from 1). So
    // IDs in rising order are in the registry's order, and an ID's entry is found by adding: nothing is read. (The
    // number a term got when it was first seen is in the registry file `number`; the engine does not need it.)

    fn dt(&self, id: u64) -> u8 {
        (id >> self.nb) as u8
    }

    fn number(&self, id: u64) -> u64 {
        id & ((1u64 << self.nb) - 1)
    }

    /// The place of a term in its role's registry.
    #[inline]
    fn entry(&self, role: usize, id: u64) -> usize {
        self.roles[role].starts[self.dt(id) as usize] + self.number(id) as usize - 1
    }

    /// The ID of the entry at a place.
    pub(crate) fn id_at(&self, role: usize, k: usize) -> u64 {
        let starts = &self.roles[role].starts;
        let dt = starts.partition_point(|s| *s <= k) - 1;
        ((dt as u64) << self.nb) | (k - starts[dt] + 1) as u64
    }

    fn prefix_at(&self, role: usize, k: usize) -> &str {
        match self.roles[role].prefix.get(k) {
            0 => "",
            p => &self.prefixes.list[p as usize - 1],
        }
    }

    /// The Data of the entry at a place. Data is front coded in blocks (their size is the role's): the block is read from its
    /// start up to the entry, each entry keeping some bytes of the one before and adding its own.
    fn data(&self, role: usize, k: usize) -> String {
        let r = &self.roles[role];
        let block = k / r.block;
        let bytes = r.data.get(r.dataoff.get(block) as usize, r.dataoff.get(block + 1) as usize);
        fn number(bytes: &[u8], at: &mut usize) -> usize {
            let (mut n, mut shift) = (0usize, 0);
            loop {
                let b = bytes[*at];
                *at += 1;
                n |= ((b & 0x7f) as usize) << shift;
                if b & 0x80 == 0 {
                    return n;
                }
                shift += 7;
            }
        }
        // First where each entry's own bytes are, up to the wanted one. Then the text is put together from the back:
        // the wanted entry gives its own bytes, the one before gives what is still missing of the shared start, and
        // so on. Every byte is copied once, and nothing is built for the entries in between.
        let mut at = 0;
        let mut own = [(0usize, 0usize, 0usize); FRONT]; // shared with the one before, start and end of its own bytes
        let last = k % r.block;
        for (i, o) in own.iter_mut().enumerate().take(last + 1) {
            let same = if i == 0 { 0 } else { number(bytes, &mut at) };
            let more = number(bytes, &mut at);
            *o = (same, at, at + more);
            at += more;
        }
        let (same, from, to) = own[last];
        let mut text = vec![0u8; same + (to - from)];
        text[same..].copy_from_slice(&bytes[from..to]);
        let mut need = same; // bytes [0, need) are still missing
        let mut i = last;
        while need > 0 {
            i -= 1;
            let (same, from, to) = own[i];
            if same < need {
                let n = (need - same).min(to - from);
                text[same..same + n].copy_from_slice(&bytes[from..from + n]);
                need = same;
            }
        }
        String::from_utf8(text).unwrap_or_default()
    }

    /// Gives the Data of the entry at a place to `f` without making a string when the role stores each Data whole
    /// (objects): the bytes are read where they lie in the file.
    fn with_data<R>(&self, role: usize, k: usize, f: impl FnOnce(&str) -> R) -> R {
        let r = &self.roles[role];
        if r.block == 1 {
            let bytes = r.data.get(r.dataoff.get(k) as usize, r.dataoff.get(k + 1) as usize);
            // the length comes first, as a variable-length number
            let mut at = 0;
            while at < bytes.len() && bytes[at] & 0x80 != 0 {
                at += 1;
            }
            return f(std::str::from_utf8(&bytes[(at + 1).min(bytes.len())..]).unwrap_or(""));
        }
        f(&self.data(role, k))
    }

    /// The value of a term as a number (its Data read as a number), for terms of a numeric datatype.
    pub fn number_value(&self, role: usize, id: u64) -> f64 {
        self.with_data(role, self.entry(role, id), float_of)
    }

    /// Gives the lexical form of a term to `f` in two pieces, to be read one after the other: an IRI's prefix and its
    /// Data; for other terms an empty piece and the blank node's label or the literal's value.
    pub fn with_lexical<R>(&self, role: usize, id: u64, f: impl FnOnce(&str, &str) -> R) -> R {
        let k = self.entry(role, id);
        match self.dt(id) {
            DT_IRI => {
                let prefix = self.prefix_at(role, k);
                self.with_data(role, k, |d| f(prefix, d))
            }
            DT_BLANK => self.with_data(role, k, |d| f("", d.split_once(':').map(|x| x.1).unwrap_or(d))),
            _ => self.with_data(role, k, |d| f("", d)),
        }
    }

    pub fn count(&self, role: usize) -> usize {
        self.roles[role].n
    }

    /// The ID of a term in a role (binary search in its sorted sub-registry); None when it is not in that role.
    pub fn lookup(&self, role: usize, term: &Term) -> Option<u64> {
        let blank;
        let (dt, text): (u8, &str) = match term {
            Term::Iri(i) => (DT_IRI, i),
            Term::Blank(b) => {
                blank = format!("{}:{}", self.load, b);
                (DT_BLANK, &blank)
            }
            Term::Literal { value, datatype } => (self.datatypes.literal_id(value, datatype)?, value),
        };
        let r = &self.roles[role];
        let kind = self.kinds[dt as usize];
        // the entries of the datatype stand together, in value order: IRIs by their full text, the rest by their Data
        let (mut lo, mut hi) = (r.starts[dt as usize], r.starts[dt as usize + 1]);
        while lo < hi {
            let mid = (lo + hi) / 2;
            let order = if dt == DT_IRI {
                compare_split((self.prefix_at(role, mid), &self.data(role, mid)), (text, ""))
            } else {
                compare_data(kind, (&self.data(role, mid), 0), (text, 0))
            };
            match order {
                Ordering::Less => lo = mid + 1,
                Ordering::Greater => hi = mid,
                Ordering::Equal => return Some(self.id_at(role, mid)),
            }
        }
        None
    }

    pub fn lookup_text(&self, role: usize, text: &str) -> Result<Option<u64>, String> {
        Ok(self.lookup(role, &parse_term(text)?))
    }

    /// A term written as in N-Triples.
    pub fn text(&self, role: usize, id: u64) -> String {
        if role == GRAPH && id == 0 {
            return String::new();
        }
        let k = self.entry(role, id);
        let data = self.data(role, k);
        match self.dt(id) {
            DT_IRI => {
                let ptext = self.prefix_at(role, k);
                format!("<{ptext}{data}>")
            }
            DT_BLANK => format!("_:{}", data.split_once(':').map(|x| x.1).unwrap_or(&data)),
            dt => {
                let name = &self.datatypes.names[dt as usize];
                let v = escape(&data);
                if let Some(tag) = name.strip_prefix('@') {
                    format!("\"{v}\"@{tag}")
                } else {
                    let name = name.strip_prefix("invalid:").unwrap_or(name);
                    if name == &format!("{XSD}string") { format!("\"{v}\"") } else { format!("\"{v}\"^^<{name}>") }
                }
            }
        }
    }

    /// The List of an entry: [(graph number, count)].
    pub fn list(&self, role: usize, id: u64) -> Vec<(u32, u32)> {
        let r = &self.roles[role];
        let k = self.entry(role, id);
        match (&r.counts, &r.lists) {
            (Some(c), _) => vec![(0, c.get(k) as u32)],
            (_, Some((lists, off))) => (off.get(k) as usize..off.get(k + 1) as usize)
                .map(|i| (lists.get(i * 2) as u32, lists.get(i * 2 + 1) as u32)).collect(),
            _ => Vec::new(),
        }
    }

    /// The ID of the same term in another role (cross table); None when the term is not used in that role.
    pub fn translate(&self, from: usize, id: u64, to: usize) -> Option<u64> {
        if from == to {
            return Some(id);
        }
        match self.cross[from * 4 + to].as_ref()? {
            Cross::Dense(a) => {
                let v = a.get(self.entry(from, id));
                (v != 0).then_some(v)
            }
            Cross::Pairs(a) => {
                let k = self.entry(from, id) as u64;
                let n = a.len() / 2;
                let i = first(0, n, |i| a.get(i * 2) < k);
                (i < n && a.get(i * 2) == k).then(|| a.get(i * 2 + 1))
            }
        }
    }

    /// As `translate`, for terms asked in rising ID order (the objects of a predicate as table 3 lists them). `near`
    /// is kept by the caller between calls, 0 at first: in a list of pairs the search goes on from where the last
    /// one ended, so a run of terms costs one pass over the stretch of the list they lie in.
    pub fn translate_rising(&self, from: usize, id: u64, to: usize, near: &mut usize) -> Option<u64> {
        if from == to {
            return Some(id);
        }
        match self.cross[from * 4 + to].as_ref()? {
            Cross::Pairs(a) => {
                let k = self.entry(from, id) as u64;
                let n = a.len() / 2;
                let mut lo = (*near).min(n);
                if lo < n && a.get(lo * 2) < k {
                    // doubling steps forward until a pair at or past the entry is found, then a search between
                    let mut step = 1;
                    while lo + step < n && a.get((lo + step) * 2) < k {
                        lo += step;
                        step *= 2;
                    }
                    lo = first(lo + 1, (lo + step).min(n), |i| a.get(i * 2) < k);
                }
                *near = lo;
                (lo < n && a.get(lo * 2) == k).then(|| a.get(lo * 2 + 1))
            }
            Cross::Dense(_) => self.translate(from, id, to),
        }
    }

    /// How two terms of one role compare, when that is known from their IDs alone: the same ID is the same term (IRIs,
    /// blank nodes, strings); two IRIs or two blank nodes with different IDs are different terms (only when `ordered`
    /// is false, as "<" is not defined for them); two strings of one datatype or language are in rank order, which is
    /// the order of their text. None otherwise (numbers, dates, mixed datatypes): the caller compares values.
    pub fn quick_order(&self, _role: usize, a: u64, b: u64, ordered: bool) -> Option<Ordering> {
        let (da, db) = (self.dt(a), self.dt(b));
        if da != db {
            return None;
        }
        if da == DT_IRI || da == DT_BLANK {
            return if ordered { None } else if a == b { Some(Ordering::Equal) } else { Some(Ordering::Less) };
        }
        if !self.texts.get(da as usize).copied().unwrap_or(false) {
            return None;
        }
        if a == b {
            return Some(Ordering::Equal);
        }
        // IDs of one datatype are in value order
        Some(a.cmp(&b))
    }

    /// True for a term that "=" finds equal only to itself: an IRI, a blank node, a string (plain, xsd:string or with a
    /// language tag). Numbers and dates are not: "1" and "1.0" are equal values and different terms.
    pub fn equal_only_to_itself(&self, id: u64) -> bool {
        let dt = self.dt(id);
        dt == DT_IRI || dt == DT_BLANK || self.texts.get(dt as usize).copied().unwrap_or(false)
    }

    /// The datatype part of an ID.
    pub fn id_dt(&self, id: u64) -> u8 {
        self.dt(id)
    }

    pub fn kind(&self, dt: u8) -> SortKind {
        self.kinds[dt as usize]
    }

    /// The lexical form: an IRI in full (without <>), a blank node's label, a literal's value.
    pub fn lexical(&self, role: usize, id: u64) -> String {
        let k = self.entry(role, id);
        let data = self.data(role, k);
        match self.dt(id) {
            DT_IRI => {
                let ptext = self.prefix_at(role, k);
                format!("{ptext}{data}")
            }
            DT_BLANK => data.split_once(':').map(|x| x.1).unwrap_or(&data).to_string(),
            _ => data,
        }
    }

    /// Every predicate with its number of triples (in the union of all graphs).
    pub fn predicate_counts(&self) -> Vec<(u64, u64)> {
        let r = &self.roles[PREDICATE];
        (0..r.n).map(|k| {
            let (a, b) = self.t3.keys_of(k);
            (self.id_at(PREDICATE, k), self.t3.offs.get(b) - self.t3.offs.get(a))
        }).collect()
    }

    // ---------------------------------------------------------------- statistics for the planner

    /// For every pair of predicates (a, b) that share a term, three numbers:
    ///
    /// - the size of their join: how many pairs of triples, one of each, hold the same term;
    /// - how many triples of a hold a term that b holds too, and the same for b.
    ///
    /// Three kinds of sharing: the subjects of both, the objects of both, and the subject of a with the object of
    /// b. A predicate paired with itself is included. These are exact counts, read off the tables: a subject's
    /// predicates with their numbers of objects are side by side in table 2, an object's predicates with their
    /// numbers of subjects in table 4.
    ///
    /// The planner needs them because the rows a join reaches are not spread evenly: a term that many triples
    /// hold is reached that many times. The average (triples over distinct terms) misses that by factors of
    /// hundreds on real data.
    pub fn pair_counts(&self) -> [Vec<(u32, u32, [u64; 3])>; 3] {
        let np = self.roles[PREDICATE].n;
        // three numbers for every pair when the predicates are few, else only for the pairs that occur
        enum Sums {
            Dense(Vec<[u64; 3]>, usize),
            Sparse(std::collections::HashMap<u64, [u64; 3]>),
        }
        impl Sums {
            fn new(np: usize) -> Sums {
                if np <= 2048 { Sums::Dense(vec![[0; 3]; np * np], np) } else { Sums::Sparse(Default::default()) }
            }
            #[inline]
            fn add(&mut self, a: u32, b: u32, n: [u64; 3]) {
                let x = match self {
                    Sums::Dense(v, np) => &mut v[a as usize * *np + b as usize],
                    Sums::Sparse(m) => m.entry((a as u64) << 32 | b as u64).or_insert([0; 3]),
                };
                for k in 0..3 {
                    x[k] = x[k].saturating_add(n[k]);
                }
            }
            fn list(self) -> Vec<(u32, u32, [u64; 3])> {
                let mut out: Vec<(u32, u32, [u64; 3])> = match self {
                    Sums::Dense(v, np) => v.iter().enumerate().filter(|(_, n)| n[0] > 0)
                        .map(|(i, n)| ((i / np) as u32, (i % np) as u32, *n)).collect(),
                    Sums::Sparse(m) => m.into_iter().map(|(k, n)| ((k >> 32) as u32, k as u32, n)).collect(),
                };
                out.sort_unstable();
                out
            }
        }
        // a pair of one role's predicates is kept once, smaller entry first
        fn both(sums: &mut Sums, list: &[(u32, u64)]) {
            for (i, (p1, c1)) in list.iter().enumerate() {
                sums.add(*p1, *p1, [c1.saturating_mul(*c1), *c1, *c1]);
                for (p2, c2) in &list[i + 1..] {
                    if p1 < p2 {
                        sums.add(*p1, *p2, [c1.saturating_mul(*c2), *c1, *c2]);
                    } else {
                        sums.add(*p2, *p1, [c1.saturating_mul(*c2), *c2, *c1]);
                    }
                }
            }
        }
        let (t2, t3) = (&self.t2, &self.t3);
        // an object's predicates, each with its number of subjects
        let of_object = |k: usize, out: &mut Vec<(u32, u64)>| {
            out.clear();
            for j in self.t4start.get(k) as usize..self.t4start.get(k + 1) as usize {
                let (x, y) = t3.values(self.t4at.get(j) as usize);
                out.push((self.entry(PREDICATE, self.t4vals.get(j)) as u32, (y - x) as u64));
            }
        };
        let (mut mine, mut theirs): (Vec<(u32, u64)>, Vec<(u32, u64)>) = (Vec::new(), Vec::new());
        let (mut ss, mut so) = (Sums::new(np), Sums::new(np));
        for k in 0..self.roles[SUBJECT].n {
            // the subject's predicates, each with its number of objects
            mine.clear();
            let (a, b) = t2.keys_of(k);
            for i in a..b {
                let (x, y) = t2.values(i);
                mine.push((self.entry(PREDICATE, t2.keys.get(i)) as u32, (y - x) as u64));
            }
            both(&mut ss, &mine);
            // the same term as an object
            if let Some(o) = self.translate(SUBJECT, self.id_at(SUBJECT, k), OBJECT) {
                of_object(self.entry(OBJECT, o), &mut theirs);
                for (p1, c1) in &mine {
                    for (p2, c2) in &theirs {
                        so.add(*p1, *p2, [c1.saturating_mul(*c2), *c1, *c2]);
                    }
                }
            }
        }
        let (ss, so) = (ss.list(), so.list());
        let mut oo = Sums::new(np);
        for k in 0..self.roles[OBJECT].n {
            of_object(k, &mut theirs);
            both(&mut oo, &theirs);
        }
        [ss, oo.list(), so]
    }

    /// Works out the pair counts and writes them into the database folder. Returns the bytes written.
    pub fn write_pair_counts(&self, dir: &Path) -> Result<u64, String> {
        let mut bytes = 0;
        for (name, list) in PAIR_FILES.iter().zip(self.pair_counts()) {
            let mut out: Vec<u8> = Vec::with_capacity(list.len() * PAIR_RECORD);
            for (a, b, n) in list {
                out.extend_from_slice(&a.to_le_bytes());
                out.extend_from_slice(&b.to_le_bytes());
                for x in n {
                    out.extend_from_slice(&x.to_le_bytes());
                }
            }
            bytes += out.len() as u64;
            fs::write(dir.join(name), out).map_err(|e| e.to_string())?;
        }
        Ok(bytes)
    }

    /// True when the database has the pair counts.
    pub fn has_pair_counts(&self) -> bool {
        self.pairs.is_some()
    }

    fn pair_get(&self, kind: usize, a: usize, b: usize) -> Option<[u64; 3]> {
        let file = &self.pairs.as_ref()?[kind];
        let m: &[u8] = file.0.as_deref().unwrap_or(&[]);
        let key = (a as u64) << 32 | b as u64;
        let at = |i: usize| {
            let r = &m[i * PAIR_RECORD..];
            (u32::from_le_bytes(r[0..4].try_into().unwrap()) as u64) << 32 | u32::from_le_bytes(r[4..8].try_into().unwrap()) as u64
        };
        let n = m.len() / PAIR_RECORD;
        let i = first(0, n, |i| at(i) < key);
        if i == n || at(i) != key {
            return Some([0; 3]);
        }
        let r = &m[i * PAIR_RECORD + 8..];
        let num = |k: usize| u64::from_le_bytes(r[k * 8..k * 8 + 8].try_into().unwrap());
        Some([num(0), num(1), num(2)])
    }

    /// The join of two predicates, each on its subject (`*_object` false) or its object: (the pairs of triples, one
    /// of each, with the same term in those places; the triples of the first that have such a partner). None when
    /// the database has no pair counts.
    pub fn pair_join(&self, p1: u64, p1_object: bool, p2: u64, p2_object: bool) -> Option<(u64, u64)> {
        let (a, b) = (self.entry(PREDICATE, p1), self.entry(PREDICATE, p2));
        let ordered = |kind: usize| {
            let n = self.pair_get(kind, a.min(b), a.max(b))?;
            Some((n[0], if a <= b { n[1] } else { n[2] }))
        };
        match (p1_object, p2_object) {
            (false, false) => ordered(PAIR_SS),
            (true, true) => ordered(PAIR_OO),
            (false, true) => self.pair_get(PAIR_SO, a, b).map(|n| (n[0], n[1])),
            (true, false) => self.pair_get(PAIR_SO, b, a).map(|n| (n[0], n[2])),
        }
    }

    /// The triples of a predicate, its distinct subjects and its distinct objects.
    pub fn predicate_sizes(&self, p: u64) -> (u64, u64, u64) {
        let (a, b) = self.objects_of(p);
        (self.t3.offs.get(b) - self.t3.offs.get(a), self.t1counts.get(self.entry(PREDICATE, p)), (b - a) as u64)
    }

    // ---------------------------------------------------------------- triple patterns

    /// The keys of table 3 that belong to a predicate: its objects, in value order.
    fn objects_of(&self, p: u64) -> (usize, usize) {
        self.t3.keys_of(self.entry(PREDICATE, p))
    }

    /// The place in table 3 of the key (predicate, object): the object's entry gives its predicates in table 4, and
    /// beside each predicate that place. No search in table 3.
    fn key_of(&self, p: u64, o: u64) -> Option<usize> {
        let k = self.entry(OBJECT, o);
        let (a, b) = (self.t4start.get(k) as usize, self.t4start.get(k + 1) as usize);
        let j = first(a, b, |j| self.t4vals.get(j) < p);
        (j < b && self.t4vals.get(j) == p).then(|| self.t4at.get(j) as usize)
    }

    /// Every triple matching the pattern, as (subject, predicate, object, 0) IDs. The tables hold the union of all
    /// graphs, each triple once, so the last number (once the graph) is always 0.
    pub fn each(&self, s: Option<u64>, p: Option<u64>, o: Option<u64>, f: &mut dyn FnMut(u64, u64, u64, u64) -> bool) {
        let (t2, t3) = (&self.t2, &self.t3);
        match (s, p, o) {
            (Some(s), Some(p), _) => {
                let (a, b) = t2.keys_of(self.entry(SUBJECT, s));
                let at = first(a, b, |i| t2.keys.get(i) < p);
                if at < b && t2.keys.get(at) == p {
                    let (x, y) = t2.values(at);
                    match o {
                        Some(o) => {
                            let j = first(x, y, |j| t2.vals.get(j) < o);
                            if j < y && t2.vals.get(j) == o {
                                f(s, p, o, 0);
                            }
                        }
                        None => {
                            for j in x..y {
                                if !f(s, p, t2.vals.get(j), 0) {
                                    return;
                                }
                            }
                        }
                    }
                }
            }
            (Some(s), None, _) => {
                let (a, b) = t2.keys_of(self.entry(SUBJECT, s));
                for i in a..b {
                    let p = t2.keys.get(i);
                    let (x, y) = t2.values(i);
                    for j in x..y {
                        let v = t2.vals.get(j);
                        if o.is_none_or(|o| o == v) && !f(s, p, v, 0) {
                            return;
                        }
                    }
                }
            }
            (None, Some(p), Some(o)) => self.with_object(p, o, &mut |sv| f(sv, p, o, 0)),
            (None, Some(p), None) => {
                let (a, b) = self.objects_of(p);
                for i in a..b {
                    let ov = t3.keys.get(i);
                    let (x, y) = t3.values(i);
                    for j in x..y {
                        if !f(t3.vals.get(j), p, ov, 0) {
                            return;
                        }
                    }
                }
            }
            (None, None, Some(o)) => {
                let k = self.entry(OBJECT, o);
                for j in self.t4start.get(k) as usize..self.t4start.get(k + 1) as usize {
                    let p = self.t4vals.get(j);
                    let (x, y) = t3.values(self.t4at.get(j) as usize);
                    for i in x..y {
                        if !f(t3.vals.get(i), p, o, 0) {
                            return;
                        }
                    }
                }
            }
            (None, None, None) => {
                for k in 0..self.roles[SUBJECT].n {
                    let sv = self.id_at(SUBJECT, k);
                    let (a, b) = t2.keys_of(k);
                    for i in a..b {
                        let pv = t2.keys.get(i);
                        let (x, y) = t2.values(i);
                        for j in x..y {
                            if !f(sv, pv, t2.vals.get(j), 0) {
                                return;
                            }
                        }
                    }
                }
            }
        }
    }

    /// True when at least one triple matches the pattern. Nothing is read but what finds the place.
    pub fn any(&self, s: Option<u64>, p: Option<u64>, o: Option<u64>) -> bool {
        match (s, p, o) {
            (Some(s), Some(p), None) => {
                let (a, b) = self.t2.keys_of(self.entry(SUBJECT, s));
                let at = first(a, b, |i| self.t2.keys.get(i) < p);
                at < b && self.t2.keys.get(at) == p
            }
            (None, Some(p), Some(o)) => self.key_of(p, o).is_some(),
            (Some(s), None, None) => {
                let (a, b) = self.t2.keys_of(self.entry(SUBJECT, s));
                a < b
            }
            (None, None, Some(o)) => {
                let k = self.entry(OBJECT, o);
                self.t4start.get(k) < self.t4start.get(k + 1)
            }
            _ => {
                let mut found = false;
                self.each(s, p, o, &mut |_, _, _, _| {
                    found = true;
                    false
                });
                found
            }
        }
    }

    /// The subjects of a predicate in rising ID order (table 1), to be read forward.
    pub fn subjects_of(&self, p: u64) -> Subjects<'_> {
        let k = self.entry(PREDICATE, p);
        Subjects { bytes: self.t1vals.get(self.t1start.get(k) as usize, self.t1start.get(k + 1) as usize), at: 0, id: 0 }
    }

    /// How many subjects a predicate has.
    pub fn subjects_count_of(&self, p: u64) -> u64 {
        self.t1counts.get(self.entry(PREDICATE, p))
    }

    /// The places in table 3 of a predicate's objects, in value order (see `object_at` and `subjects_at`).
    pub fn object_places(&self, p: u64) -> (usize, usize) {
        self.objects_of(p)
    }

    /// The first place in `from..end` of table 3 (the objects of one predicate) whose object is `o` or comes after
    /// it. Asked with rising objects and `from` the last answer, it steps forward in doubling steps, so a run of
    /// questions reads the stretch once.
    pub fn object_place_from(&self, from: usize, end: usize, o: u64) -> usize {
        let keys = &self.t3.keys;
        if from >= end || keys.get(from) >= o {
            return from;
        }
        let (mut lo, mut step) = (from, 1);
        while lo + step < end && keys.get(lo + step) < o {
            lo += step;
            step *= 2;
        }
        first(lo + 1, (lo + step).min(end), |i| keys.get(i) < o)
    }

    /// The object at a place of table 3.
    #[inline]
    pub fn object_at(&self, i: usize) -> u64 {
        self.t3.keys.get(i)
    }

    /// The places of the subjects of the (predicate, object) at a place of table 3 (see `subject_at`).
    #[inline]
    pub fn subjects_at(&self, i: usize) -> (usize, usize) {
        self.t3.values(i)
    }

    #[inline]
    pub fn subject_at(&self, j: usize) -> u64 {
        self.t3.vals.get(j)
    }

    /// The subjects of (predicate, object), until `f` returns false.
    fn with_object(&self, p: u64, o: u64, f: &mut dyn FnMut(u64) -> bool) {
        if let Some(i) = self.key_of(p, o) {
            let (x, y) = self.t3.values(i);
            for j in x..y {
                if !f(self.t3.vals.get(j)) {
                    return;
                }
            }
        }
    }

    /// Rows of table 3 under a predicate: (object, number of subjects), in value order.
    fn object_groups(&self, p: u64) -> Vec<(u64, u64)> {
        let (a, b) = self.objects_of(p);
        (a..b).map(|i| {
            let (x, y) = self.t3.values(i);
            (self.t3.keys.get(i), (y - x) as u64)
        }).collect()
    }

    /// Each object of a predicate in table 3 (value order), with its subjects.
    pub fn object_groups_with(&self, p: u64, f: &mut dyn FnMut(u64, Vec<u64>)) {
        let (a, b) = self.objects_of(p);
        for i in a..b {
            let (x, y) = self.t3.values(i);
            f(self.t3.keys.get(i), (x..y).map(|j| self.t3.vals.get(j)).collect());
        }
    }

    /// Object IDs of the string literals that hold every trigram of `piece` (folded): a superset of the literals that
    /// contain it, to be checked by the caller. None when there is no text index or the piece is shorter than three
    /// characters.
    pub fn text_candidates(&self, piece: &str) -> Option<Vec<u64>> {
        let (keys, offs, post) = self.text.as_ref()?;
        let want = grams(&fold(piece));
        if want.is_empty() {
            return None;
        }
        let mut lists: Vec<(usize, usize)> = Vec::new();
        for g in want {
            let (mut lo, mut hi) = (0, keys.len());
            while lo < hi {
                let mid = (lo + hi) / 2;
                if keys.get(mid) < g { lo = mid + 1 } else { hi = mid }
            }
            if lo == keys.len() || keys.get(lo) != g {
                return Some(Vec::new());
            }
            lists.push((offs.get(lo) as usize, offs.get(lo + 1) as usize));
        }
        // the entries of one list, read in rising order
        let read = |a: usize, b: usize, f: &mut dyn FnMut(u64)| {
            let (mut k, mut gap, mut shift) = (0u64, 0u64, 0);
            for byte in post.get(a, b) {
                gap |= ((byte & 0x7f) as u64) << shift;
                if byte & 0x80 != 0 {
                    shift += 7;
                } else {
                    k += gap;
                    f(k);
                    gap = 0;
                    shift = 0;
                }
            }
        };
        lists.sort_by_key(|(a, b)| b - a);
        let (a, b) = lists[0];
        let mut found: Vec<u64> = Vec::new();
        read(a, b, &mut |k| found.push(k));
        for &(a, b) in &lists[1..] {
            // A list far longer than what is left costs more to read than it can remove. The result may then hold
            // entries without that trigram: the caller tests every candidate anyway.
            if found.is_empty() || b - a > 64 * found.len() + 4096 {
                break;
            }
            let mut keep = Vec::with_capacity(found.len());
            let mut i = 0;
            read(a, b, &mut |k| {
                while i < found.len() && found[i] < k {
                    i += 1;
                }
                if i < found.len() && found[i] == k {
                    keep.push(k);
                    i += 1;
                }
            });
            found = keep;
        }
        Some(found.into_iter().map(|k| self.id_at(OBJECT, k as usize)).collect())
    }

    /// How many subjects (predicate, object) has, without reading them.
    pub fn subjects_count(&self, p: u64, o: u64) -> usize {
        self.key_of(p, o).map(|i| {
            let (x, y) = self.t3.values(i);
            y - x
        }).unwrap_or(0)
    }

    /// The subjects of (predicate, object).
    pub fn subjects_with(&self, p: u64, o: u64) -> Vec<u64> {
        let mut out = Vec::new();
        self.with_object(p, o, &mut |s| { out.push(s); true });
        out
    }

    /// Expected number of rows one match of a pattern gives: exact when the subject or the object is a known term,
    /// else the predicate's average fan-out (its triples over its distinct subjects or objects) when that end is
    /// bound to a value not known yet, else the predicate's triples.
    pub fn rows_expected(&self, s: Option<u64>, s_bound: bool, p: Option<u64>, o: Option<u64>, o_bound: bool) -> f64 {
        let Some(p) = p else {
            // no predicate known: the averages over the whole database
            return match (s_bound, o_bound) {
                (true, true) => 1.0,
                (true, false) => self.triples as f64 / self.roles[SUBJECT].n.max(1) as f64,
                (false, true) => self.triples as f64 / self.roles[OBJECT].n.max(1) as f64,
                _ => self.triples as f64,
            };
        };
        let (a, b) = self.objects_of(p);
        let total = (self.t3.offs.get(b) - self.t3.offs.get(a)) as usize;
        let objects = b - a;
        let subjects = self.t1counts.get(self.entry(PREDICATE, p)) as usize;
        if total == 0 {
            return 0.0;
        }
        match (s, o) {
            (Some(s), Some(o)) => {
                let mut n = 0;
                self.each(Some(s), Some(p), Some(o), &mut |_, _, _, _| { n += 1; true });
                n as f64
            }
            (Some(s), None) => {
                let mut n = 0;
                self.each(Some(s), Some(p), None, &mut |_, _, _, _| { n += 1; true });
                if o_bound { (n as f64 / objects.max(1) as f64).max(0.01) } else { n as f64 }
            }
            (None, Some(o)) => {
                let n = self.subjects_count(p, o);
                if s_bound { (n as f64 / subjects.max(1) as f64).max(0.01) } else { n as f64 }
            }
            (None, None) => match (s_bound, o_bound) {
                (true, true) => (total as f64 / (subjects.max(1) as f64 * objects.max(1) as f64)).max(0.001),
                (true, false) => total as f64 / subjects.max(1) as f64,
                (false, true) => total as f64 / objects.max(1) as f64,
                (false, false) => total as f64,
            },
        }
    }

    /// Number of distinct objects of a predicate (its keys in table 3).
    pub fn distinct_objects(&self, p: u64) -> usize {
        let (a, b) = self.objects_of(p);
        b - a
    }

    /// (object, number of subjects) for each distinct object of a predicate, in value order: GROUP BY the object.
    pub fn group_by_object(&self, p: u64) -> Vec<(u64, u64)> {
        self.object_groups(p)
    }

    /// The (subject, object) pairs of a predicate in the order ORDER BY ?o ?s asks, at most `limit` of them, read
    /// from table 3 without sorting the whole predicate. None when table 3's order is not ORDER BY's order for this
    /// predicate: its objects are of several datatypes (each datatype is kept apart in table 3). Then the caller sorts
    /// in the general way.
    /// Objects with equal value (numbers written differently) form one group; inside a group the subjects are in
    /// ORDER BY's order for terms: blank nodes, then IRIs, each by their text.
    pub fn order_by_object(&self, p: u64, desc: bool, limit: usize) -> Option<Vec<(u64, u64)>> {
        let t3 = &self.t3;
        let (a, b) = self.objects_of(p);
        if a == b {
            return Some(Vec::new());
        }
        let dt = self.dt(t3.keys.get(a));
        if self.dt(t3.keys.get(b - 1)) != dt {
            return None;
        }
        let numeric = self.kinds[dt as usize] != SortKind::Text;
        let value = |o: u64| float_of(&self.data(OBJECT, self.entry(OBJECT, o)));
        let same_group = |a: u64, b: u64| a == b || (numeric && value(a).total_cmp(&value(b)) == Ordering::Equal);
        // blank nodes before IRIs; inside each, the registry's order is the order of their text
        let subject_key = |s: &u64| (self.dt(*s) != DT_BLANK, self.entry(SUBJECT, *s));
        let mut out: Vec<(u64, u64)> = Vec::new();
        let (mut lo, mut hi) = (a, b);
        while lo < hi && out.len() < limit {
            // the next group of keys with one value, from the front (ascending) or the back (descending)
            let (from, to) = if desc {
                let o = t3.keys.get(hi - 1);
                let mut k = hi - 1;
                while k > lo && same_group(o, t3.keys.get(k - 1)) {
                    k -= 1;
                }
                (k, hi)
            } else {
                let o = t3.keys.get(lo);
                let mut k = lo + 1;
                while k < hi && same_group(o, t3.keys.get(k)) {
                    k += 1;
                }
                (lo, k)
            };
            let mut group: Vec<(u64, u64)> = Vec::new();
            for i in from..to {
                let o = t3.keys.get(i);
                let (x, y) = t3.values(i);
                group.extend((x..y).map(|j| (t3.vals.get(j), o)));
            }
            if group.len() > 1 {
                group.sort_by_cached_key(|(s, _)| subject_key(s));
            }
            out.extend(group.into_iter().take(limit - out.len()));
            if desc { hi = from } else { lo = to }
        }
        Some(out)
    }

    /// (subject, object) pairs of a predicate whose object is a number that compares to `x` as `op` says. Each numeric
    /// datatype of the predicate is a stretch of table 3 in value order: binary search, then read.
    pub fn filter_number(&self, p: u64, op: &str, x: f64) -> Vec<(u64, u64)> {
        let t3 = &self.t3;
        let mut out = Vec::new();
        let (a, b) = self.objects_of(p);
        let mut i = a;
        while i < b {
            let dt = self.dt(t3.keys.get(i));
            let dt_end = first(i, b, |j| self.dt(t3.keys.get(j)) <= dt);
            let end = dt_end;
            if self.kinds[dt as usize] != SortKind::Text {
                let value = |j: usize| float_of(&self.data(OBJECT, self.entry(OBJECT, t3.keys.get(j))));
                // NaN is last in the order of the registry, and no comparison with it holds
                let end = if x.is_nan() { i } else { first(i, end, |j| !value(j).is_nan()) };
                let lo = first(i, end, |j| value(j) < x);
                let hi = first(lo, end, |j| value(j) <= x);
                let (from, to) = match op {
                    ">" => (hi, end),
                    ">=" => (lo, end),
                    "<" => (i, lo),
                    "<=" => (i, hi),
                    _ => (lo, hi),
                };
                for k in from..to {
                    let o = t3.keys.get(k);
                    let (vx, vy) = t3.values(k);
                    (vx..vy).for_each(|j| out.push((t3.vals.get(j), o)));
                }
            }
            i = dt_end;
        }
        out
    }

    // ---------------------------------------------------------------- named graphs

    /// Does the database keep graphs apart? Without named graphs every triple is in the default graph.
    pub fn has_graphs(&self) -> bool {
        self.tg.is_some()
    }

    /// The IDs of the named graphs.
    pub fn graph_ids(&self) -> Vec<u64> {
        (0..self.roles[GRAPH].n).map(|k| self.id_at(GRAPH, k)).collect()
    }

    /// The named graphs that hold a triple with this subject. (A List names a graph by the number it got when it was
    /// first seen; `graph_numbers` leads from there to its ID.)
    pub fn graphs_of_subject(&self, s: u64) -> Vec<u64> {
        self.list(SUBJECT, s).iter().filter_map(|(n, _)| self.graph_numbers.get(n).copied()).collect()
    }

    /// The keys of one graph in the graph table (0: the default graph): first and end.
    pub fn graph_keys(&self, g: u64) -> (usize, usize) {
        let Some((keys, _, _)) = &self.tg else { return (0, 0) };
        let n = keys.len() / 3;
        let lo = first(0, n, |k| keys.get(k * 3) < g);
        (lo, first(lo, n, |k| keys.get(k * 3) <= g))
    }

    /// The keys of one subject in one graph: first and end.
    pub fn graph_subject_keys(&self, g: u64, s: u64) -> (usize, usize) {
        let Some((keys, _, _)) = &self.tg else { return (0, 0) };
        let n = keys.len() / 3;
        let at = |k: usize| (keys.get(k * 3), keys.get(k * 3 + 1));
        let lo = first(0, n, |k| at(k) < (g, s));
        (lo, first(lo, n, |k| at(k) <= (g, s)))
    }

    /// How many triples a graph holds.
    pub fn graph_size(&self, g: u64) -> u64 {
        let (lo, hi) = self.graph_keys(g);
        if hi <= lo {
            return 0;
        }
        (self.graph_values(hi - 1).1 - self.graph_values(lo).0) as u64
    }

    /// Key `k` of the graph table: subject and predicate.
    pub fn graph_key(&self, k: usize) -> (u64, u64) {
        let (keys, _, _) = self.tg.as_ref().unwrap();
        (keys.get(k * 3 + 1), keys.get(k * 3 + 2))
    }

    /// The objects of key `k` of the graph table: first and end among the values.
    pub fn graph_values(&self, k: usize) -> (usize, usize) {
        let (_, offs, _) = self.tg.as_ref().unwrap();
        (offs.get(k) as usize, offs.get(k + 1) as usize)
    }

    pub fn graph_value(&self, j: usize) -> u64 {
        self.tg.as_ref().unwrap().2.get(j)
    }

    /// The key of (graph, subject, predicate) in the graph table.
    pub fn graph_find(&self, g: u64, s: u64, p: u64) -> Option<usize> {
        let (keys, _, _) = self.tg.as_ref()?;
        let n = keys.len() / 3;
        let at = |k: usize| (keys.get(k * 3), keys.get(k * 3 + 1), keys.get(k * 3 + 2));
        let k = first(0, n, |k| at(k) < (g, s, p));
        (k < n && at(k) == (g, s, p)).then_some(k)
    }

    /// Is the triple (IDs as subject, predicate, object) in the graph? 0 is the default graph. Without named graphs
    /// a triple that is in the database is in the default graph and in no other.
    pub fn in_graph(&self, g: u64, s: u64, p: u64, o: u64) -> bool {
        if self.tg.is_none() {
            return g == 0;
        }
        let Some(k) = self.graph_find(g, s, p) else { return false };
        let (a, b) = self.graph_values(k);
        let j = first(a, b, |j| self.graph_value(j) < o);
        j < b && self.graph_value(j) == o
    }

    /// Is this statement in the database? (graph 0: the default graph)
    pub fn has_statement(&self, g: u64, s: u64, p: u64, o: u64) -> bool {
        if self.tg.is_none() {
            return g == 0 && self.any(Some(s), Some(p), Some(o));
        }
        self.in_graph(g, s, p, o)
    }

    // ---------------------------------------------------------------- a whole database (a change, a dump)

    /// An entry of a registry in its pieces, as the files hold them: datatype, prefix number, Data.
    pub(crate) fn entry_parts(&self, role: usize, k: usize) -> (u8, u16, String) {
        let starts = &self.roles[role].starts;
        let dt = starts.partition_point(|s| *s <= k) - 1;
        (dt as u8, self.roles[role].prefix.get(k) as u16, self.data(role, k))
    }

    /// The List of the entry at a place: [(graph number, count)]; without named graphs one pair for the default graph.
    pub(crate) fn list_at(&self, role: usize, k: usize) -> Vec<(u32, u32)> {
        let r = &self.roles[role];
        match (&r.counts, &r.lists) {
            (Some(c), _) => vec![(0, c.get(k) as u32)],
            (_, Some((lists, off))) => (off.get(k) as usize..off.get(k + 1) as usize)
                .map(|i| (lists.get(i * 2) as u32, lists.get(i * 2 + 1) as u32)).collect(),
            _ => Vec::new(),
        }
    }

    /// The bytes of the Data of a whole role, for their size.
    pub(crate) fn data_bytes(&self, role: usize) -> usize {
        self.roles[role].data.0.as_ref().map_or(0, |m| m.len())
    }

    /// The subjects of the predicate at a place, read forward from table 1.
    pub(crate) fn subjects_at_entry(&self, k: usize) -> Subjects<'_> {
        Subjects { bytes: self.t1vals.get(self.t1start.get(k) as usize, self.t1start.get(k + 1) as usize), at: 0, id: 0 }
    }

    /// The place of a term among the entries of its role.
    pub fn entry_of(&self, role: usize, id: u64) -> usize {
        self.entry(role, id)
    }

    /// A term as a value, as it was when the database was built.
    pub fn term(&self, role: usize, id: u64) -> Term {
        let k = self.entry(role, id);
        let data = self.data(role, k);
        match self.dt(id) {
            DT_IRI => Term::Iri(format!("{}{}", self.prefix_at(role, k), data)),
            DT_BLANK => Term::Blank(data.split_once(':').map(|x| x.1).unwrap_or(&data).to_string()),
            dt => {
                let name = &self.datatypes.names[dt as usize];
                Term::Literal { value: data, datatype: name.strip_prefix("invalid:").unwrap_or(name).to_string() }
            }
        }
    }

    /// Every statement once, as IDs: f(graph, subject, predicate, object), graph 0 for the default graph. With named
    /// graphs in the order of the graph table (graph, subject, predicate, object), else in subject order.
    pub fn each_quad(&self, f: &mut dyn FnMut(u64, u64, u64, u64) -> Result<(), String>) -> Result<(), String> {
        if let Some((keys, _, _)) = &self.tg {
            for k in 0..keys.len() / 3 {
                let g = keys.get(k * 3);
                let (s, p) = self.graph_key(k);
                let (a, b) = self.graph_values(k);
                for j in a..b {
                    f(g, s, p, self.graph_value(j))?;
                }
            }
            return Ok(());
        }
        let mut failed = None;
        self.each(None, None, None, &mut |s, p, o, _| match f(0, s, p, o) {
            Ok(()) => true,
            Err(e) => {
                failed = Some(e);
                false
            }
        });
        failed.map_or(Ok(()), Err)
    }

    /// The highest N among the blank node labels of the form fN.rest, which a build from several files gives to
    /// the nodes of its Nth file; 0 when there is none.
    pub fn highest_file_mark(&self) -> u32 {
        let mut most = 0;
        for role in [GRAPH, SUBJECT, OBJECT] {
            let r = &self.roles[role];
            for k in r.starts[DT_BLANK as usize]..r.starts[DT_BLANK as usize + 1] {
                most = most.max(self.with_data(role, k, |d| crate::builder::file_mark(d.split_once(':').map(|x| x.1).unwrap_or(d))));
            }
        }
        most
    }

    // ---------------------------------------------------------------- joins

    /// Rough size of a pattern, for choosing the order of a join.
    pub fn estimate(&self, s: bool, p: Option<u64>, o: bool) -> u64 {
        match (s, p, o) {
            (true, _, true) => 1,
            (true, _, false) | (false, _, true) => 10,
            (false, Some(p), false) => {
                let (a, b) = self.objects_of(p);
                self.t3.offs.get(b) - self.t3.offs.get(a)
            }
            (false, None, false) => self.triples,
        }
    }

    /// A basic graph pattern: rows of cells for `nvars` variables. Patterns are taken in order of how many positions are
    /// bound, then by estimated size; each new pattern is matched once for each row so far (index nested loop).
    pub fn join(&self, patterns: &[[Slot; 3]], nvars: usize, limit: Option<usize>) -> Vec<Vec<Cell>> {
        const POS_ROLE: [usize; 3] = [SUBJECT, PREDICATE, OBJECT];
        let mut rows: Vec<Vec<Cell>> = vec![vec![UNBOUND; nvars]];
        let mut left: Vec<usize> = (0..patterns.len()).collect();
        let mut bound = vec![false; nvars];
        while !left.is_empty() {
            let pick = *left.iter().min_by_key(|&&i| {
                let t = &patterns[i];
                let is_bound = |x: &Slot| match x { Slot::Id(_) => true, Slot::Var(v) => bound[*v] };
                let free = t.iter().filter(|x| !is_bound(x)).count();
                let p = match t[1] { Slot::Id(p) => Some(p), _ => None };
                (free, self.estimate(is_bound(&t[0]), p, is_bound(&t[2])))
            }).unwrap();
            left.retain(|i| *i != pick);
            let t = patterns[pick];
            let mut next: Vec<Vec<Cell>> = Vec::new();
            let last = left.is_empty();
            'rows: for row in &rows {
                let mut want: [Option<u64>; 3] = [None; 3];
                for (pos, slot) in t.iter().enumerate() {
                    match slot {
                        Slot::Id(id) => want[pos] = Some(*id),
                        Slot::Var(v) if row[*v] != UNBOUND => {
                            let (role, id) = row[*v];
                            match self.translate(role as usize, id, POS_ROLE[pos]) {
                                Some(x) => want[pos] = Some(x),
                                None => continue 'rows, // the term has no ID in this role: no match
                            }
                        }
                        _ => {}
                    }
                }
                let mut emit = |s: u64, p: u64, o: u64, _g: u64| {
                    if last && limit.is_some_and(|l| next.len() >= l) {
                        return false;
                    }
                    let mut r = row.clone();
                    for (pos, val) in [s, p, o].into_iter().enumerate() {
                        if let Slot::Var(v) = t[pos] {
                            if r[*&v] == UNBOUND {
                                r[v] = (POS_ROLE[pos] as u8, val);
                            } else {
                                let (role, id) = r[v];
                                if self.translate(role as usize, id, POS_ROLE[pos]) != Some(val) {
                                    return true; // the same variable twice in one pattern, with different terms
                                }
                            }
                        }
                    }
                    next.push(r);
                    true
                };
                self.each(want[0], want[1], want[2], &mut emit);
                if last && limit.is_some_and(|l| next.len() >= l) {
                    break;
                }
            }
            for slot in t.iter() {
                if let Slot::Var(v) = slot {
                    bound[*v] = true;
                }
            }
            rows = next;
            if rows.is_empty() {
                break;
            }
        }
        rows
    }
}

fn escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            _ => out.push(c),
        }
    }
    out
}
