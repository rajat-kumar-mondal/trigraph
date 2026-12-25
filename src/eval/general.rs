// Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later
//! The queries the join engine does not take whole: GRAPH and FROM, BIND, VALUES, MINUS, EXISTS, subqueries, all
//! property paths, expressions in SELECT. The algebra of section 18 of the recommendation, evaluated over rows of the
//! same kind the join engine uses, which still matches every basic graph pattern.
//!
//! A group is evaluated element by element for the rows so far, as the join engine does it. Handing rows into a
//! nested pattern is the same as joining with it afterwards only where every variable that comes in is first met
//! there in a triple pattern (`safe`); where it is not, the pattern is evaluated on its own and joined.

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};

use super::{check_now, group as fast_group, halted, holding, holding_bytes, want, Answer, Rows, Val};
use crate::expr::{self, Ev, Org, Scope};
use crate::registry::{GRAPH, OBJECT, PREDICATE, SUBJECT};
use crate::sparql::{outside_aggregates, plain_expr, Agg, Element, Expr, Group, PTerm};
use crate::store::Store;
use crate::syntax::{expr_mentions, node_vars, pterm_mention, projected, safe, Ast, Form, Item, Node, Path, Quads};
use crate::term::{Term, XSD};

/// The graphs a pattern is matched in.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Active {
    /// the default graph of the query: every graph, or those named by FROM
    Default,
    /// one named graph
    Graph(u64),
    /// every graph at once, whatever FROM says (GRAPH ?g finds the graphs afterwards)
    Any,
}

struct Cx<'a> {
    st: &'a Store,
    /// values in a row: one for each variable of the query text
    nv: usize,
    vars: &'a [String],
    /// FROM: the graphs merged into the default graph; None when the query names no dataset
    from: Option<Vec<u64>>,
    /// the graphs GRAPH can name
    named: Vec<u64>,
    named_set: HashSet<u64>,
    /// terms the query made that are in no role of the store, and where each is
    extra: RefCell<(Vec<Term>, HashMap<Term, u32>)>,
    /// the graphs of the group whose FILTERs are being tested (for EXISTS)
    active: Cell<Active>,
    /// blank nodes made by BNODE() and by CONSTRUCT
    fresh: Cell<u64>,
    /// the row an expression is being evaluated for, and the blank node each text of BNODE(text) has in a row
    row: Cell<u64>,
    labels: RefCell<HashMap<(String, u64), String>>,
    base: &'a str,
    /// what the label of every blank node made here begins with. An update gives one that no label of the
    /// database has, so a node it makes is never one that is there already.
    mark: &'a str,
}

type R<T> = Result<T, String>;

impl Scope for Cx<'_> {
    fn store(&self) -> &Store {
        self.st
    }

    fn term(&self, x: u32) -> Option<Term> {
        self.extra.borrow().0.get(x as usize).cloned()
    }

    fn base(&self) -> &str {
        self.base
    }

    fn bnode(&self, label: Option<&str>) -> Option<String> {
        let Some(text) = label else { return Some(self.fresh_label()) };
        let key = (text.to_string(), self.row.get());
        if let Some(l) = self.labels.borrow().get(&key) {
            return Some(l.clone());
        }
        let made = self.fresh_label();
        self.labels.borrow_mut().insert(key, made.clone());
        Some(made)
    }

    fn exists(&self, pattern: &Node, row: &[Val]) -> Option<bool> {
        let active = self.active.get();
        let mut one = Rows::new(self.nv);
        one.push(row);
        // the row's values are put into the pattern: that is what EXISTS means (18.6, substitute)
        let found = eval_node(self, pattern, one, active, true, Some(1));
        self.active.set(active);
        found.ok().map(|rows| !rows.is_empty())
    }
}

impl<'a> Cx<'a> {
    /// A blank node label no data and no other call has.
    fn fresh_label(&self) -> String {
        self.fresh.set(self.fresh.get() + 1);
        format!("{}q{}", self.mark, self.fresh.get())
    }

    /// Says that the next expressions are for another row (for BNODE with a text).
    fn next_row(&self) {
        self.row.set(self.row.get() + 1);
    }

    /// The cell for a term: where it is in the store (as an object first, then subject, predicate, graph), or its
    /// place among the query's own terms.
    fn intern(&self, t: Term) -> Val {
        for role in [OBJECT, SUBJECT, PREDICATE, GRAPH] {
            if let Some(id) = self.st.lookup(role, &t) {
                return Val::T(role as u8, id);
            }
        }
        let mut extra = self.extra.borrow_mut();
        if let Some(k) = extra.1.get(&t) {
            return Val::X(*k);
        }
        let k = extra.0.len() as u32;
        extra.0.push(t.clone());
        extra.1.insert(t, k);
        Val::X(k)
    }

    /// The cell for the value of an expression; None for an error.
    fn cell(&self, v: &Ev) -> Val {
        match v {
            Ev::Err => Val::None,
            Ev::Bool(_, Org::At(role, id)) | Ev::Num(_, Org::At(role, id)) | Ev::Date(_, Org::At(role, id)) => self.norm(Val::T(*role, *id)),
            other => match expr::term_of(self.st, other) {
                Some(t) => self.intern(t),
                None => Val::None,
            },
        }
    }

    /// The same term in the role that stands for it everywhere: object if it is one, else subject, predicate, graph.
    /// Two cells of one term are then equal.
    fn norm(&self, v: Val) -> Val {
        match v {
            Val::T(role, id) => {
                for to in [OBJECT, SUBJECT, PREDICATE, GRAPH] {
                    if to == role as usize {
                        return v;
                    }
                    if let Some(x) = self.st.translate(role as usize, id, to) {
                        return Val::T(to as u8, x);
                    }
                }
                v
            }
            Val::I(n) => self.intern(Term::Literal { value: n.to_string(), datatype: format!("{XSD}integer") }),
            other => other,
        }
    }

    fn same(&self, x: Val, y: Val) -> bool {
        x == y || self.norm(x) == self.norm(y)
    }

    /// The ID of a cell's term in a role; None when the term is not in that role.
    fn role_id(&self, v: Val, role: usize) -> Option<u64> {
        match v {
            Val::T(r, id) => self.st.translate(r as usize, id, role),
            _ => None,
        }
    }

    fn term_of(&self, v: Val) -> Option<Term> {
        match v {
            Val::None => None,
            Val::X(x) => self.term(x),
            other => expr::term_of(self.st, &expr::value(self.st, other)),
        }
    }

    /// The graphs a triple must be in; None when any graph will do.
    fn graphs(&self, active: Active) -> Option<Vec<u64>> {
        match active {
            Active::Any => None,
            Active::Default => self.from.clone(),
            Active::Graph(g) => Some(vec![g]),
        }
    }

    fn hidden(&self, v: usize) -> bool {
        self.vars[v].starts_with('.')
    }
}

/// For each variable: is it bound in some row, and in every row?
fn bound(rows: &Rows, nv: usize) -> (Vec<bool>, Vec<bool>) {
    let mut any = vec![false; nv];
    let mut all = vec![!rows.is_empty(); nv];
    for r in rows.iter() {
        for v in 0..nv {
            if r[v] == Val::None {
                all[v] = false;
            } else {
                any[v] = true;
            }
        }
    }
    (any, all)
}

// ---------------------------------------------------------------- joins of rows

/// The role all cells of a column have, when they have one.
fn column_role(rows: &Rows, v: usize) -> Option<u8> {
    let mut role = None;
    for r in rows.iter() {
        match r[v] {
            Val::T(x, _) if *role.get_or_insert(x) == x => {}
            Val::None => {}
            _ => return None,
        }
    }
    role
}

struct Sides {
    /// variables bound in every row of both sides: rows are matched by hashing these
    key: Vec<usize>,
    /// which of them must be put in one role first, because the two sides hold them in different roles
    turn: Vec<bool>,
    /// variables bound on both sides, but not in every row: checked pair by pair
    loose: Vec<usize>,
}

fn sides(a: &Rows, b: &Rows, nv: usize) -> Sides {
    let ((aa, al), (ba, bl)) = (bound(a, nv), bound(b, nv));
    let shared: Vec<usize> = (0..nv).filter(|v| aa[*v] && ba[*v]).collect();
    let key: Vec<usize> = shared.iter().copied().filter(|v| al[*v] && bl[*v]).collect();
    let turn = key.iter().map(|v| match (column_role(a, *v), column_role(b, *v)) {
        (Some(x), Some(y)) => x != y,
        _ => true,
    }).collect();
    let loose = shared.into_iter().filter(|v| !key.contains(v)).collect();
    Sides { key, turn, loose }
}

fn key_of(cx: &Cx, s: &Sides, r: &[Val]) -> Vec<Val> {
    s.key.iter().zip(&s.turn).map(|(v, turn)| if *turn { cx.norm(r[*v]) } else { r[*v] }).collect()
}

fn fits(cx: &Cx, s: &Sides, x: &[Val], y: &[Val]) -> bool {
    s.loose.iter().all(|v| x[*v] == Val::None || y[*v] == Val::None || cx.same(x[*v], y[*v]))
}

fn merged(x: &[Val], y: &[Val]) -> Vec<Val> {
    x.iter().zip(y).map(|(a, b)| if *a == Val::None { *b } else { *a }).collect()
}

/// For each row of `a`: the rows of `b` that go together with it (the same value wherever both are bound).
fn matches<'r>(cx: &Cx, a: &Rows, b: &'r Rows, mut each: impl FnMut(&[Val], &mut dyn Iterator<Item = &'r [Val]>) -> bool) {
    let s = sides(a, b, cx.nv);
    if s.key.is_empty() {
        for x in a.iter() {
            if halted() || !each(x, &mut b.iter().filter(|y| fits(cx, &s, x, y))) {
                return;
            }
        }
        return;
    }
    let mut table: HashMap<Vec<Val>, Vec<u32>> = HashMap::new();
    for (j, y) in b.iter().enumerate() {
        // (a check that comes once in many rows looks at the clock itself: halted() does so once in 4,096 calls)
        if j & 0xfff == 0xfff && check_now() {
            return;
        }
        table.entry(key_of(cx, &s, y)).or_default().push(j as u32);
    }
    let none: Vec<u32> = Vec::new();
    for (i, x) in a.iter().enumerate() {
        if i & 0xfff == 0 && check_now() {
            return;
        }
        let found = table.get(&key_of(cx, &s, x)).unwrap_or(&none);
        if !each(x, &mut found.iter().map(|j| b.row(*j as usize)).filter(|y| fits(cx, &s, x, y))) {
            return;
        }
    }
}

fn join(cx: &Cx, a: &Rows, b: &Rows) -> Rows {
    let mut out = Rows::new(cx.nv);
    if a.is_empty() || b.is_empty() {
        return out;
    }
    matches(cx, a, b, |x, ys| {
        for y in ys {
            out.push(&merged(x, y));
        }
        !(out.len() & 0xfff == 0 && holding(out.len(), cx.nv))
    });
    out
}

/// LeftJoin (18.5): a row of `a` with each row of `b` that goes with it and passes the condition, or alone.
fn left_join(cx: &Cx, a: &Rows, b: &Rows, cond: Option<&Expr>) -> Rows {
    let mut out = Rows::new(cx.nv);
    matches(cx, a, b, |x, ys| {
        let mut any = false;
        for y in ys {
            let row = merged(x, y);
            if cond.is_none_or(|c| expr::truth(cx, c, &row)) {
                out.push(&row);
                any = true;
            }
        }
        if !any {
            out.push(x);
        }
        !(out.len() & 0xfff == 0 && holding(out.len(), cx.nv))
    });
    out
}

/// Minus (18.5): the rows of `a` for which no row of `b` goes with them while sharing a bound variable.
fn minus(cx: &Cx, a: &Rows, b: &Rows) -> Rows {
    let mut out = Rows::new(cx.nv);
    if b.is_empty() {
        return a.clone();
    }
    matches(cx, a, b, |x, ys| {
        let mut gone = false;
        for y in ys {
            if x.iter().zip(y).any(|(p, q)| *p != Val::None && *q != Val::None) {
                gone = true;
                break;
            }
        }
        if !gone {
            out.push(x);
        }
        true
    });
    out
}

// ---------------------------------------------------------------- basic graph patterns

/// Is the triple a pattern stands for in this row in one of the graphs?
fn in_graphs(cx: &Cx, t: &[PTerm; 3], row: &[Val], graphs: &[u64]) -> bool {
    let (Ok(Some(s)), Ok(Some(p)), Ok(Some(o))) = (want(cx.st, &t[0], 0, row), want(cx.st, &t[1], 1, row), want(cx.st, &t[2], 2, row)) else {
        return false;
    };
    graphs.iter().any(|g| cx.st.in_graph(*g, s, p, o))
}

fn pattern_vars(items: &[Item], nv: usize, triples_only: bool) -> Vec<bool> {
    let mut out = vec![false; nv];
    for it in items {
        match it {
            Item::T(t) => t.iter().for_each(|x| pterm_mention(x, &mut out)),
            Item::P(s, _, o) if !triples_only => {
                pterm_mention(s, &mut out);
                pterm_mention(o, &mut out);
            }
            Item::P(..) => {}
        }
    }
    out
}

/// The rows extended by a basic graph pattern. The triple patterns go to the join engine, with the FILTERs of the
/// group that read their variables only (those are taken out of `pending`); the rows are then kept where every
/// triple is in the graphs asked for; the property paths follow.
fn bgp(cx: &Cx, items: &[Item], mut rows: Rows, active: Active, pending: &mut Vec<&Expr>, need: Option<usize>) -> R<Rows> {
    let nv = cx.nv;
    let triples: Vec<&[PTerm; 3]> = items.iter().filter_map(|i| match i { Item::T(t) => Some(t), Item::P(..) => None }).collect();
    let graphs = cx.graphs(active);
    if graphs.as_ref().is_some_and(|g| g.is_empty()) {
        return Ok(Rows::new(nv));
    }
    let need = if triples.len() == items.len() { need } else { None };
    if let (Some(gs), false) = (&graphs, triples.is_empty()) {
        // Some graphs only. Their triples are read from the graph table when that is the shorter way: when the
        // graphs are small beside what the patterns match in all graphs, or when only some rows are wanted.
        let tv = pattern_vars(items, nv, true);
        let all = bound(&rows, nv).1;
        let size: u64 = gs.iter().map(|g| cx.st.graph_size(*g)).sum();
        let least = triples.iter().map(|t| {
            let fixed = |pos: usize| match &t[pos] {
                PTerm::Term(_) => true,
                PTerm::Var(v) => all[*v],
            };
            let p = match &t[1] {
                PTerm::Term(term) => cx.st.lookup(PREDICATE, term),
                PTerm::Var(_) => None,
            };
            cx.st.estimate(fixed(0), p, fixed(2))
        }).min().unwrap_or(0);
        if cx.st.has_graphs() && (need.is_some() || size <= least.saturating_mul(4)) {
            rows.retain(|r| (0..nv).all(|v| !tv[v] || !matches!(r[v], Val::X(_) | Val::I(_))));
            // FILTERs that read these variables only are tested on each row as it is made
            let mut inside: Vec<&Expr> = Vec::new();
            pending.retain(|f| {
                let mut m = vec![false; nv];
                expr_mentions(f, &mut m);
                let here = plain_expr(f) == Ok(true) && (0..nv).all(|v| !m[v] || tv[v]);
                if here {
                    inside.push(f);
                }
                !here
            });
            let need = if pending.is_empty() { need } else { None };
            rows = graph_bgp(cx, &triples, &rows, gs, &inside, need);
            for it in items {
                if let Item::P(s, p, o) = it {
                    rows = path(cx, s, p, o, rows, active);
                }
            }
            return Ok(rows);
        }
    }
    if !triples.is_empty() {
        let tv = pattern_vars(items, nv, true);
        // a variable that holds a term which is in no triple cannot be matched
        rows.retain(|r| (0..nv).all(|v| !tv[v] || !matches!(r[v], Val::X(_) | Val::I(_))));
        let mut g: Group = triples.iter().map(|t| Element::Triple((*t).clone())).collect();
        pending.retain(|f| {
            let mut m = vec![false; nv];
            expr_mentions(f, &mut m);
            let inside = plain_expr(f) == Ok(true) && (0..nv).all(|v| !m[v] || tv[v]);
            if inside {
                g.push(Element::Filter((*f).clone()));
            }
            !inside
        });
        // without a graph check after it, the join engine can stop at the rows wanted
        let stop = if graphs.is_none() && pending.is_empty() { need } else { None };
        rows = fast_group(cx.st, &g, rows, nv, stop)?;
        if let Some(graphs) = &graphs {
            rows.retain(|r| triples.iter().all(|t| in_graphs(cx, t, r, graphs)));
        }
    }
    for it in items {
        if let Item::P(s, p, o) = it {
            rows = path(cx, s, p, o, rows, active);
        }
    }
    Ok(rows)
}

/// The triples of some graphs that fit a pattern, each once: `f` gets subject, predicate and object, and says
/// whether to go on. The graph table is in the order graph, subject, predicate, so a known subject is looked up;
/// a known object goes through the tables of all graphs, with a check of the graph; else the graph is read.
fn graph_triples(cx: &Cx, graphs: &[u64], s: Option<u64>, p: Option<u64>, o: Option<u64>, f: &mut dyn FnMut(u64, u64, u64) -> bool) -> bool {
    let st = cx.st;
    for (gi, &g) in graphs.iter().enumerate() {
        // a triple that an earlier graph of the list holds too was given there
        let fresh = |sv: u64, pv: u64, ov: u64| !graphs[..gi].iter().any(|h| st.in_graph(*h, sv, pv, ov));
        let mut go = true;
        let key = |k: usize, f: &mut dyn FnMut(u64, u64, u64) -> bool| -> bool {
            let (sv, pv) = st.graph_key(k);
            let (a, b) = st.graph_values(k);
            match o {
                Some(ov) => {
                    let (mut lo, mut hi) = (a, b);
                    while lo < hi {
                        let mid = (lo + hi) / 2;
                        if st.graph_value(mid) < ov { lo = mid + 1 } else { hi = mid }
                    }
                    !(lo < b && st.graph_value(lo) == ov && fresh(sv, pv, ov)) || f(sv, pv, ov)
                }
                None => (a..b).all(|j| {
                    let ov = st.graph_value(j);
                    !fresh(sv, pv, ov) || f(sv, pv, ov)
                }),
            }
        };
        match (s, p, o) {
            (Some(sv), Some(pv), _) => {
                if let Some(k) = st.graph_find(g, sv, pv) {
                    go = key(k, f);
                }
            }
            (Some(sv), None, _) => {
                let (lo, hi) = st.graph_subject_keys(g, sv);
                go = (lo..hi).all(|k| key(k, f));
            }
            (None, _, Some(_)) => {
                st.each(None, p, o, &mut |sv, pv, ov, _| {
                    go = !(st.in_graph(g, sv, pv, ov) && fresh(sv, pv, ov)) || f(sv, pv, ov);
                    go
                });
            }
            (None, Some(pv), None) if st.estimate(false, Some(pv), false) < st.graph_size(g) => {
                st.each(None, p, None, &mut |sv, pv, ov, _| {
                    go = !(st.in_graph(g, sv, pv, ov) && fresh(sv, pv, ov)) || f(sv, pv, ov);
                    go
                });
            }
            (None, _, None) => {
                let (lo, hi) = st.graph_keys(g);
                go = (lo..hi).all(|k| (k & 0xfff != 0 || !check_now()) && (p.is_none_or(|pv| st.graph_key(k).1 == pv)) .then(|| key(k, f)).unwrap_or(true));
            }
        }
        if !go {
            return false;
        }
    }
    true
}

/// A basic graph pattern matched in some graphs by going through the graph table, pattern after pattern: the
/// pattern with the most places known goes first. Stops at `need` rows.
fn graph_bgp(cx: &Cx, triples: &[&[PTerm; 3]], input: &Rows, graphs: &[u64], filters: &[&Expr], need: Option<usize>) -> Rows {
    let nv = cx.nv;
    let mut out = Rows::new(nv);
    // the order: by what is known when the pattern's turn comes (subject and predicate, subject, object, predicate)
    let mut known = bound(input, nv).1;
    let mut left: Vec<usize> = (0..triples.len()).collect();
    let mut order = Vec::new();
    while !left.is_empty() {
        let rank = |t: &[PTerm; 3]| {
            let k = |pos: usize| match &t[pos] {
                PTerm::Term(_) => true,
                PTerm::Var(v) => known[*v],
            };
            match (k(0), k(1), k(2)) {
                (true, true, _) => 0,
                (true, false, _) => 1,
                (false, _, true) => 2,
                (false, true, false) => 3,
                _ => 4,
            }
        };
        let at = (0..left.len()).min_by_key(|i| rank(triples[left[*i]])).unwrap();
        let k = left.remove(at);
        triples[k].iter().for_each(|x| pterm_mention(x, &mut known));
        order.push(k);
    }
    fn step(cx: &Cx, triples: &[&[PTerm; 3]], order: &[usize], graphs: &[u64], filters: &[&Expr], need: Option<usize>, row: &mut Vec<Val>, out: &mut Rows) -> bool {
        let Some((first, rest)) = order.split_first() else {
            if filters.iter().all(|f| expr::truth(cx, f, row)) {
                out.push(row);
            }
            return !need.is_some_and(|n| out.len() >= n) && !(out.len() & 0xfff == 0xfff && holding(out.len(), cx.nv));
        };
        if halted() {
            return false; // (asked at every step, whether rows come out or not)
        }
        let t = triples[*first];
        let (Ok(s), Ok(p), Ok(o)) = (want(cx.st, &t[0], 0, row), want(cx.st, &t[1], 1, row), want(cx.st, &t[2], 2, row)) else {
            return true; // a term of the pattern is not in that place anywhere
        };
        graph_triples(cx, graphs, s, p, o, &mut |sv, pv, ov| {
            let before = row.clone();
            let mut ok = true;
            for (pos, id) in [(0usize, sv), (1, pv), (2, ov)] {
                if let PTerm::Var(v) = &t[pos] {
                    let role = [SUBJECT, PREDICATE, OBJECT][pos];
                    match row[*v] {
                        Val::None => row[*v] = Val::T(role as u8, id),
                        Val::T(r, x) => ok = ok && cx.st.translate(r as usize, x, role) == Some(id),
                        _ => ok = false,
                    }
                }
            }
            let go = !ok || step(cx, triples, rest, graphs, filters, need, row, out);
            row.copy_from_slice(&before);
            go
        })
    }
    for r in input.iter() {
        let mut row = r.to_vec();
        if !step(cx, triples, &order, graphs, filters, need, &mut row, &mut out) {
            break;
        }
    }
    out
}

// ---------------------------------------------------------------- property paths

/// The triples that fit, as (predicate, subject, object) with the ends in the role that stands for them.
fn edges(cx: &Cx, s: Option<Val>, p: Option<u64>, o: Option<Val>, active: Active) -> Vec<(u64, Val, Val)> {
    let mut out = Vec::new();
    let sid = match s {
        Some(v) => match cx.role_id(v, SUBJECT) {
            Some(x) => Some(x),
            None => return out,
        },
        None => None,
    };
    let oid = match o {
        Some(v) => match cx.role_id(v, OBJECT) {
            Some(x) => Some(x),
            None => return out,
        },
        None => None,
    };
    let graphs = cx.graphs(active);
    let mut n = 0usize;
    cx.st.each(sid, p, oid, &mut |sv, pv, ov, _| {
        if graphs.as_ref().is_none_or(|gs| gs.iter().any(|g| cx.st.in_graph(*g, sv, pv, ov))) {
            out.push((pv, cx.norm(Val::T(SUBJECT as u8, sv)), Val::T(OBJECT as u8, ov)));
        }
        n += 1;
        !(n & 0xfff == 0 && (check_now() || holding(out.len(), 3)))
    });
    out
}

/// Every node of the graphs in view: each subject and each object, once.
fn nodes(cx: &Cx, active: Active) -> Vec<Val> {
    let mut seen: HashSet<Val> = HashSet::new();
    for (_, s, o) in edges(cx, None, None, None, active) {
        seen.insert(s);
        seen.insert(o);
    }
    seen.into_iter().collect()
}

/// Every node reached from `start` by going along the path once or more (the procedure ALP of 18.4), each once.
fn reach(cx: &Cx, inner: &Path, start: Val, forward: bool, at_least_one: bool, active: Active) -> Vec<Val> {
    let mut seen: HashSet<Val> = HashSet::new();
    let mut out = Vec::new();
    if !at_least_one {
        seen.insert(start);
        out.push(start);
    }
    let mut frontier = vec![start];
    while !frontier.is_empty() && !check_now() {
        let mut next = Vec::new();
        for node in frontier {
            let found = if forward { pairs(cx, inner, Some(node), None, active) } else { pairs(cx, inner, None, Some(node), active) };
            for (a, b) in found {
                let y = if forward { b } else { a };
                if seen.insert(y) {
                    out.push(y);
                    next.push(y);
                }
            }
        }
        frontier = next;
    }
    out
}

/// The pairs of nodes a path joins, with the ends given where they are known. Sequences, alternatives, inverses and
/// negated sets keep a pair as often as it is found; "?", "*" and "+" give each pair once (18.4).
fn pairs(cx: &Cx, p: &Path, s: Option<Val>, o: Option<Val>, active: Active) -> Vec<(Val, Val)> {
    match p {
        Path::Link(t) => match cx.st.lookup(PREDICATE, t) {
            Some(pid) => edges(cx, s, Some(pid), o, active).into_iter().map(|(_, a, b)| (a, b)).collect(),
            None => Vec::new(),
        },
        Path::Inv(inner) => pairs(cx, inner, o, s, active).into_iter().map(|(a, b)| (b, a)).collect(),
        Path::Alt(parts) => parts.iter().flat_map(|q| pairs(cx, q, s, o, active)).collect(),
        Path::Seq(parts) => {
            let mut out = Vec::new();
            if s.is_none() && o.is_some() {
                // from the end that is known, so the join stays small
                let (last, init) = parts.split_last().unwrap();
                let init = if init.len() == 1 { init[0].clone() } else { Path::Seq(init.to_vec()) };
                for (mid, z) in pairs(cx, last, None, o, active) {
                    out.extend(pairs(cx, &init, None, Some(mid), active).into_iter().map(|(x, _)| (x, z)));
                }
            } else {
                let (first, rest) = parts.split_first().unwrap();
                let rest = if rest.len() == 1 { rest[0].clone() } else { Path::Seq(rest.to_vec()) };
                for (x, mid) in pairs(cx, first, s, None, active) {
                    out.extend(pairs(cx, &rest, Some(mid), o, active).into_iter().map(|(_, z)| (x, z)));
                }
            }
            out
        }
        Path::Neg(members) => {
            let ids = |inverse: bool| -> Vec<u64> {
                members.iter().filter(|m| m.1 == inverse).filter_map(|m| cx.st.lookup(PREDICATE, &m.0)).collect()
            };
            let (forward, inverse) = (ids(false), ids(true));
            let (has_forward, has_inverse) = (members.iter().any(|m| !m.1), members.iter().any(|m| m.1));
            let mut out = Vec::new();
            if has_forward || !has_inverse {
                out.extend(edges(cx, s, None, o, active).into_iter().filter(|e| !forward.contains(&e.0)).map(|(_, a, b)| (a, b)));
            }
            if has_inverse {
                out.extend(edges(cx, o, None, s, active).into_iter().filter(|e| !inverse.contains(&e.0)).map(|(_, a, b)| (b, a)));
            }
            out
        }
        Path::Mod(inner, '?') => {
            let mut seen: HashSet<(Val, Val)> = HashSet::new();
            let mut out = Vec::new();
            let zero: Vec<(Val, Val)> = match (s, o) {
                (Some(a), Some(b)) => if cx.same(a, b) { vec![(a, a)] } else { Vec::new() },
                (Some(a), None) | (None, Some(a)) => vec![(a, a)],
                (None, None) => nodes(cx, active).into_iter().map(|n| (n, n)).collect(),
            };
            for pair in zero.into_iter().chain(pairs(cx, inner, s, o, active)) {
                if seen.insert(pair) {
                    out.push(pair);
                }
            }
            out
        }
        Path::Mod(inner, m) => {
            let plus = *m == '+';
            match (s, o) {
                (Some(a), _) => reach(cx, inner, a, true, plus, active).into_iter()
                    .filter(|y| o.is_none_or(|b| cx.same(*y, b))).map(|y| (a, y)).collect(),
                (None, Some(b)) => reach(cx, inner, b, false, plus, active).into_iter().map(|x| (x, b)).collect(),
                (None, None) => {
                    let starts: Vec<Val> = if plus {
                        let mut seen = HashSet::new();
                        pairs(cx, inner, None, None, active).into_iter().map(|(a, _)| a).filter(|a| seen.insert(*a)).collect()
                    } else {
                        nodes(cx, active)
                    };
                    let mut out = Vec::new();
                    for x in starts {
                        if check_now() || holding(out.len(), 2) {
                            break;
                        }
                        out.extend(reach(cx, inner, x, true, plus, active).into_iter().map(|y| (x, y)));
                    }
                    out
                }
            }
        }
    }
}

/// The value at an end of a path: the constant, or what the row holds for the variable.
fn end_value(cx: &Cx, t: &PTerm, row: &[Val]) -> Option<Val> {
    match t {
        PTerm::Term(term) => Some(cx.intern(term.clone())),
        PTerm::Var(v) => match row[*v] {
            Val::None => None,
            x => Some(cx.norm(x)),
        },
    }
}

fn path(cx: &Cx, s: &PTerm, p: &Path, o: &PTerm, rows: Rows, active: Active) -> Rows {
    let mut out = Rows::new(cx.nv);
    // rows often come with the same ends: each pair of ends is walked once
    let mut done: HashMap<(Option<Val>, Option<Val>), Vec<(Val, Val)>> = HashMap::new();
    for row in rows.iter() {
        if halted() || (out.len() & 0xfff == 0xfff && holding(out.len(), cx.nv)) {
            break;
        }
        let ends = (end_value(cx, s, row), end_value(cx, o, row));
        let found = done.entry(ends).or_insert_with(|| pairs(cx, p, ends.0, ends.1, active));
        for (a, b) in found.iter() {
            let mut r = row.to_vec();
            let mut ok = true;
            for (t, value) in [(s, *a), (o, *b)] {
                if let PTerm::Var(v) = t {
                    if r[*v] == Val::None {
                        r[*v] = value;
                    } else {
                        ok = ok && cx.same(r[*v], value);
                    }
                }
            }
            if ok {
                out.push(&r);
            }
        }
    }
    out
}

// ---------------------------------------------------------------- patterns

/// The rows joined with a pattern: handed in where that is the same thing, else evaluated apart and joined.
fn apply(cx: &Cx, n: &Node, rows: Rows, active: Active, force: bool, need: Option<usize>) -> R<Rows> {
    if force || safe(n, &bound(&rows, cx.nv).0, cx.nv) {
        return eval_node(cx, n, rows, active, force, need);
    }
    let alone = eval_node(cx, n, Rows::unit(cx.nv), active, false, None)?;
    Ok(join(cx, &rows, &alone))
}

/// `need`: the rows wanted at all (from LIMIT, when nothing after the pattern reorders or drops rows). A pattern may
/// stop when it has that many; it may also give more.
fn eval_node(cx: &Cx, n: &Node, input: Rows, active: Active, force: bool, need: Option<usize>) -> R<Rows> {
    match n {
        Node::Group(els, filters) => eval_group(cx, els, filters, input, active, force, need),
        Node::Union(alts) => {
            let mut out = Rows::new(cx.nv);
            for a in alts {
                if need.is_some_and(|n| out.len() >= n) {
                    break;
                }
                out.extend(&apply(cx, a, input.clone(), active, force, need.map(|n| n - out.len()))?);
                if holding(out.len(), cx.nv) {
                    return Ok(Rows::new(cx.nv));
                }
            }
            Ok(out)
        }
        Node::Graph(g, inner) => graph(cx, g, inner, input, active, force, need),
        other => eval_group(cx, std::slice::from_ref(other), &[], input, active, force, need),
    }
}

fn eval_group(cx: &Cx, els: &[Node], filters: &[Expr], input: Rows, active: Active, force: bool, need: Option<usize>) -> R<Rows> {
    let nv = cx.nv;
    let mut rows = input;
    let mut pending: Vec<&Expr> = filters.iter().collect();
    for (i, el) in els.iter().enumerate() {
        if rows.is_empty() {
            return Ok(rows);
        }
        // only the last element can stop early, and only when no FILTER of the group is left to drop its rows
        let need = if i + 1 == els.len() { need } else { None };
        let need_unfiltered = if pending.is_empty() { need } else { None };
        match el {
            Node::Bgp(items) => rows = bgp(cx, items, rows, active, &mut pending, need)?,
            Node::Bind(v, e) => {
                cx.active.set(active);
                let mut out = Rows::new(nv);
                for r in rows.iter() {
                    cx.next_row();
                    let value = cx.cell(&expr::eval(cx, e, r));
                    let mut row = r.to_vec();
                    if row[*v] == Val::None {
                        row[*v] = value;
                    } else if value == Val::None || !cx.same(row[*v], value) {
                        continue; // the variable came in with another value: the rows do not go together
                    }
                    out.push(&row);
                }
                rows = out;
            }
            Node::Optional(inner, cond) => rows = optional(cx, inner, cond.as_ref(), rows, active, force, need_unfiltered)?,
            Node::Minus(inner) => {
                let right = eval_node(cx, inner, Rows::unit(nv), active, false, None)?;
                rows = minus(cx, &rows, &right);
            }
            Node::Values(vs, data) => rows = join(cx, &rows, &values(cx, vs, data)),
            Node::Sub(q) => {
                let (_, right) = solve(cx, q, active)?;
                rows = join(cx, &rows, &right);
            }
            Node::Group(..) | Node::Union(_) | Node::Graph(..) => rows = apply(cx, el, rows, active, force, need_unfiltered)?,
        }
        if check_now() || holding(rows.len(), nv) {
            return Ok(Rows::new(nv));
        }
    }
    if !pending.is_empty() {
        cx.active.set(active);
        rows.retain(|r| {
            cx.next_row();
            pending.iter().all(|f| expr::truth(cx, f, r))
        });
    }
    Ok(rows)
}

fn optional(cx: &Cx, inner: &Node, cond: Option<&Expr>, rows: Rows, active: Active, force: bool, need: Option<usize>) -> R<Rows> {
    let nv = cx.nv;
    if !(force || safe(inner, &bound(&rows, nv).0, nv)) {
        let right = eval_node(cx, inner, Rows::unit(nv), active, false, None)?;
        cx.active.set(active);
        return Ok(left_join(cx, &rows, &right, cond));
    }
    // row by row: the optional part for this row's values, or the row alone
    let mut out = Rows::new(nv);
    let mut one = Rows::unit(nv);
    for (i, r) in rows.iter().enumerate() {
        if i & 0xff == 0 && (check_now() || holding(out.len(), nv)) {
            return Ok(Rows::new(nv));
        }
        if need.is_some_and(|n| out.len() >= n) {
            break;
        }
        one.vals.copy_from_slice(r);
        let mut got = eval_node(cx, inner, one.clone(), active, force, None)?;
        if let Some(c) = cond {
            cx.active.set(active);
            got.retain(|x| expr::truth(cx, c, x));
        }
        if got.is_empty() { out.push(r) } else { out.extend(&got) }
    }
    Ok(out)
}

fn values(cx: &Cx, vs: &[usize], data: &[Vec<Option<Term>>]) -> Rows {
    let mut out = Rows::new(cx.nv);
    for line in data {
        let mut row = vec![Val::None; cx.nv];
        for (v, t) in vs.iter().zip(line) {
            if let Some(t) = t {
                row[*v] = cx.intern(t.clone());
            }
        }
        out.push(&row);
    }
    out
}

fn graph(cx: &Cx, g: &PTerm, inner: &Node, input: Rows, _active: Active, force: bool, need: Option<usize>) -> R<Rows> {
    let nv = cx.nv;
    let v = match g {
        PTerm::Term(t) => {
            return match cx.st.lookup(GRAPH, t) {
                Some(id) if cx.named_set.contains(&id) => apply(cx, inner, input, Active::Graph(id), force, need),
                _ => Ok(Rows::new(nv)),
            };
        }
        PTerm::Var(v) => *v,
    };
    // One basic graph pattern of triples: matched in every graph at once. The triples of each row then say which
    // graphs hold them all, starting from the graphs of the first triple's subject.
    if let Node::Group(els, filters) = inner {
        if let [Node::Bgp(items)] = els.as_slice() {
            let triples: Vec<&[PTerm; 3]> = items.iter().filter_map(|i| match i { Item::T(t) => Some(t), Item::P(..) => None }).collect();
            if !triples.is_empty() && triples.len() == items.len() && cx.st.has_graphs() {
                let pending: Vec<&Expr> = filters.iter().filter(|f| {
                    let mut m = vec![false; nv];
                    expr_mentions(f, &mut m);
                    !m[v]
                }).collect();
                // With a LIMIT the pattern is asked for some rows first, and for more as long as those do not give
                // enough: a row can be in no named graph, or in several.
                let mut ask = need;
                loop {
                    let mut left = pending.clone();
                    let rows = bgp(cx, items, input.clone(), Active::Any, &mut left, ask)?;
                    let got_all = ask.is_none_or(|n| rows.len() < n);
                    let later: Vec<&Expr> = filters.iter().filter(|f| {
                        let mut m = vec![false; nv];
                        expr_mentions(f, &mut m);
                        m[v]
                    }).chain(left.iter().copied()).collect();
                    let mut out = Rows::new(nv);
                    for (i, r) in rows.iter().enumerate() {
                        if i & 0xfff == 0 && (check_now() || holding(out.len(), nv)) {
                            return Ok(Rows::new(nv));
                        }
                        let Ok(Some(s)) = want(cx.st, &triples[0][0], 0, r) else { continue };
                        for gid in cx.st.graphs_of_subject(s) {
                            if !cx.named_set.contains(&gid) || !triples.iter().all(|t| in_graphs(cx, t, r, &[gid])) {
                                continue;
                            }
                            let cell = Val::T(GRAPH as u8, gid);
                            if r[v] == Val::None {
                                let mut row = r.to_vec();
                                row[v] = cell;
                                out.push(&row);
                            } else if cx.same(r[v], cell) {
                                out.push(r);
                            }
                        }
                    }
                    if !later.is_empty() {
                        out.retain(|r| {
                            // inside GRAPH ?g an EXISTS looks into the graph of the row
                            if let Val::T(_, gid) = cx.norm_graph(r[v]) {
                                cx.active.set(Active::Graph(gid));
                            }
                            later.iter().all(|f| expr::truth(cx, f, r))
                        });
                    }
                    if got_all || need.is_none_or(|n| out.len() >= n) || check_now() {
                        return Ok(out);
                    }
                    ask = ask.map(|n| n.saturating_mul(8));
                }
            }
        }
    }
    // any other pattern: graph by graph, for the rows whose variable is free or names that graph
    let mut out = Rows::new(nv);
    for &gid in &cx.named {
        let cell = Val::T(GRAPH as u8, gid);
        let mut part = Rows::new(nv);
        for r in input.iter() {
            if r[v] == Val::None {
                let mut row = r.to_vec();
                row[v] = cell;
                part.push(&row);
            } else if cx.same(r[v], cell) {
                part.push(r);
            }
        }
        if part.is_empty() {
            continue;
        }
        if need.is_some_and(|n| out.len() >= n) {
            break;
        }
        out.extend(&apply(cx, inner, part, Active::Graph(gid), force, need.map(|n| n - out.len()))?);
        if check_now() || holding(out.len(), nv) {
            return Ok(Rows::new(nv));
        }
    }
    Ok(out)
}

impl Cx<'_> {
    /// A cell as a graph: its ID in the graph role.
    fn norm_graph(&self, v: Val) -> Val {
        match self.role_id(v, GRAPH) {
            Some(id) => Val::T(GRAPH as u8, id),
            None => Val::None,
        }
    }
}

// ---------------------------------------------------------------- a query: pattern, then what follows it

/// The aggregates written in an expression.
fn aggregates<'q>(e: &'q Expr, out: &mut Vec<&'q Agg>) {
    match e {
        Expr::Agg(a) => out.push(a),
        Expr::Var(_) | Expr::Term(_) | Expr::Exists(..) => {}
        Expr::Cmp(a, _, b) | Expr::And(a, b) | Expr::Or(a, b) | Expr::Arith(_, a, b) => {
            aggregates(a, out);
            aggregates(b, out);
        }
        Expr::Not(a) | Expr::Neg(a) | Expr::Plus(a) => aggregates(a, out),
        Expr::In(a, list, _) => {
            aggregates(a, out);
            list.iter().for_each(|x| aggregates(x, out));
        }
        Expr::Call(_, args) | Expr::Func(_, args) => args.iter().for_each(|a| aggregates(a, out)),
    }
}

/// One aggregate over the rows of one group (18.5.1), as a cell; nothing for an error.
fn aggregate(cx: &Cx, a: &Agg, rows: &Rows, members: &[usize]) -> Val {
    let Some(arg) = &a.arg else {
        // COUNT(*): the rows, or with DISTINCT the different rows
        if !a.distinct {
            return cx.cell(&expr::integer(members.len() as i128));
        }
        let seen: HashSet<Vec<Val>> = members.iter().map(|i| rows.row(*i).iter().map(|v| cx.norm(*v)).collect()).collect();
        return cx.cell(&expr::integer(seen.len() as i128));
    };
    let mut seen: HashSet<Val> = HashSet::new();
    let (mut count, mut error) = (0i128, false);
    let mut total: Ev = expr::integer(0);
    let mut best: Option<(Ev, Val)> = None;
    let mut parts: Vec<String> = Vec::new();
    // A variable as the argument: the row holds its term as a cell already. COUNT, SAMPLE and GROUP_CONCAT need no
    // more than that cell, so the term's text is not read for them.
    let var = match arg {
        Expr::Var(x) => Some(*x),
        _ => None,
    };
    let by_cell = var.filter(|_| !matches!(a.name.as_str(), "SUM" | "AVG" | "MIN" | "MAX"));
    for i in members {
        if halted() {
            return Val::None; // the query is stopped; no answer is given
        }
        let r = rows.row(*i);
        let v = match by_cell {
            Some(x) if r[x] == Val::None => continue,
            Some(_) => Ev::Err, // (not read below)
            None => {
                let v = expr::eval(cx, arg, r);
                if matches!(v, Ev::Err) {
                    error |= matches!(a.name.as_str(), "SUM" | "AVG");
                    continue;
                }
                v
            }
        };
        // the cell of the value, made only where it is asked for
        let cell_of = |v: &Ev| match var {
            Some(x) => cx.norm(r[x]),
            None => cx.cell(v),
        };
        if a.distinct && !seen.insert(cx.norm(cell_of(&v))) {
            continue;
        }
        count += 1;
        match a.name.as_str() {
            "SUM" | "AVG" => {
                total = expr::arith('+', &total, &v);
                error |= matches!(total, Ev::Err);
                if error {
                    total = expr::integer(0);
                }
            }
            "MIN" | "MAX" => {
                let better = match &best {
                    None => true,
                    Some((b, _)) => {
                        let o = expr::order(&v, b);
                        if a.name == "MIN" { o == std::cmp::Ordering::Less } else { o == std::cmp::Ordering::Greater }
                    }
                };
                if better {
                    let cell = cell_of(&v);
                    best = Some((v, cell));
                }
            }
            "SAMPLE" => {
                if best.is_none() {
                    let cell = cell_of(&v);
                    best = Some((v, cell));
                }
            }
            "GROUP_CONCAT" => match cx.term_of(cell_of(&v)) {
                Some(Term::Iri(s)) | Some(Term::Literal { value: s, .. }) => parts.push(s),
                _ => error = true,
            },
            _ => {}
        }
    }
    match a.name.as_str() {
        "COUNT" => cx.cell(&expr::integer(count)),
        "SUM" => if error { Val::None } else { cx.cell(&total) },
        "AVG" => {
            if error {
                Val::None
            } else if count == 0 {
                cx.cell(&expr::integer(0))
            } else {
                cx.cell(&expr::arith('/', &total, &expr::integer(count)))
            }
        }
        "MIN" | "MAX" | "SAMPLE" => best.map(|(_, cell)| cell).unwrap_or(Val::None),
        _ => if error { Val::None } else { cx.cell(&expr::text(parts.join(&a.sep))) },
    }
}

/// Two questions about graphs that the graph table answers without going through the triples, each the same as
/// the general way would give. Returns the rows and whether they are grouped and counted already.
///  - Which graphs hold a match of a pattern (SELECT DISTINCT ?g { GRAPH ?g { ... } }): one match in a graph is enough.
///  - How many triples a graph holds (COUNT over GRAPH ... { ?s ?p ?o }, for one graph, for each, or for all).
fn shortcut(cx: &Cx, q: &Ast, aggs: &[&Agg], active: Active) -> R<Option<(Rows, bool)>> {
    let nv = cx.nv;
    if active != Active::Default || q.values.is_some() || !cx.st.has_graphs() {
        return Ok(None);
    }
    let Node::Group(els, filters) = &q.pattern else { return Ok(None) };
    let ([Node::Graph(g, inner)], true) = (els.as_slice(), filters.is_empty()) else { return Ok(None) };
    let grouped = !q.group.is_empty() || !q.having.is_empty() || !aggs.is_empty();
    let cell = |gid: u64| Val::T(GRAPH as u8, gid);
    if let (PTerm::Var(v), false, true, Some([(only, None)])) = (g, grouped, q.distinct, q.items.as_deref()) {
        let mut m = vec![false; nv];
        crate::syntax::mentions(inner, &mut m);
        // (asked graph by graph; a pattern with fixed terms is found faster in all graphs at once, the general way)
        let free = matches!(&**inner, Node::Group(e, f) if f.is_empty() && matches!(e.as_slice(),
            [Node::Bgp(items)] if matches!(items.as_slice(), [Item::T([PTerm::Var(a), PTerm::Var(b), PTerm::Var(c)])] if a != b && a != c && b != c)));
        if only == v && !m[*v] && free {
            let mut rows = Rows::new(nv);
            for &gid in &cx.named {
                if check_now() {
                    break;
                }
                if !eval_node(cx, inner, Rows::unit(nv), Active::Graph(gid), false, Some(1))?.is_empty() {
                    let mut row = vec![Val::None; nv];
                    row[*v] = cell(gid);
                    rows.push(&row);
                }
            }
            return Ok(Some((rows, false)));
        }
    }
    // GRAPH ... { ?s ?p ?o } with three different variables, and nothing but counting
    let Node::Group(inner_els, inner_filters) = &**inner else { return Ok(None) };
    let ([Node::Bgp(items)], true) = (inner_els.as_slice(), inner_filters.is_empty()) else { return Ok(None) };
    let [Item::T([PTerm::Var(a), PTerm::Var(b), PTerm::Var(c)])] = items.as_slice() else { return Ok(None) };
    let own = [*a, *b, *c];
    if a == b || a == c || b == c || matches!(g, PTerm::Var(v) if own.contains(v)) || aggs.is_empty() {
        return Ok(None);
    }
    let plain_count = |x: &&Agg| x.name == "COUNT" && !x.distinct && match &x.arg {
        None => true,
        Some(Expr::Var(v)) => own.contains(v),
        Some(_) => false,
    };
    if !aggs.iter().all(plain_count) {
        return Ok(None);
    }
    let graphs: Vec<u64> = match g {
        PTerm::Var(_) => cx.named.clone(),
        PTerm::Term(t) => cx.st.lookup(GRAPH, t).filter(|id| cx.named_set.contains(id)).into_iter().collect(),
    };
    let mut rows = Rows::new(nv);
    let mut put = |key: Option<(usize, u64)>, n: u64| {
        let mut row = vec![Val::None; nv];
        if let Some((v, gid)) = key {
            row[v] = cell(gid);
        }
        for x in aggs {
            row[x.slot] = cx.cell(&expr::integer(n as i128));
        }
        rows.push(&row);
    };
    match (q.group.as_slice(), g) {
        ([], _) => put(None, graphs.iter().map(|gid| cx.st.graph_size(*gid)).sum()),
        ([(Expr::Var(k), None)], PTerm::Var(v)) if k == v => {
            for gid in graphs {
                let n = cx.st.graph_size(gid);
                if n > 0 {
                    put(Some((*v, gid)), n);
                }
            }
        }
        _ => return Ok(None),
    }
    Ok(Some((rows, true)))
}

/// The rows a SELECT query (or subquery) gives and the variables they are for. Only those variables are set in a row.
fn solve(cx: &Cx, q: &Ast, active: Active) -> R<(Vec<usize>, Rows)> {
    let nv = cx.nv;
    let mut aggs: Vec<&Agg> = Vec::new();
    for (_, e) in q.items.iter().flatten() {
        if let Some(e) = e {
            aggregates(e, &mut aggs);
        }
    }
    q.having.iter().for_each(|h| aggregates(h, &mut aggs));
    q.order.iter().for_each(|(e, _)| aggregates(e, &mut aggs));
    let grouped = !q.group.is_empty() || !q.having.is_empty() || !aggs.is_empty();
    // a LIMIT can stop the pattern early when nothing after it reorders, merges or drops rows
    let need = if grouped || q.distinct || !q.order.is_empty() || q.values.is_some() { None } else { q.limit.map(|l| l.saturating_add(q.offset)) };
    let need = if q.form == Form::Ask { Some(1) } else { need };
    let short = shortcut(cx, q, &aggs, active)?;
    let counted = short.as_ref().is_some_and(|s| s.1);
    let mut rows = match short {
        Some((rows, _)) => rows,
        None => eval_node(cx, &q.pattern, Rows::unit(nv), active, false, need)?,
    };
    if let Some(Node::Values(vs, data)) = &q.values {
        rows = join(cx, &rows, &values(cx, vs, data));
    }
    cx.active.set(active);
    let mut key_vars = vec![false; nv];
    if counted {
        // the groups came counted from the graph table
        for (e, _) in &q.group {
            if let Expr::Var(v) = e {
                key_vars[*v] = true;
            }
        }
        rows.retain(|r| q.having.iter().all(|h| expr::truth(cx, h, r)));
    } else if grouped {
        if q.items.is_none() && q.form == Form::Select {
            return Err("SELECT * is not allowed with GROUP BY or aggregates".into());
        }
        // the groups, in the order their first row came
        let mut index: HashMap<Vec<Val>, usize> = HashMap::new();
        let mut groups: Vec<(Vec<Val>, Vec<usize>)> = Vec::new();
        // what the rows cost while the groups are made: the rows themselves, 8 bytes for each row's number in
        // its group, and for each group its key twice with the two lists' own parts
        let held = rows.len() as u64 * (nv as u64 * 16 + 24);
        let a_group = q.group.len() as u64 * 32 + 96;
        for (i, r) in rows.iter().enumerate() {
            if halted() || (i & 0xfff == 0xfff && holding_bytes(held + i as u64 * 8 + groups.len() as u64 * a_group)) {
                return Ok((Vec::new(), Rows::new(nv)));
            }
            // a key that is a variable: the row's cell is the term, as it is (Cx::cell would read the term's text
            // and look it up in the store again, for every row)
            let key: Vec<Val> = q.group.iter().map(|(e, _)| match e {
                Expr::Var(v) => cx.norm(r[*v]),
                e => cx.cell(&expr::eval(cx, e, r)),
            }).collect();
            let k = *index.entry(key.iter().map(|v| cx.norm(*v)).collect()).or_insert_with(|| {
                groups.push((key, Vec::new()));
                groups.len() - 1
            });
            groups[k].1.push(i);
        }
        if groups.is_empty() && q.group.is_empty() {
            groups.push((Vec::new(), Vec::new())); // no rows and no GROUP BY: one group with nothing in it
        }
        for (e, alias) in &q.group {
            match (e, alias) {
                (_, Some(a)) => key_vars[*a] = true,
                (Expr::Var(v), None) => key_vars[*v] = true,
                _ => {}
            }
        }
        let mut out = Rows::new(nv);
        for (key, members) in &groups {
            let mut row = vec![Val::None; nv];
            for ((e, alias), k) in q.group.iter().zip(key) {
                match (e, alias) {
                    (_, Some(a)) => row[*a] = *k,
                    (Expr::Var(v), None) => row[*v] = *k,
                    _ => {}
                }
            }
            for a in &aggs {
                row[a.slot] = aggregate(cx, a, &rows, members);
            }
            if check_now() {
                return Ok((Vec::new(), Rows::new(nv)));
            }
            out.push(&row);
        }
        rows = out;
        rows.retain(|r| q.having.iter().all(|h| expr::truth(cx, h, r)));
        // in SELECT only the group's own variables can be read outside an aggregate
        let mut known = key_vars.clone();
        for (v, e) in q.items.iter().flatten() {
            let mut read = vec![false; nv];
            match e {
                None => read[*v] = true,
                Some(e) => outside_aggregates(e, &mut read),
            }
            if let Some(bad) = (0..nv).find(|x| read[*x] && !known[*x]) {
                return Err(format!("?{} must be a GROUP BY variable or used inside an aggregate", cx.vars[bad]));
            }
            known[*v] = true;
        }
    }
    // (expression AS ?v) in SELECT
    let mut cols: Vec<usize> = match &q.items {
        None => projected(q).into_iter().filter(|v| !cx.hidden(*v)).collect(),
        Some(items) => {
            let mut in_scope = vec![false; nv];
            if grouped {
                in_scope = key_vars.clone();
            } else {
                mentions_scope(q, &mut in_scope);
            }
            let mut seen: Vec<usize> = Vec::new();
            let first_row = cx.row.get() + 1;
            for (v, e) in items {
                if seen.contains(v) || (e.is_some() && in_scope[*v]) {
                    return Err(format!("?{} in SELECT is already in use", cx.vars[*v]));
                }
                seen.push(*v);
                if let Some(e) = e {
                    for r in rows.rows_mut() {
                        r[*v] = Val::None;
                    }
                    // the same row number for every expression of a row: BNODE("x") is one node in a row
                    let made: Vec<Val> = rows.iter().enumerate().map(|(i, r)| {
                        if halted() {
                            return Val::None; // the query is stopped; no answer is given
                        }
                        cx.row.set(first_row + i as u64);
                        cx.cell(&expr::eval(cx, e, r))
                    }).collect();
                    for (r, value) in rows.rows_mut().zip(made) {
                        r[*v] = value;
                    }
                }
            }
            cx.row.set(first_row + rows.len() as u64);
            seen
        }
    };
    if q.form != Form::Select {
        cols = (0..nv).collect();
    }
    if !q.order.is_empty() {
        let keys: Vec<Vec<Ev>> = rows.iter().map(|r| {
            if halted() {
                return Vec::new(); // the query is stopped; nothing is sorted (see below)
            }
            q.order.iter().map(|(e, _)| expr::eval(cx, e, r)).collect()
        }).collect();
        if check_now() {
            return Ok((Vec::new(), Rows::new(nv)));
        }
        let mut take: Vec<usize> = (0..rows.len()).collect();
        take.sort_by(|a, b| {
            for (k, (_, desc)) in q.order.iter().enumerate() {
                let o = expr::order(&keys[*a][k], &keys[*b][k]);
                let o = if *desc { o.reverse() } else { o };
                if o != std::cmp::Ordering::Equal {
                    return o;
                }
            }
            a.cmp(b)
        });
        let mut sorted = Rows::new(nv);
        for i in take {
            sorted.push(rows.row(i));
        }
        rows = sorted;
    }
    // only the asked variables stay; DISTINCT; OFFSET and LIMIT
    let mut out = Rows::new(nv);
    let mut seen: HashSet<Vec<Val>> = HashSet::new();
    let (mut skipped, limit) = (0usize, q.limit.unwrap_or(usize::MAX));
    for r in rows.iter() {
        if out.len() >= limit || halted() {
            break;
        }
        let mut row = vec![Val::None; nv];
        for c in &cols {
            row[*c] = r[*c];
        }
        if q.distinct && !seen.insert(cols.iter().map(|c| cx.norm(row[*c])).collect()) {
            continue;
        }
        if skipped < q.offset {
            skipped += 1;
            continue;
        }
        out.push(&row);
    }
    Ok((cols, out))
}

/// The variables in scope at the end of a query's pattern (those an expression in SELECT may not be named after).
fn mentions_scope(q: &Ast, out: &mut [bool]) {
    let mut vs = Vec::new();
    node_vars(&q.pattern, &mut vs);
    if let Some(v) = &q.values {
        node_vars(v, &mut vs);
    }
    for v in vs {
        out[v] = true;
    }
}

/// CONSTRUCT (16.2): the template filled in from each row. A triple with an unbound variable, a literal as
/// subject or anything but an IRI as predicate is left out; a blank node of the template is a new one in each row.
fn construct(cx: &Cx, template: &[[PTerm; 3]], rows: &Rows) -> Vec<[Term; 3]> {
    let mut seen: HashSet<[Term; 3]> = HashSet::new();
    let mut out = Vec::new();
    for r in rows.iter() {
        if halted() {
            break;
        }
        let mut blanks: HashMap<usize, String> = HashMap::new();
        for t in template {
            let mut fill = |x: &PTerm| -> Option<Term> {
                match x {
                    PTerm::Term(t) => Some(t.clone()),
                    PTerm::Var(v) if cx.hidden(*v) => Some(Term::Blank(blanks.entry(*v).or_insert_with(|| cx.fresh_label()).clone())),
                    PTerm::Var(v) => cx.term_of(r[*v]),
                }
            };
            let (Some(s), Some(p), Some(o)) = (fill(&t[0]), fill(&t[1]), fill(&t[2])) else { continue };
            if matches!(s, Term::Literal { .. }) || !matches!(p, Term::Iri(_)) {
                continue;
            }
            let triple = [s, p, o];
            if seen.insert(triple.clone()) {
                out.push(triple);
            }
        }
    }
    out
}

/// DESCRIBE (16.4): every triple that has a described resource as its subject, and the same for the blank nodes
/// those triples lead to.
fn describe(cx: &Cx, q: &Ast, rows: &Rows) -> Vec<[Term; 3]> {
    let mut queue: Vec<Val> = Vec::new();
    let targets: Vec<PTerm> = match &q.describe {
        Some(list) => list.clone(),
        None => projected(q).into_iter().filter(|v| !cx.hidden(*v)).map(PTerm::Var).collect(),
    };
    for t in &targets {
        match t {
            PTerm::Term(term) => queue.push(cx.intern(term.clone())),
            PTerm::Var(v) => queue.extend(rows.iter().map(|r| r[*v]).filter(|x| *x != Val::None).map(|x| cx.norm(x))),
        }
    }
    let mut seen: HashSet<Val> = HashSet::new();
    let mut triples: HashSet<[Term; 3]> = HashSet::new();
    let mut out = Vec::new();
    while let Some(node) = queue.pop() {
        if !seen.insert(node) || halted() {
            continue;
        }
        let Some(subject) = cx.term_of(node) else { continue };
        for (p, _, o) in edges(cx, Some(node), None, None, Active::Default) {
            let (Some(predicate), Some(object)) = (cx.term_of(Val::T(PREDICATE as u8, p)), cx.term_of(o)) else { continue };
            if matches!(object, Term::Blank(_)) {
                queue.push(cx.norm(o));
            }
            let triple = [subject.clone(), predicate, object];
            if triples.insert(triple.clone()) {
                out.push(triple);
            }
        }
    }
    out
}

/// DELETE and INSERT with WHERE (SPARQL 1.1 Update, 3.1.3): the pattern is matched, and each solution is put into
/// the two templates. `gone` gets every statement of the DELETE template that the database has, as its IDs (graph,
/// subject, predicate, object; graph 0: the default graph); `added` gets every statement of the INSERT template
/// (graph None: the default graph). A statement with an unbound variable, or with a term where it cannot stand,
/// is left out. A triple outside GRAPH goes to the graph of WITH, without WITH to the default graph.
///
/// The pattern sees what a query sees: without USING the default graph is every graph together, with WITH it is
/// that one graph, and GRAPH can name every graph; USING and USING NAMED name the dataset as FROM and FROM NAMED do.
/// `mark`: what the labels of new blank nodes begin with.
#[allow(clippy::too_many_arguments)]
pub(super) fn modify(st: &Store, vars: &[String], base: &str, mark: &str, with: Option<&str>, using: &[String], using_named: &[String],
                     pattern: &Node, delete: &[Quads], insert: &[Quads], gone: &mut dyn FnMut([u64; 4]),
                     added: &mut dyn FnMut(Option<&Term>, &Term, &Term, &Term) -> R<()>) -> R<u64> {
    let graph_id = |iri: &String| st.lookup(GRAPH, &Term::Iri(iri.clone()));
    let dataset = !using.is_empty() || !using_named.is_empty();
    let named: Vec<u64> = if dataset { using_named.iter().filter_map(graph_id).collect() } else { st.graph_ids() };
    let from: Option<Vec<u64>> = if dataset {
        Some(using.iter().filter_map(graph_id).collect())
    } else {
        with.map(|g| graph_id(&g.to_string()).into_iter().collect())
    };
    let cx = Cx {
        st, nv: vars.len(), vars, from, named_set: named.iter().copied().collect(), named,
        extra: RefCell::new((Vec::new(), HashMap::new())), active: Cell::new(Active::Default), fresh: Cell::new(0),
        row: Cell::new(0), labels: RefCell::new(HashMap::new()), base, mark,
    };
    let rows = eval_node(&cx, pattern, Rows::unit(cx.nv), Active::Default, false, None)?;
    if halted() {
        return Ok(0);
    }
    // the graph of the triples outside GRAPH
    let with_term = with.map(|g| Term::Iri(g.to_string()));
    let with_id = match &with_term {
        Some(t) => st.lookup(GRAPH, t), // None: the graph is not there, nothing can be deleted from it
        None => Some(0),
    };
    // DELETE: a term the text names is looked up once
    const ROLE_OF: [usize; 3] = [SUBJECT, PREDICATE, OBJECT];
    enum Slot {
        Var(usize),
        Id(u64),
        Absent,
    }
    let slot = |t: &PTerm, role: usize| match t {
        PTerm::Var(v) => Slot::Var(*v),
        PTerm::Term(t) => st.lookup(role, t).map_or(Slot::Absent, Slot::Id),
    };
    let mut del: Vec<[Slot; 4]> = Vec::new();
    for q in delete {
        let g = match &q.graph {
            None => with_id.map_or(Slot::Absent, Slot::Id),
            Some(g) => slot(g, GRAPH),
        };
        for t in &q.triples {
            let g = match &g {
                Slot::Var(v) => Slot::Var(*v),
                Slot::Id(x) => Slot::Id(*x),
                Slot::Absent => Slot::Absent,
            };
            del.push([g, slot(&t[0], SUBJECT), slot(&t[1], PREDICATE), slot(&t[2], OBJECT)]);
        }
    }
    del.retain(|d| !d.iter().any(|x| matches!(x, Slot::Absent)));
    let mut deleted = 0u64;
    if !del.is_empty() {
        for r in rows.iter() {
            if halted() {
                return Ok(0);
            }
            'next: for d in &del {
                let mut q = [0u64; 4];
                for (i, x) in d.iter().enumerate() {
                    let role = if i == 0 { GRAPH } else { ROLE_OF[i - 1] };
                    q[i] = match x {
                        Slot::Id(id) => *id,
                        Slot::Var(v) => match cx.role_id(cx.norm(r[*v]), role) {
                            Some(id) => id,
                            None => continue 'next, // unbound, or a term the database has not in this place
                        },
                        Slot::Absent => continue 'next,
                    };
                }
                if st.has_statement(q[0], q[1], q[2], q[3]) {
                    deleted += 1;
                    gone(q);
                }
            }
        }
    }
    // INSERT
    for r in rows.iter() {
        if insert.is_empty() || halted() {
            break;
        }
        let mut blanks: HashMap<usize, String> = HashMap::new();
        let mut fill = |x: &PTerm| -> Option<Term> {
            match x {
                PTerm::Term(t) => Some(t.clone()),
                PTerm::Var(v) if cx.hidden(*v) => Some(Term::Blank(blanks.entry(*v).or_insert_with(|| cx.fresh_label()).clone())),
                PTerm::Var(v) => cx.term_of(r[*v]),
            }
        };
        for q in insert {
            let graph = match &q.graph {
                None => with_term.clone(),
                Some(g) => match fill(g) {
                    Some(t @ Term::Iri(_)) => Some(t),
                    _ => continue, // unbound, or not an IRI: nothing of this part
                },
            };
            for t in &q.triples {
                let (Some(s), Some(p), Some(o)) = (fill(&t[0]), fill(&t[1]), fill(&t[2])) else { continue };
                if matches!(s, Term::Literal { .. }) || !matches!(p, Term::Iri(_)) {
                    continue;
                }
                added(graph.as_ref(), &s, &p, &o)?;
            }
        }
    }
    Ok(deleted)
}

pub(super) fn run(st: &Store, a: &Ast) -> R<Answer> {
    let graph_id = |iri: &String| st.lookup(GRAPH, &Term::Iri(iri.clone()));
    let dataset = !a.from.is_empty() || !a.from_named.is_empty();
    let named: Vec<u64> = if dataset { a.from_named.iter().filter_map(graph_id).collect() } else { st.graph_ids() };
    let cx = Cx {
        st,
        nv: a.vars.len(),
        vars: &a.vars,
        from: dataset.then(|| a.from.iter().filter_map(graph_id).collect()),
        named_set: named.iter().copied().collect(),
        named,
        extra: RefCell::new((Vec::new(), HashMap::new())),
        active: Cell::new(Active::Default),
        fresh: Cell::new(0),
        row: Cell::new(0),
        labels: RefCell::new(HashMap::new()),
        base: &a.base,
        mark: "",
    };
    let (cols, rows) = solve(&cx, a, Active::Default)?;
    match a.form {
        Form::Ask => return Ok(Answer::Ask(!rows.is_empty())),
        Form::Construct => return Ok(Answer::Graph(construct(&cx, &a.template, &rows))),
        Form::Describe => return Ok(Answer::Graph(describe(&cx, a, &rows))),
        Form::Select => {}
    }
    let width = cols.len();
    let mut values = Vec::with_capacity(rows.len() * width);
    for r in rows.iter() {
        values.extend(cols.iter().map(|c| r[*c]));
    }
    let extra = cx.extra.borrow().0.clone();
    Ok(Answer::Full { vars: cols.iter().map(|c| a.vars[*c].clone()).collect(), width, rows: rows.len(), values, extra })
}

