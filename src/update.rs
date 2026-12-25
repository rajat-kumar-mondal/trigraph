// Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later
//! SPARQL 1.1 Update on a database folder.
//!
//! A database is a set of sorted files, so a statement is not put into it or taken out of it in place. Each
//! operation of a request is worked out against the database as it is (which statements go, which come), and the
//! database is then written once more with that change: by merging where that can be done, else by a build
//! (builder::change_into). The operations of a request are done in their order, each seeing what the ones before
//! it did; the new database takes the place of the old one when the last is done, so a request that fails at any
//! point changes nothing.
//!
//! What a pattern sees is what a query sees: without USING the default graph of WHERE is every graph together.
//! What a template writes is what its text says: a triple outside GRAPH goes to (or is taken from) the graph of
//! WITH, and without WITH the default graph itself, never a named one.

use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;

use crate::builder::{self, Format, Source};
use crate::eval::{self, Limits};
use crate::registry::{GRAPH, OBJECT, PREDICATE, SUBJECT};
use crate::sparql::PTerm;
use crate::store::Store;
use crate::syntax::{self, Change, Operation, Target};
use crate::term::Term;

pub struct Options {
    /// The limits of each WHERE, as for a query.
    pub limits: Limits,
    /// The memory a change may use for sorting.
    pub sort_mb: usize,
    /// May LOAD read a file of this machine (file: IRIs)? Not for requests that come over HTTP.
    pub files: bool,
    /// The dataset the SPARQL Protocol names beside the request (using-graph-uri, using-named-graph-uri).
    pub using: Vec<String>,
    pub using_named: Vec<String>,
}

/// What one operation did.
pub struct Done {
    pub operation: &'static str,
    pub removed: u64,
    pub added: u64,
    /// the statements of the database after it
    pub statements: u64,
    pub seconds: f64,
    /// how the database was written again: "merge", "rebuild", or "none" when the operation changed nothing
    pub method: &'static str,
}

/// What an operation needs done to the database.
#[derive(Default)]
struct Plan {
    added: Vec<Source>,
    gone: Vec<Term>,
    gone_default: bool,
    statements: Vec<[u64; 4]>,
    /// statements that go, as far as known before the change is made
    removed: u64,
}

impl Plan {
    fn nothing(&self) -> bool {
        self.added.is_empty() && self.gone.is_empty() && !self.gone_default && self.statements.is_empty()
    }
}

/// A file of statements that an operation adds: N-Quads, the blank node labels as the database has them.
struct Lines {
    path: PathBuf,
    out: BufWriter<File>,
    line: String,
    n: u64,
}

impl Lines {
    fn new(path: PathBuf) -> Result<Lines, String> {
        let out = BufWriter::with_capacity(1 << 20, File::create(&path).map_err(|e| format!("{}: {e}", path.display()))?);
        Ok(Lines { path, out, line: String::new(), n: 0 })
    }

    fn end(&mut self, graph: Option<&str>) -> Result<(), String> {
        if let Some(g) = graph {
            self.line.push(' ');
            self.line.push_str(g);
        }
        self.line.push_str(" .\n");
        self.n += 1;
        let r = self.out.write_all(self.line.as_bytes()).map_err(|e| e.to_string());
        self.line.clear();
        r
    }

    fn terms(&mut self, graph: Option<&Term>, s: &Term, p: &Term, o: &Term) -> Result<(), String> {
        s.write(&mut self.line);
        self.line.push(' ');
        p.write(&mut self.line);
        self.line.push(' ');
        o.write(&mut self.line);
        if let Some(g) = graph {
            self.line.push(' ');
            g.write(&mut self.line);
        }
        self.end(None)
    }

    /// The file as a source of the change; None when nothing was written.
    fn source(mut self) -> Result<Option<Source>, String> {
        self.out.flush().map_err(|e| e.to_string())?;
        if self.n == 0 {
            let _ = fs::remove_file(&self.path);
            return Ok(None);
        }
        Ok(Some(Source { as_is: true, ..Source::file(self.path, Format::Lines) }))
    }
}

/// What the labels of the blank nodes an operation makes begin with: a file mark that no label of the database
/// has (see builder::file_mark), so a new node is never one that is there.
fn mark_of(st: &Store) -> String {
    format!("f{}.", st.highest_file_mark().max(1) + 1)
}

fn graph_id(st: &Store, t: &Target) -> Option<u64> {
    match t {
        Target::Default => Some(0),
        Target::Graph(g) => st.lookup(GRAPH, &Term::Iri(g.clone())),
        _ => None,
    }
}

/// Every statement of one graph: f(subject, predicate, object).
fn each_of_graph(st: &Store, g: u64, f: &mut dyn FnMut(u64, u64, u64) -> Result<(), String>) -> Result<(), String> {
    if !st.has_graphs() {
        return if g == 0 { st.each_quad(&mut |_, s, p, o| f(s, p, o)) } else { Ok(()) };
    }
    let (lo, hi) = st.graph_keys(g);
    for k in lo..hi {
        let (s, p) = st.graph_key(k);
        let (a, b) = st.graph_values(k);
        for j in a..b {
            f(s, p, st.graph_value(j))?;
        }
    }
    Ok(())
}

fn graph_size(st: &Store, g: u64) -> u64 {
    if st.has_graphs() { st.graph_size(g) } else if g == 0 { st.quads } else { 0 }
}

/// The path a file: IRI names.
fn file_path(iri: &str) -> Option<PathBuf> {
    let rest = iri.strip_prefix("file://")?;
    let rest = rest.strip_prefix("localhost").unwrap_or(rest);
    if !rest.starts_with('/') {
        return None;
    }
    let rest = rest.split(['#', '?']).next().unwrap_or(rest);
    let bytes = rest.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 2 < bytes.len() && rest.is_char_boundary(i + 1) && rest.is_char_boundary(i + 3) {
            if let Ok(b) = u8::from_str_radix(&rest[i + 1..i + 3], 16) {
                out.push(b);
                i += 3;
                continue;
            }
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8(out).ok().map(PathBuf::from)
}

/// How a file is written, by the ending of its name (a .gz after it is passed over).
fn format_by_name(path: &Path) -> Option<Format> {
    let name = path.file_name()?.to_string_lossy().to_ascii_lowercase();
    let name = name.strip_suffix(".gz").unwrap_or(&name);
    Some(match name.rsplit_once('.')?.1 {
        "nt" | "nq" => Format::Lines,
        "ttl" | "n3" | "turtle" => Format::Turtle,
        "trig" => Format::Trig,
        "rdf" | "owl" | "xml" => Format::RdfXml,
        _ => return None,
    })
}

/// Works out what one operation does to the database `st`. `tmp`: a file name free for the statements it adds.
fn plan(st: &Store, op: &Operation, opt: &Options, tmp: &Path) -> Result<(&'static str, Plan), String> {
    let mut plan = Plan::default();
    let iri = |g: &String| Term::Iri(g.clone());
    let name = match &op.change {
        Change::InsertData(quads) => {
            let mark = mark_of(st);
            let mut lines = Lines::new(tmp.to_path_buf())?;
            let term = |t: &PTerm| match t {
                PTerm::Term(t) => t.clone(),
                PTerm::Var(v) => Term::Blank(format!("{mark}b{v}")), // a blank node of the text: one new node in the request
            };
            for q in quads {
                let graph = q.graph.as_ref().map(term);
                if graph.as_ref().is_some_and(|g| !matches!(g, Term::Iri(_))) {
                    return Err("a graph is named by an IRI".to_string());
                }
                for t in &q.triples {
                    let (s, p, o) = (term(&t[0]), term(&t[1]), term(&t[2]));
                    if matches!(s, Term::Literal { .. }) || !matches!(p, Term::Iri(_)) {
                        return Err("INSERT DATA: a subject is an IRI or a blank node, a predicate an IRI".to_string());
                    }
                    lines.terms(graph.as_ref(), &s, &p, &o)?;
                }
            }
            plan.added.extend(lines.source()?);
            "INSERT DATA"
        }
        Change::DeleteData(quads) => {
            for q in quads {
                let g = match &q.graph {
                    None => Some(0),
                    Some(PTerm::Term(t)) => st.lookup(GRAPH, t),
                    Some(PTerm::Var(_)) => None,
                };
                let Some(g) = g else { continue };
                for t in &q.triples {
                    let id = |x: &PTerm, role: usize| match x {
                        PTerm::Term(t) => st.lookup(role, t),
                        PTerm::Var(_) => None,
                    };
                    if let (Some(s), Some(p), Some(o)) = (id(&t[0], SUBJECT), id(&t[1], PREDICATE), id(&t[2], OBJECT)) {
                        if st.has_statement(g, s, p, o) {
                            plan.statements.push([g, s, p, o]);
                        }
                    }
                }
            }
            "DELETE DATA"
        }
        Change::Modify { with, delete, insert, using, using_named, pattern } => {
            let dataset_in_text = with.is_some() || !using.is_empty() || !using_named.is_empty();
            let dataset_beside = !opt.using.is_empty() || !opt.using_named.is_empty();
            if dataset_in_text && dataset_beside {
                return Err("the request names a dataset beside the update (using-graph-uri) and the update names one itself (USING or WITH): only one of the two can be".to_string());
            }
            let (using, using_named) = if dataset_beside { (&opt.using, &opt.using_named) } else { (using, using_named) };
            let mark = mark_of(st);
            let mut lines = Lines::new(tmp.to_path_buf())?;
            let statements = &mut plan.statements;
            eval::modify_limited(st, &opt.limits, &op.vars, &op.base, &mark, with.as_deref(), using, using_named, pattern, delete, insert,
                                 &mut |q| statements.push(q), &mut |g, s, p, o| lines.terms(g, s, p, o))
                .inspect_err(|_| {
                    let _ = fs::remove_file(tmp);
                })?;
            plan.added.extend(lines.source()?);
            match (delete.is_empty(), insert.is_empty()) {
                (false, true) => "DELETE",
                (true, _) => "INSERT",
                _ => "DELETE and INSERT",
            }
        }
        Change::Load { from, into, .. } => {
            if !from.starts_with("file:") {
                return Err(format!("LOAD <{from}>: this engine fetches nothing from the network. Get the file and send it to /data (PUT or POST), or add it with update"));
            }
            if !opt.files {
                return Err(format!("LOAD <{from}>: a request over HTTP cannot name a file of the server. Send the file to /data (PUT or POST)"));
            }
            let path = file_path(from).ok_or_else(|| format!("LOAD <{from}>: a file is named as file:///folder/name"))?;
            if !path.is_file() {
                return Err(format!("LOAD <{from}>: there is no such file"));
            }
            let format = format_by_name(&path)
                .ok_or_else(|| format!("LOAD <{from}>: the name does not say how the file is written (.nt, .nq, .ttl, .trig, .rdf, .owl, each also with .gz)"))?;
            plan.added.push(Source { base: Some(from.clone()), graph: into.as_ref().map(iri), ..Source::file(path, format) });
            "LOAD"
        }
        Change::Clear { target, .. } => {
            match target {
                Target::Graph(g) => {
                    if let Some(id) = st.lookup(GRAPH, &iri(g)) {
                        plan.removed = graph_size(st, id);
                        plan.gone.push(iri(g));
                    }
                }
                Target::Default | Target::All | Target::Named => {
                    if *target != Target::Named && graph_size(st, 0) > 0 {
                        plan.removed = graph_size(st, 0);
                        plan.gone_default = true;
                    }
                    if *target != Target::Default {
                        for id in st.graph_ids() {
                            plan.removed += graph_size(st, id);
                            plan.gone.push(st.term(GRAPH, id));
                        }
                    }
                }
            }
            "CLEAR"
        }
        Change::Create { silent, graph } => {
            if !*silent && st.lookup(GRAPH, &iri(graph)).is_some() {
                return Err(format!("CREATE GRAPH <{graph}>: the graph is there already"));
            }
            "CREATE"
        }
        Change::Transfer { kind, from, to, .. } => {
            let name = match kind {
                'A' => "ADD",
                'M' => "MOVE",
                _ => "COPY",
            };
            let Some(from_id) = graph_id(st, from) else {
                let Target::Graph(g) = from else { unreachable!() };
                return Err(format!("{name}: there is no graph <{g}>"));
            };
            if from == to {
                return Ok((name, plan)); // a graph onto itself: nothing changes
            }
            let to_text = match to {
                Target::Graph(g) => {
                    let mut text = String::new();
                    iri(g).write(&mut text);
                    Some(text)
                }
                _ => None,
            };
            // the statements of the one graph, written with the other graph's name
            let mut lines = Lines::new(tmp.to_path_buf())?;
            let (mut last_s, mut last_p) = (u64::MAX, u64::MAX);
            let (mut s_text, mut p_text) = (String::new(), String::new());
            each_of_graph(st, from_id, &mut |s, p, o| {
                if s != last_s {
                    s_text = st.text(SUBJECT, s);
                    last_s = s;
                }
                if p != last_p {
                    p_text = st.text(PREDICATE, p);
                    last_p = p;
                }
                lines.line.push_str(&s_text);
                lines.line.push(' ');
                lines.line.push_str(&p_text);
                lines.line.push(' ');
                lines.line.push_str(&st.text(OBJECT, o));
                lines.end(to_text.as_deref())
            })?;
            plan.added.extend(lines.source()?);
            if *kind != 'A' {
                // COPY and MOVE: what the graph written to had goes first
                match (to, graph_id(st, to)) {
                    (Target::Default, _) if graph_size(st, 0) > 0 => {
                        plan.removed += graph_size(st, 0);
                        plan.gone_default = true;
                    }
                    (Target::Graph(g), Some(id)) => {
                        plan.removed += graph_size(st, id);
                        plan.gone.push(iri(g));
                    }
                    _ => {}
                }
            }
            if *kind == 'M' {
                plan.removed += graph_size(st, from_id);
                match from {
                    Target::Default => plan.gone_default = graph_size(st, 0) > 0,
                    Target::Graph(g) => plan.gone.push(iri(g)),
                    _ => {}
                }
            }
            name
        }
    };
    plan.statements.sort_unstable();
    plan.statements.dedup();
    plan.removed += plan.statements.len() as u64;
    Ok((name, plan))
}

fn silent(op: &Operation) -> bool {
    match &op.change {
        Change::Load { silent, .. } | Change::Clear { silent, .. } | Change::Create { silent, .. } | Change::Transfer { silent, .. } => *silent,
        _ => false,
    }
}

/// The operations of a request, each WHERE checked as a query's pattern is.
fn parse(text: &str) -> Result<Vec<Operation>, String> {
    let ops = syntax::parse_update(text)?;
    for op in &ops {
        if let Change::Modify { pattern, .. } = &op.change {
            crate::sparql::check_pattern(pattern, &op.vars)?;
        }
    }
    Ok(ops)
}

/// Reads a request without doing it: the number of its operations, or what is wrong in it.
pub fn check(text: &str) -> Result<usize, String> {
    parse(text).map(|ops| ops.len())
}

/// Does a SPARQL 1.1 Update request on the database in `db`. All of it or nothing: when an operation fails, the
/// database stays as it was before the request.
pub fn run(db: &Path, text: &str, opt: &Options) -> Result<Vec<Done>, String> {
    let ops = parse(text)?;
    let mut done: Vec<Done> = Vec::new();
    // the database as it is after the operations so far: `db` itself, or a folder beside it
    let mut current = db.to_path_buf();
    let tmp = builder::beside(db, "insert")?;
    let result = (|| -> Result<(), String> {
        for (k, op) in ops.iter().enumerate() {
            let started = Instant::now();
            let _ = fs::remove_file(&tmp);
            let step = builder::beside(db, &format!("step{k}"))?;
            let worked = (|| -> Result<(&'static str, Option<(builder::Stats, u64, u64)>), String> {
                let st = Store::open(&current)?;
                let before = st.quads;
                let (name, plan) = plan(&st, op, opt, &tmp)?;
                drop(st);
                if plan.nothing() {
                    return Ok((name, None));
                }
                let stats = builder::change_into(&current, &step, &plan.added, &plan.gone, plan.gone_default, &plan.statements, opt.sort_mb)?;
                if !matches!(op.change, Change::Load { .. }) {
                    if let Some((line, why)) = stats.rejected.first() {
                        let _ = fs::remove_dir_all(&step);
                        return Err(format!("a statement the operation adds could not be written (statement {line}: {why})"));
                    }
                }
                Ok((name, Some((stats, before, plan.removed))))
            })();
            let _ = fs::remove_file(&tmp);
            let (name, change) = match worked {
                Ok(x) => x,
                // SILENT: the operation that fails is passed over
                Err(_) if silent(op) => ("", None),
                Err(e) => return Err(if ops.len() > 1 { format!("operation {} of {}: {e}", k + 1, ops.len()) } else { e }),
            };
            let statements = match change {
                Some((stats, before, removed)) => {
                    if current != db {
                        let _ = fs::remove_dir_all(&current);
                    }
                    current = step;
                    done.push(Done { operation: name, removed, added: (stats.quads + removed).saturating_sub(before), statements: stats.quads,
                                     seconds: started.elapsed().as_secs_f64(), method: if stats.merged { "merge" } else { "rebuild" } });
                    continue;
                }
                None => done.last().map(|d| d.statements),
            };
            let statements = match statements {
                Some(n) => n,
                None => Store::open(&current)?.quads,
            };
            done.push(Done { operation: if name.is_empty() { "passed over (SILENT)" } else { name }, removed: 0, added: 0, statements,
                             seconds: started.elapsed().as_secs_f64(), method: "none" });
        }
        Ok(())
    })();
    let _ = fs::remove_file(&tmp);
    match result {
        Ok(()) => {
            if current != db {
                builder::replace(db, &current)?;
            }
            Ok(done)
        }
        Err(e) => {
            if current != db {
                let _ = fs::remove_dir_all(&current);
            }
            Err(e)
        }
    }
}
