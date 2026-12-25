// Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later
//! TriGraph inner core. Python sees it as `trigraph._core`.

pub mod builder;
pub mod eval;
pub mod expr;
pub mod graphout;
pub mod gzip;
pub mod hash;
pub mod regex;
pub mod rdfxml;
pub mod registry;
pub mod server;
pub mod sparql;
pub mod store;
pub mod syntax;
pub mod term;
pub mod turtle;
pub mod update;

use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use pyo3::types::PyDict;

use registry::ROLES;
use store::{Cell, Slot};

fn format_of(name: &str) -> PyResult<builder::Format> {
    match name {
        "ntriples" => Ok(builder::Format::Lines),
        "turtle" => Ok(builder::Format::Turtle),
        "trig" => Ok(builder::Format::Trig),
        "rdfxml" => Ok(builder::Format::RdfXml),
        "database" => Ok(builder::Format::Database),
        _ => Err(PyValueError::new_err(format!("unknown format {name}: ntriples, turtle, trig or rdfxml"))),
    }
}

/// One source as Python hands it over: path, format ("ntriples", "turtle", "trig", "rdfxml", or "database" for a
/// database folder that exists), base IRI, graph IRI for the statements that name no graph, strict, and for a
/// database the graphs whose statements are left out ("" is the default graph).
type SourceArg = (String, String, Option<String>, Option<String>, bool, Vec<String>);

/// Build a database folder from one file or several, read one after the other. For each source: the format;
/// base, the IRI that relative IRIs of a Turtle, TriG or RDF/XML file are resolved against; graph, the named graph
/// of its statements that name none (None: the default graph); strict, whether an IRI with a character the
/// standard does not allow ends the build (otherwise it is kept and listed under "warnings"). prefixes: the prefix
/// registry, in order (prefix 1 first). load: the load number kept in blank node Data. Returns counts, sizes and
/// seconds for each step, and under "files" what each file gave: (lines, statements, rejected lines, warnings,
/// seconds).
#[pyfunction]
#[pyo3(signature = (sources, out_dir, prefixes, load = 1, sort_mb = 512, after = None))]
fn build<'py>(py: Python<'py>, sources: Vec<SourceArg>, out_dir: &str, prefixes: Vec<String>, load: u32, sort_mb: usize,
              after: Option<String>) -> PyResult<Bound<'py, PyDict>> {
    let mut list = Vec::with_capacity(sources.len());
    for (path, format, base, graph, strict, without) in sources {
        let graph = match graph {
            Some(g) => {
                if !turtle::has_scheme(&g) || turtle::iri_fault(&g).is_some() {
                    return Err(PyValueError::new_err(format!("the graph must be named by a full IRI such as http://example.org/graph, not {g:?}")));
                }
                Some(term::Term::Iri(g))
            }
            None => None,
        };
        let without_default = without.iter().any(|g| g.is_empty());
        let without = without.into_iter().filter(|g| !g.is_empty()).map(term::Term::Iri).collect();
        list.push(builder::Source { base, graph, strict, without, without_default,
                                    ..builder::Source::file(std::path::PathBuf::from(path), format_of(&format)?) });
    }
    let stats = py
        .detach(|| builder::build_after(&list, std::path::Path::new(out_dir), prefixes, load, sort_mb,
                                        after.as_deref().map(std::path::Path::new)))
        .map_err(PyValueError::new_err)?;
    stats_dict(py, stats)
}

/// Changes a database by merging (src/builder/merge.rs): `old` without the graphs `gone` ("" is the default graph)
/// and with the statements of `delta`, a database built from the added files with build(..., after=old). The new
/// database is written to `out`. Returns None when this change is one the merge does not do; the caller then
/// builds the database anew.
#[pyfunction]
#[pyo3(signature = (old, delta, gone, out, sort_mb = 512))]
fn merge<'py>(py: Python<'py>, old: &str, delta: Option<String>, gone: Vec<String>, out: &str, sort_mb: usize)
    -> PyResult<Option<Bound<'py, PyDict>>> {
    let gone_default = gone.iter().any(|g| g.is_empty());
    let graphs: Vec<term::Term> = gone.into_iter().filter(|g| !g.is_empty()).map(term::Term::Iri).collect();
    let done = py.detach(|| builder::merge(std::path::Path::new(old), delta.as_deref().map(std::path::Path::new), &graphs,
                                           gone_default, &[], std::path::Path::new(out), sort_mb));
    match done {
        Ok(stats) => Ok(Some(stats_dict(py, stats)?)),
        Err(e) if e == builder::NOT_BY_MERGE => {
            let _ = std::fs::remove_dir_all(out);
            Ok(None)
        }
        Err(e) => {
            let _ = std::fs::remove_dir_all(out);
            Err(PyValueError::new_err(e))
        }
    }
}

/// What a build or a merge gave, for Python.
fn stats_dict<'py>(py: Python<'py>, stats: builder::Stats) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    d.set_item("lines", stats.lines)?;
    d.set_item("quads", stats.quads)?;
    d.set_item("repeated", stats.repeated)?;
    d.set_item("rejected", stats.rejected)?;
    d.set_item("warnings", stats.notes.first)?;
    d.set_item("warning_count", stats.notes.count)?;
    d.set_item("graphs", stats.role_terms[0])?;
    d.set_item("subjects", stats.role_terms[1])?;
    d.set_item("predicates", stats.role_terms[2])?;
    d.set_item("objects", stats.role_terms[3])?;
    d.set_item("datatypes", stats.datatypes)?;
    d.set_item("prefixes", stats.prefixes)?;
    d.set_item("cross_terms", stats.cross_terms)?;
    d.set_item("table_keys", stats.table_keys.to_vec())?;
    d.set_item("bytes", stats.bytes)?;
    d.set_item("id_bits", stats.id_bits.to_vec())?;
    d.set_item("id_bytes", stats.id_bytes)?;
    d.set_item("text_grams", stats.text_grams)?;
    d.set_item("files", stats.files.iter().map(|f| (f.lines, f.statements, f.rejected, f.notes, f.seconds)).collect::<Vec<_>>())?;
    d.set_item("seconds", stats.seconds.iter().map(|(k, v)| (k.to_string(), *v)).collect::<Vec<_>>())?;
    Ok(d)
}

/// Reads a Turtle, TriG or RDF/XML file and gives `each` every statement, until `limit` statements have been given.
fn read_rdf(source: &str, format: &str, base: Option<&str>, strict: bool, limit: usize,
            each: &mut dyn FnMut(&term::Term, &term::Term, &term::Term, Option<&term::Term>)) -> PyResult<u64> {
    let format = format_of(format)?;
    if format == builder::Format::Lines {
        return Err(PyValueError::new_err("this reads turtle, trig or rdfxml"));
    }
    let file = gzip::open(std::path::Path::new(source)).map_err(|e| PyValueError::new_err(format!("{source}: {e}")))?;
    let mut n = 0usize;
    let mut emit = |s: &term::Term, p: &term::Term, o: &term::Term, g: Option<&term::Term>| -> Result<(), String> {
        if n >= limit {
            return Err(turtle::STOP.to_string());
        }
        n += 1;
        each(s, p, o, g);
        Ok(())
    };
    let mut notes = turtle::Notes::default();
    match format {
        builder::Format::RdfXml => rdfxml::read(file, base, strict, &mut notes, &mut emit),
        _ => turtle::read(file, format == builder::Format::Trig, base, strict, &mut notes, &mut emit),
    }
    .map_err(|e| PyValueError::new_err(gzip::explain(std::path::Path::new(source), e)))?;
    Ok(notes.count)
}

/// The IRIs of the first `limit` statements of a Turtle, TriG or RDF/XML file, each once, in the order they are met: the
/// subject, predicate, object and graph of each statement. Datatype IRIs are not terms and are left out.
#[pyfunction]
#[pyo3(signature = (source, format, base = None, limit = 200_000))]
fn sample_iris(py: Python<'_>, source: &str, format: &str, base: Option<String>, limit: usize) -> PyResult<Vec<String>> {
    py.detach(|| {
        let mut seen: std::collections::HashSet<String> = Default::default();
        let mut order = Vec::new();
        read_rdf(source, format, base.as_deref(), false, limit, &mut |s, p, o, g| {
            for t in [Some(s), Some(p), Some(o), g].into_iter().flatten() {
                if let term::Term::Iri(i) = t {
                    if !seen.contains(i) {
                        seen.insert(i.clone());
                        order.push(i.clone());
                    }
                }
            }
        })?;
        Ok(order)
    })
}

/// Reads a source file to its end and counts: (statements, lines, IRIs kept against the standard, rejected lines).
/// Nothing is kept, so a file of any size can be tried. An N-Triples or N-Quads file never fails: its bad lines
/// are counted. A Turtle, TriG or RDF/XML file with a syntax error raises ValueError.
#[pyfunction]
#[pyo3(signature = (source, format, base = None, strict = false))]
fn _count(py: Python<'_>, source: &str, format: &str, base: Option<String>, strict: bool) -> PyResult<(u64, u64, u64, u64)> {
    py.detach(|| {
        let format = format_of(format)?;
        let file = gzip::open(std::path::Path::new(source)).map_err(|e| PyValueError::new_err(format!("{source}: {e}")))?;
        let mut n = 0u64;
        if format == builder::Format::Lines {
            use std::io::BufRead;
            let mut reader = std::io::BufReader::with_capacity(1 << 20, file);
            let (mut line, mut lines, mut rejected) = (String::new(), 0u64, 0u64);
            loop {
                line.clear();
                if reader.read_line(&mut line).map_err(|e| PyValueError::new_err(format!("{source}: {e}")))? == 0 {
                    return Ok((n, lines, 0, rejected));
                }
                lines += 1;
                match term::parse_line(line.trim_end_matches(['\n', '\r'])) {
                    Ok(Some(_)) => n += 1,
                    Ok(None) => {}
                    Err(_) => rejected += 1,
                }
            }
        }
        let mut emit = |_: &term::Term, _: &term::Term, _: &term::Term, _: Option<&term::Term>| -> Result<(), String> {
            n += 1;
            Ok(())
        };
        let mut notes = turtle::Notes::default();
        let lines = match format {
            builder::Format::RdfXml => rdfxml::read(file, base.as_deref(), strict, &mut notes, &mut emit),
            _ => turtle::read(file, format == builder::Format::Trig, base.as_deref(), strict, &mut notes, &mut emit),
        }
        .map_err(|e| PyValueError::new_err(gzip::explain(std::path::Path::new(source), e)))?;
        Ok((n, lines, notes.count, 0))
    })
}

/// Writes what a file holds to another file, unpacked when it is a gzip file. For the checks. Returns the bytes
/// written.
#[pyfunction]
fn _gunzip(py: Python<'_>, source: &str, target: &str) -> PyResult<u64> {
    py.detach(|| {
        let io = |e: std::io::Error| PyValueError::new_err(format!("{source}: {e}"));
        let mut from = gzip::open(std::path::Path::new(source)).map_err(io)?;
        let mut to = std::io::BufWriter::with_capacity(1 << 20, std::fs::File::create(target).map_err(io)?);
        std::io::copy(&mut from, &mut to).map_err(io)
    })
}

/// Does a SPARQL 1.1 Update request on the database folder `path` (see update.rs). Returns, for each operation
/// in its order, a dict: operation, removed, added, statements (of the database after it), seconds. All of the
/// request or nothing: an error leaves the database as it was. timeout and max_memory_mb: the limits of each
/// WHERE, as for a query. load_files: may LOAD read files of this machine.
#[pyfunction]
#[pyo3(signature = (path, text, timeout = None, max_memory_mb = None, sort_mb = 512, load_files = true, using = Vec::new(),
                    using_named = Vec::new()))]
#[allow(clippy::too_many_arguments)]
fn sparql_update<'py>(py: Python<'py>, path: &str, text: &str, timeout: Option<f64>, max_memory_mb: Option<u64>, sort_mb: usize,
                      load_files: bool, using: Vec<String>, using_named: Vec<String>) -> PyResult<Vec<Bound<'py, PyDict>>> {
    let opt = update::Options {
        limits: eval::Limits { seconds: timeout, bytes: eval::memory_limit(max_memory_mb), cancel: None },
        sort_mb, files: load_files, using, using_named,
    };
    let done = py.detach(|| update::run(std::path::Path::new(path), text, &opt)).map_err(PyValueError::new_err)?;
    done.into_iter().map(|x| {
        let d = PyDict::new(py);
        d.set_item("operation", x.operation)?;
        d.set_item("removed", x.removed)?;
        d.set_item("added", x.added)?;
        d.set_item("statements", x.statements)?;
        d.set_item("seconds", x.seconds)?;
        d.set_item("method", x.method)?;
        Ok(d)
    }).collect()
}

/// Reads a SPARQL 1.1 Update request without doing it: the number of its operations. An error says what is wrong.
#[pyfunction]
fn check_update(text: &str) -> PyResult<usize> {
    update::check(text).map_err(PyValueError::new_err)
}

/// Writes the statements of a database to a file. format: "nquads" (the default: N-Quads lines, N-Triples lines
/// for the default graph) or "trig", which say which graph a statement is in; "ntriples", "turtle", "rdfxml" or
/// "jsonld", which do not. graphs: only the statements of these graphs ("" is the default graph); None: all, and
/// in a format without graphs each triple once. Returns the number of statements written. On an error no file is
/// left.
#[pyfunction]
#[pyo3(signature = (path, target, graphs = None, format = None))]
fn dump(py: Python<'_>, path: &str, target: &str, graphs: Option<Vec<String>>, format: Option<&str>) -> PyResult<u64> {
    let format = match format {
        None => graphout::GraphFormat::NQuads,
        Some(name) => graphout::GraphFormat::named(name).ok_or_else(|| {
            PyValueError::new_err(format!("unknown format {name:?}: nquads, trig, ntriples, turtle, rdfxml or jsonld"))
        })?,
    };
    py.detach(|| {
        use std::io::Write;
        let io = |e: std::io::Error| PyValueError::new_err(format!("{target}: {e}"));
        let st = store::Store::open(std::path::Path::new(path)).map_err(PyValueError::new_err)?;
        let wanted: Option<Vec<u64>> = graphs.map(|list| {
            list.iter().filter_map(|g| if g.is_empty() { Some(0) } else { st.lookup(registry::GRAPH, &term::Term::Iri(g.clone())) }).collect()
        });
        let mut out = std::io::BufWriter::with_capacity(1 << 20, std::fs::File::create(target).map_err(io)?);
        let mut failed: Option<std::io::Error> = None;
        let written = graphout::write_store(&st, wanted.as_deref(), format, &[], &mut |text| {
            if let Err(e) = out.write_all(text.as_bytes()) {
                failed = Some(e);
            }
            text.clear();
            failed.is_none()
        });
        let done = match (written, failed) {
            (_, Some(e)) => Err(io(e)),
            (Err(e), _) => Err(PyValueError::new_err(e)),
            (Ok(n), None) => out.flush().map(|_| n).map_err(io),
        };
        if done.is_err() {
            drop(out);
            let _ = std::fs::remove_file(target); // half a file is no file
        }
        done
    })
}

/// A term for the checks: its kind (iri, blank or literal), its text, and for a literal its datatype (a full IRI,
/// or @ and the language tag).
type Plain = (&'static str, String, String);

fn plain(t: &term::Term) -> Plain {
    match t {
        term::Term::Iri(i) => ("iri", i.clone(), String::new()),
        term::Term::Blank(b) => ("blank", b.clone(), String::new()),
        term::Term::Literal { value, datatype } => ("literal", value.clone(), datatype.clone()),
    }
}

/// The statements of a file as the reader gives them, for the checks: each a list of three or four terms.
#[pyfunction]
#[pyo3(signature = (source, format, base = None, strict = false))]
fn _statements(py: Python<'_>, source: &str, format: &str, base: Option<String>, strict: bool) -> PyResult<Vec<Vec<Plain>>> {
    py.detach(|| {
        let mut out = Vec::new();
        if format_of(format)? == builder::Format::Lines {
            use std::io::Read;
            let mut text = String::new();
            gzip::open(std::path::Path::new(source)).and_then(|mut f| f.read_to_string(&mut text))
                .map_err(|e| PyValueError::new_err(format!("{source}: {e}")))?;
            for (n, line) in text.lines().enumerate() {
                match term::parse_line(line).map_err(|e| PyValueError::new_err(format!("line {}: {e}", n + 1)))? {
                    Some((s, p, o, g)) => out.push([Some(&s), Some(&p), Some(&o), g.as_ref()].into_iter().flatten().map(plain).collect()),
                    None => {}
                }
            }
            return Ok(out);
        }
        read_rdf(source, format, base.as_deref(), strict, usize::MAX, &mut |s, p, o, g| {
            out.push([Some(s), Some(p), Some(o), g].into_iter().flatten().map(plain).collect());
        })?;
        Ok(out)
    })
}

fn role_of(name: &str) -> PyResult<usize> {
    ROLES.iter().position(|r| *r == name).ok_or_else(|| PyValueError::new_err(format!("unknown role {name}")))
}

/// An open TriGraph database. Terms are written as in N-Triples (<iri>, "literal"^^<type>, _:b).
#[pyclass(frozen)]
struct Store {
    inner: store::Store,
}

impl Store {
    fn id(&self, role: usize, text: &str) -> PyResult<Option<u64>> {
        self.inner.lookup_text(role, text).map_err(PyValueError::new_err)
    }

    /// Variables and resolved slots of patterns given as (subject, predicate, object) strings; None when a constant
    /// term is not in the database in its position's role (then there is no answer).
    fn resolve(&self, patterns: &[(String, String, String)]) -> PyResult<Option<(Vec<String>, Vec<[Slot; 3]>)>> {
        let mut vars: Vec<String> = Vec::new();
        let mut out = Vec::new();
        for (s, p, o) in patterns {
            let mut slots = [Slot::Id(0); 3];
            for (pos, (text, role)) in [(s, registry::SUBJECT), (p, registry::PREDICATE), (o, registry::OBJECT)]
                .into_iter().enumerate() {
                slots[pos] = if let Some(name) = text.strip_prefix('?') {
                    let v = vars.iter().position(|x| x == name).unwrap_or_else(|| {
                        vars.push(name.to_string());
                        vars.len() - 1
                    });
                    Slot::Var(v)
                } else {
                    match self.id(role, text)? {
                        Some(id) => Slot::Id(id),
                        None => return Ok(None),
                    }
                };
            }
            out.push(slots);
        }
        Ok(Some((vars, out)))
    }

    fn cell_text(&self, c: &Cell) -> Option<String> {
        if c.0 == 255 { None } else { Some(self.inner.text(c.0 as usize, c.1)) }
    }
}

#[pymethods]
impl Store {
    #[new]
    fn new(path: &str) -> PyResult<Self> {
        Ok(Store { inner: store::Store::open(std::path::Path::new(path)).map_err(PyValueError::new_err)? })
    }

    /// Number of quads.
    #[getter]
    fn quads(&self) -> u64 {
        self.inner.quads
    }

    /// Distinct terms in a role ("graph", "subject", "predicate", "object"): the length of its registry.
    fn count(&self, role: &str) -> PyResult<usize> {
        Ok(self.inner.count(role_of(role)?))
    }

    /// The List of a term in a role: [(graph number, triples)].
    fn list(&self, role: &str, term: &str) -> PyResult<Vec<(u32, u32)>> {
        let r = role_of(role)?;
        Ok(match self.id(r, term)? {
            Some(id) => self.inner.list(r, id),
            None => Vec::new(),
        })
    }

    /// Rows of a basic graph pattern: (variable names, rows of terms). patterns: [(s, p, o)], "?x" for a variable.
    #[pyo3(signature = (patterns, limit = None))]
    fn query(&self, py: Python<'_>, patterns: Vec<(String, String, String)>, limit: Option<usize>)
        -> PyResult<(Vec<String>, Vec<Vec<Option<String>>>)> {
        let (vars, slots) = match self.resolve(&patterns)? {
            Some(x) => x,
            None => return Ok((Vec::new(), Vec::new())),
        };
        let n = vars.len();
        let rows = py.detach(|| self.inner.join(&slots, n, limit));
        let text: Vec<Vec<Option<String>>> = py.detach(|| rows.iter()
            .map(|r| r.iter().map(|c| self.cell_text(c)).collect()).collect());
        Ok((vars, text))
    }

    /// Number of rows of a basic graph pattern, without writing any term as text.
    fn query_count(&self, py: Python<'_>, patterns: Vec<(String, String, String)>) -> PyResult<usize> {
        let (vars, slots) = match self.resolve(&patterns)? {
            Some(x) => x,
            None => return Ok(0),
        };
        let n = vars.len();
        Ok(py.detach(|| self.inner.join(&slots, n, None).len()))
    }

    /// COUNT(?s) GROUP BY ?o for one predicate: [(object, count)] in object value order.
    fn group_by_object(&self, py: Python<'_>, predicate: &str) -> PyResult<Vec<(String, u64)>> {
        let Some(p) = self.id(registry::PREDICATE, predicate)? else { return Ok(Vec::new()) };
        Ok(py.detach(|| self.inner.group_by_object(p).into_iter()
            .map(|(o, c)| (self.inner.text(registry::OBJECT, o), c)).collect()))
    }

    /// (subject, object) pairs of a predicate in object value order (descending when desc), at most limit.
    #[pyo3(signature = (predicate, desc = false, limit = 100))]
    fn order_by_object(&self, py: Python<'_>, predicate: &str, desc: bool, limit: usize)
        -> PyResult<Vec<(String, String)>> {
        let Some(p) = self.id(registry::PREDICATE, predicate)? else { return Ok(Vec::new()) };
        // None: the predicate's objects are not literals of one datatype, so table 3 is not in ORDER BY's order
        let found = py.detach(|| self.inner.order_by_object(p, desc, limit)).ok_or_else(|| PyValueError::new_err(
            "this predicate's objects are not literals of one datatype; use sparql() with ORDER BY"))?;
        Ok(py.detach(|| found.into_iter()
            .map(|(s, o)| (self.inner.text(registry::SUBJECT, s), self.inner.text(registry::OBJECT, o))).collect()))
    }

    /// Answer a SPARQL query (SELECT or ASK); returns SPARQL JSON results as text. timeout: seconds after which the
    /// query is stopped (None: no limit). max_memory_mb: the query is stopped when it holds more than this many
    /// megabytes of rows, or of answer text, at once. None: the default limit, a quarter of the machine's memory
    /// (see default_memory_mb). 0: no limit. A stopped query raises ValueError.
    ///
    /// SELECT and ASK give SPARQL JSON results; CONSTRUCT and DESCRIBE give their triples as N-Triples.
    /// default_graphs, named_graphs: the dataset of a query that names none with FROM (lists of graph IRIs), as the
    /// SPARQL Protocol's default-graph-uri and named-graph-uri. Without either, the default graph is every graph
    /// of the database together, and GRAPH can name each of them.
    /// format: "json" (the default), "xml", "csv" or "tsv" for the rows of SELECT and the answer of ASK;
    /// "ntriples" (the default), "turtle", "rdfxml" or "jsonld" for the triples of CONSTRUCT and DESCRIBE.
    #[pyo3(signature = (query, timeout = None, max_memory_mb = None, default_graphs = None, named_graphs = None, format = None))]
    #[allow(clippy::too_many_arguments)]
    fn sparql(&self, py: Python<'_>, query: &str, timeout: Option<f64>, max_memory_mb: Option<u64>,
              default_graphs: Option<Vec<String>>, named_graphs: Option<Vec<String>>, format: Option<&str>) -> PyResult<String> {
        let limits = eval::Limits { seconds: timeout, bytes: eval::memory_limit(max_memory_mb), cancel: None };
        let (d, n) = (default_graphs.unwrap_or_default(), named_graphs.unwrap_or_default());
        // one name for both kinds of answer: a format for rows leaves triples as N-Triples, and the other way round
        let (format, graph_format) = match format {
            None => (eval::Format::Json, graphout::GraphFormat::NTriples),
            Some(name) => match (eval::Format::named(name), graphout::GraphFormat::named(name).filter(|f| !f.with_graphs())) {
                (None, None) => return Err(PyValueError::new_err(format!(
                    "unknown result format {name:?}: json, xml, csv or tsv for rows; ntriples, turtle, rdfxml or jsonld for the triples of CONSTRUCT and DESCRIBE"))),
                (rows, triples) => (rows.unwrap_or_default(), triples.unwrap_or_default()),
            },
        };
        py.detach(|| server::answer_as(&self.inner, query, &d, &n, format, graph_format, &limits)).map_err(PyValueError::new_err)
    }

    /// (subject, object) pairs of a predicate whose object is a number with object `op` value (>, >=, <, <=, =).
    fn filter_number(&self, py: Python<'_>, predicate: &str, op: &str, value: f64) -> PyResult<Vec<(String, String)>> {
        let Some(p) = self.id(registry::PREDICATE, predicate)? else { return Ok(Vec::new()) };
        Ok(py.detach(|| self.inner.filter_number(p, op, value).into_iter()
            .map(|(s, o)| (self.inner.text(registry::SUBJECT, s), self.inner.text(registry::OBJECT, o))).collect()))
    }
}

/// Serve a database over HTTP (SPARQL Protocol) at addr, for example "127.0.0.1:8772". Blocks.
/// timeout and max_memory_mb: the limits of every query (see Store.sparql). A query is also stopped when its client
/// closes the connection. allow_origin: "*" or one origin such as "https://example.org"; every answer then carries
/// Access-Control-Allow-Origin, so that web pages of that origin can read it. max_connections: the connections
/// served at one time (None: 64; 0: no limit); one more gets HTTP 503. keys: (name, may it change the database,
/// SHA-256 of the key in hexadecimal) for each key. public_read: with keys, reading needs none. log: a file that
/// gets a line for each request; log_queries: with the text of each query. per_client and per_minute: requests
/// of one client address at one time, and begun in a minute (0: no limit). max_upload_mb: the largest file taken
/// at /data. sort_mb: the memory a change may use for sorting. trust_proxy: the addresses of the proxies in front;
/// a request from one of them is counted and logged under the client address in its X-Forwarded-For line.
#[pyfunction]
#[pyo3(signature = (path, addr, timeout = None, max_memory_mb = None, allow_origin = None, max_connections = None, keys = Vec::new(),
                    public_read = false, log = None, log_queries = false, per_client = 0, per_minute = 0, max_upload_mb = 1024,
                    sort_mb = 512, trust_proxy = Vec::new()))]
#[allow(clippy::too_many_arguments)]
fn serve(py: Python<'_>, path: &str, addr: &str, timeout: Option<f64>, max_memory_mb: Option<u64>, allow_origin: Option<String>,
         max_connections: Option<usize>, keys: Vec<(String, bool, String)>, public_read: bool, log: Option<String>,
         log_queries: bool, per_client: usize, per_minute: usize, max_upload_mb: u64, sort_mb: usize, trust_proxy: Vec<String>)
         -> PyResult<()> {
    let mut trusted = Vec::new();
    for t in &trust_proxy {
        let a: std::net::IpAddr = t.trim().parse().map_err(|_| {
            PyValueError::new_err(format!("trust_proxy takes the addresses of proxies, such as 127.0.0.1 or ::1, not {t:?}"))
        })?;
        trusted.push(a.to_canonical());
    }
    for (name, _, hash) in &keys {
        if hash.len() != 64 || !hash.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) {
            return Err(PyValueError::new_err(format!("the key of {name} is not given as a SHA-256 in lower-case hexadecimal")));
        }
    }
    if let Some(o) = &allow_origin {
        if !server::origin_ok(o) {
            return Err(PyValueError::new_err(format!(
                "allow_origin must be \"*\" or one origin such as https://example.org (scheme and host, no path), not {o:?}")));
        }
    }
    let st = std::sync::Arc::new(store::Store::open(std::path::Path::new(path)).map_err(PyValueError::new_err)?);
    let limits = eval::Limits { seconds: timeout, bytes: eval::memory_limit(max_memory_mb), cancel: None };
    let cfg = server::Config {
        limits, allow_origin, max_connections: max_connections.unwrap_or(server::DEFAULT_CONNECTIONS),
        keys: keys.into_iter().map(|(name, write, hash)| server::Key { name, write, hash }).collect(),
        public_read, log: log.map(std::path::PathBuf::from), log_queries, per_client, per_minute,
        db: std::path::PathBuf::from(path), max_upload: max_upload_mb << 20, sort_mb, trusted,
    };
    py.detach(|| server::serve(st, addr, cfg)).map_err(|e| PyValueError::new_err(e.to_string()))
}

/// Sets how many threads one query may use, for every database of this process. 1: a query stays on one thread.
/// 0: as many as the environment variable TRIGRAPH_THREADS says, else as many as the machine has cores.
#[pyfunction]
fn set_threads(n: usize) {
    eval::set_threads(n)
}

/// How many threads one query may use.
#[pyfunction]
fn threads() -> usize {
    eval::threads()
}

/// Works out the planner's statistics (the join sizes of pairs of predicates) for a database folder and writes them
/// into it. A database built by this version has them already; this adds them to one built before. Returns the
/// bytes written.
#[pyfunction]
fn add_statistics(py: Python<'_>, path: &str) -> PyResult<u64> {
    let dir = std::path::Path::new(path);
    py.detach(|| store::Store::open(dir).and_then(|st| st.write_pair_counts(dir))).map_err(PyValueError::new_err)
}

/// The memory limit in megabytes of a query that is given none (see Store.sparql); None: no limit.
#[pyfunction]
fn default_memory_mb() -> Option<u64> {
    eval::default_memory().map(|b| b >> 20)
}

/// For tests of the planner: use this join order (pattern numbers) for joins of that many patterns; None: the planner's.
#[pyfunction]
#[pyo3(signature = (order = None))]
fn _plan_order(order: Option<Vec<usize>>) {
    eval::force_order(order)
}

/// For tests of the planner: switch noting on or off; returns [(order, rows expected after each step, rows found)].
#[pyfunction]
fn _plan_trace(on: bool) -> Vec<(Vec<usize>, Vec<f64>, Vec<u64>)> {
    eval::trace(on)
}

/// For tests of the planner: the matches the last query looked at on its own thread.
#[pyfunction]
fn _last_work() -> usize {
    eval::last_work()
}

/// For tests: which engine answers the query, "join" (the join engine takes it whole) or "general".
#[pyfunction]
fn _plan_kind(query: &str) -> PyResult<&'static str> {
    match sparql::parse(query).map_err(PyValueError::new_err)? {
        sparql::Plan::Fast(_) => Ok("join"),
        sparql::Plan::Full(_) => Ok("general"),
    }
}

/// For tests: reads a query as the grammar and its notes define it, without asking whether its functions exist.
/// Raises ValueError for a query that is not SPARQL 1.1.
#[pyfunction]
fn _syntax(query: &str) -> PyResult<()> {
    let ast = syntax::parse(query).map_err(PyValueError::new_err)?;
    sparql::check(&ast, &ast.vars).map_err(PyValueError::new_err)
}

#[pymodule]
fn _core(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(wrap_pyfunction!(_syntax, m)?)?;
    m.add_function(wrap_pyfunction!(_plan_kind, m)?)?;
    m.add_function(wrap_pyfunction!(add_statistics, m)?)?;
    m.add_function(wrap_pyfunction!(default_memory_mb, m)?)?;
    m.add_function(wrap_pyfunction!(_plan_order, m)?)?;
    m.add_function(wrap_pyfunction!(_plan_trace, m)?)?;
    m.add_function(wrap_pyfunction!(_last_work, m)?)?;
    m.add_function(wrap_pyfunction!(build, m)?)?;
    m.add_function(wrap_pyfunction!(sample_iris, m)?)?;
    m.add_function(wrap_pyfunction!(merge, m)?)?;
    m.add_function(wrap_pyfunction!(dump, m)?)?;
    m.add_function(wrap_pyfunction!(sparql_update, m)?)?;
    m.add_function(wrap_pyfunction!(check_update, m)?)?;
    m.add_function(wrap_pyfunction!(_statements, m)?)?;
    m.add_function(wrap_pyfunction!(_count, m)?)?;
    m.add_function(wrap_pyfunction!(_gunzip, m)?)?;
    m.add_function(wrap_pyfunction!(serve, m)?)?;
    m.add_function(wrap_pyfunction!(set_threads, m)?)?;
    m.add_function(wrap_pyfunction!(threads, m)?)?;
    m.add_class::<Store>()?;
    Ok(())
}
