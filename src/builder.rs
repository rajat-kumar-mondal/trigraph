// Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later
//! Building a database from N-Triples, N-Quads, Turtle, TriG and RDF/XML files (design note sections 3 to 8).
//!
//! Steps: read and register every term; remove repeated quads; fill the Lists; sort each sub-registry (step 4); find
//! the terms used in two or more roles (cross table); build tables 1 to 4, the graph table and the text index
//! (step 5); write everything to a folder.
//!
//! In memory an ID is packed with fixed widths (8 + 40 + 16 bits, registry.rs). On disk the widths are chosen for each
//! database from the real registry sizes (solution 2), so IDs take 4 bytes whenever they fit in 32 bits. The order of
//! IDs is the same in both packings (datatype, then number, then prefix), so sorted files stay sorted.

use std::cmp::{Ordering, Reverse};
use std::collections::BinaryHeap;
use std::fs::{self, File};
use std::io::{BufRead, BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;

use crate::registry::*;
use crate::term::{parse_line, Term};

mod merge;
pub use merge::{merge, NOT_BY_MERGE};

/// How the source file is written.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Format {
    /// N-Triples or N-Quads: one statement a line. A line that cannot be read is left out and reported.
    Lines,
    /// Turtle. A syntax error ends the build.
    Turtle,
    /// TriG: Turtle with named graphs.
    Trig,
    /// RDF/XML. A syntax error ends the build.
    RdfXml,
    /// A database folder that exists: its statements are taken as they are, but for the graphs named in
    /// `Source::without`. This is how a database is changed: the old one is a source of the new one.
    Database,
}

/// One source file of a build.
#[derive(Clone)]
pub struct Source {
    pub path: PathBuf,
    pub format: Format,
    /// Turtle, TriG, RDF/XML: the IRI that relative IRIs are resolved against until the file names its own.
    pub base: Option<String>,
    /// The graph of the statements that name none; None: the default graph.
    pub graph: Option<Term>,
    /// Turtle, TriG, RDF/XML: an IRI with a character the standard does not allow ends the build; otherwise it is
    /// kept and listed in `Stats::notes`.
    pub strict: bool,
    /// A database as the source: the named graphs whose statements are left out, and whether those of the default
    /// graph are.
    pub without: Vec<Term>,
    pub without_default: bool,
    /// A database as the source: single statements that are left out, as its own IDs (graph, subject, predicate,
    /// object; graph 0 for the default graph), sorted.
    pub without_statements: Vec<[u64; 4]>,
    /// The blank node labels of the file stay as they are (see `scoped`): the file names nodes of the database it
    /// is added to, and has given its new nodes labels that are free there.
    pub as_is: bool,
}

impl Source {
    /// A file with nothing special about it.
    pub fn file(path: PathBuf, format: Format) -> Source {
        Source { path, format, base: None, graph: None, strict: false, without: Vec::new(), without_default: false,
                 without_statements: Vec::new(), as_is: false }
    }
}

/// What one source file gave.
pub struct FileStats {
    pub lines: u64,
    /// Statements read, repeated ones too.
    pub statements: u64,
    pub rejected: u64,
    pub notes: u64,
    pub seconds: f64,
}

/// Changes the database in `db` in its place: without the statements of the graphs `gone` (and of the default
/// graph when `gone_default`), and with those of the files `added`. By merging where that can be done (merge.rs),
/// else by a build with the old database as a source. The new database is made beside the old one and takes its
/// place only when it is complete; on an error the old one stays as it was. The prefix list stays the old one.
pub fn change(db: &Path, added: &[Source], gone: &[Term], gone_default: bool, sort_mb: usize) -> Result<Stats, String> {
    let target = beside(db, "new")?;
    let stats = change_into(db, &target, added, gone, gone_default, &[], sort_mb)?;
    replace(db, &target)?;
    Ok(stats)
}

/// A folder beside a database for what a change makes: .NAME.WHAT-PROCESS in the same folder.
pub fn beside(db: &Path, what: &str) -> Result<PathBuf, String> {
    let name = db.file_name().ok_or("the database needs a folder with a name")?.to_string_lossy().into_owned();
    Ok(db.parent().unwrap_or_else(|| Path::new(".")).join(format!(".{name}.{what}-{}", std::process::id())))
}

/// Puts the database made in `new` in the place of `db`, by two renames; the old one is then removed.
pub fn replace(db: &Path, new: &Path) -> Result<(), String> {
    let aside = beside(db, "old")?;
    let _ = fs::remove_dir_all(&aside);
    fs::rename(db, &aside).map_err(|e| e.to_string())?;
    if let Err(e) = fs::rename(new, db) {
        let _ = fs::rename(&aside, db);
        let _ = fs::remove_dir_all(new);
        return Err(e.to_string());
    }
    let _ = fs::remove_dir_all(&aside);
    Ok(())
}

/// As `change`, into the new folder `target`; the database in `db` stays as it is. `statements`: single statements
/// that are left out, as IDs of `db` (graph, subject, predicate, object; 0 for the default graph). On an error
/// nothing is left in `target`.
pub fn change_into(db: &Path, target: &Path, added: &[Source], gone: &[Term], gone_default: bool, statements: &[[u64; 4]],
                   sort_mb: usize) -> Result<Stats, String> {
    let small = {
        let mut name = target.file_name().ok_or("the new database needs a folder with a name")?.to_os_string();
        name.push(".added");
        target.with_file_name(name)
    };
    for d in [target, small.as_path()] {
        let _ = fs::remove_dir_all(d);
    }
    let (prefixes, load) = {
        let old = crate::store::Store::open(db)?;
        (old.prefixes.list.clone(), old.load)
    };
    let merged = (|| {
        if !added.is_empty() {
            build_after(added, &small, prefixes.clone(), load, sort_mb, Some(db))?;
        }
        merge(db, if added.is_empty() { None } else { Some(small.as_path()) }, gone, gone_default, statements, target, sort_mb)
    })();
    let _ = fs::remove_dir_all(&small);
    match merged {
        Ok(stats) => Ok(stats),
        Err(e) => {
            let _ = fs::remove_dir_all(target);
            if e != NOT_BY_MERGE {
                return Err(e);
            }
            let mut left: Vec<[u64; 4]> = statements.to_vec();
            left.sort_unstable();
            left.dedup();
            let mut sources = vec![Source { without: gone.to_vec(), without_default: gone_default, without_statements: left,
                                            ..Source::file(db.to_path_buf(), Format::Database) }];
            sources.extend(added.iter().cloned());
            build(&sources, target, prefixes, load, sort_mb).inspect_err(|_| {
                let _ = fs::remove_dir_all(target);
            })
        }
    }
}

/// A blank node of one file among several. The same label in two files names two nodes, so the label of every
/// file after the first gets the number of its file in front: `b1` of the third file is `f3.b1`. A label of the
/// first file that already looks like that gets `f1.` in front, so no two labels can meet. `number`: 0 for a
/// source whose labels stay as they are (one file alone, or a database, whose labels were given so before).
fn scoped<'a>(t: &'a Term, number: u32) -> std::borrow::Cow<'a, Term> {
    use std::borrow::Cow;
    match t {
        Term::Blank(b) if number > 1 => Cow::Owned(Term::Blank(format!("f{number}.{b}"))),
        Term::Blank(b) if number == 1 && file_mark(b) > 0 => Cow::Owned(Term::Blank(format!("f1.{b}"))),
        _ => Cow::Borrowed(t),
    }
}

/// The N of a blank node label of the form fN.rest, as `scoped` makes them; 0 for any other label.
pub fn file_mark(label: &str) -> u32 {
    let digits = label.strip_prefix('f').map_or(0, |r| r.bytes().take_while(|c| c.is_ascii_digit()).count());
    if digits > 0 && label.as_bytes().get(1 + digits) == Some(&b'.') {
        label[1..1 + digits].parse().unwrap_or(u32::MAX)
    } else {
        0
    }
}

pub struct Stats {
    pub lines: u64,
    pub quads: u64,
    pub repeated: u64,
    pub rejected: Vec<(u64, String)>,
    pub role_terms: [usize; 4],
    pub datatypes: usize,
    pub prefixes: usize,
    pub cross_terms: usize,
    /// triples of the union of all graphs (a triple in several graphs counts once)
    pub triples: u64,
    pub table_keys: [usize; 3],
    pub bytes: u64,
    pub id_bits: [u32; 3],
    pub id_bytes: u32,
    pub text_grams: usize,
    pub seconds: Vec<(&'static str, f64)>,
    /// Turtle, TriG, RDF/XML: IRIs kept although the standard does not allow a character of theirs.
    pub notes: crate::turtle::Notes,
    /// One entry for each source file, in the order they were read.
    pub files: Vec<FileStats>,
    /// The database was made by merging (merge.rs), not by a build.
    pub merged: bool,
}

fn bits_for(max: u64) -> u32 {
    (64 - max.leading_zeros()).max(1)
}

/// How IDs are written on disk: the bits of the number part (the datatype is above them), and whether an ID needs
/// 8 bytes.
#[derive(Clone, Copy)]
struct Layout {
    num_bits: u32,
    wide: bool,
}

/// Writes unsigned numbers as 4 bytes each when `wide` is false, else 8 bytes.
fn put(path: &Path, values: impl Iterator<Item = u64>, wide: bool) -> std::io::Result<u64> {
    let mut w = BufWriter::with_capacity(1 << 20, File::create(path)?);
    let mut n = 0u64;
    for v in values {
        if wide {
            w.write_all(&v.to_le_bytes())?;
        } else {
            debug_assert!(v <= u32::MAX as u64);
            w.write_all(&(v as u32).to_le_bytes())?;
        }
        n += 1;
    }
    w.flush()?;
    Ok(n * if wide { 8 } else { 4 })
}

/// Grouped table: rows sorted by their key columns; each distinct key once, with the values of its rows.
struct Grouped {
    keys: Vec<u64>, // k numbers per key
    offs: Vec<u64>, // where each key's values start; one more at the end
    vals: Vec<u64>,
    k: usize,
}

/// Appends a number in variable-length form: 7 bits a byte, the high bit set on every byte but the last.
fn varint(out: &mut Vec<u8>, mut n: u64) {
    loop {
        let low = (n & 0x7f) as u8;
        n >>= 7;
        if n == 0 {
            out.push(low);
            return;
        }
        out.push(low | 0x80);
    }
}

/// Sorts rows of N numbers that may not fit in memory. Rows are gathered up to `cap`; a full buffer is sorted and
/// written to a file (a run). At the end the runs are merged. Equal rows come out once. An input that fits in one
/// buffer never touches the disk.
struct Sorter<const N: usize> {
    buf: Vec<[u64; N]>,
    cap: usize,
    dir: PathBuf,
    name: &'static str,
    runs: Vec<PathBuf>,
}

impl<const N: usize> Sorter<N> {
    fn new(dir: &Path, name: &'static str, cap: usize) -> Self {
        Sorter { buf: Vec::new(), cap: cap.max(1024), dir: dir.to_path_buf(), name, runs: Vec::new() }
    }

    fn push(&mut self, row: [u64; N]) -> std::io::Result<()> {
        self.buf.push(row);
        if self.buf.len() >= self.cap { self.flush() } else { Ok(()) }
    }

    fn flush(&mut self) -> std::io::Result<()> {
        self.buf.sort_unstable();
        self.buf.dedup();
        let path = self.dir.join(format!("{}.{}.run", self.name, self.runs.len()));
        let mut w = BufWriter::with_capacity(1 << 20, File::create(&path)?);
        for row in &self.buf {
            for v in row {
                w.write_all(&v.to_le_bytes())?;
            }
        }
        w.flush()?;
        self.runs.push(path);
        self.buf.clear();
        Ok(())
    }

    /// The rows in order, each once.
    fn finish(mut self) -> std::io::Result<Merged<N>> {
        if self.runs.is_empty() {
            self.buf.sort_unstable();
            self.buf.dedup();
            return Ok(Merged { memory: Some(std::mem::take(&mut self.buf).into_iter()), readers: Vec::new(), heap: BinaryHeap::new(), last: None });
        }
        if !self.buf.is_empty() {
            self.flush()?;
        }
        self.buf = Vec::new();
        let mut m = Merged { memory: None, readers: Vec::new(), heap: BinaryHeap::new(), last: None };
        for path in &self.runs {
            m.readers.push(BufReader::with_capacity(1 << 18, File::open(path)?));
            let k = m.readers.len() - 1;
            m.refill(k);
        }
        Ok(m)
    }
}

/// The merged rows of a Sorter.
struct Merged<const N: usize> {
    memory: Option<std::vec::IntoIter<[u64; N]>>,
    readers: Vec<BufReader<File>>,
    heap: BinaryHeap<Reverse<([u64; N], usize)>>,
    last: Option<[u64; N]>,
}

impl<const N: usize> Merged<N> {
    fn refill(&mut self, k: usize) {
        let mut row = [0u64; N];
        let mut bytes = [0u8; 8];
        for v in row.iter_mut() {
            match self.readers[k].read_exact(&mut bytes) {
                Ok(()) => *v = u64::from_le_bytes(bytes),
                Err(e) if e.kind() == std::io::ErrorKind::UnexpectedEof => return, // this run is finished
                Err(e) => panic!("reading a run file of the build: {e}"),
            }
        }
        self.heap.push(Reverse((row, k)));
    }
}

impl<const N: usize> Iterator for Merged<N> {
    type Item = [u64; N];

    fn next(&mut self) -> Option<[u64; N]> {
        if let Some(m) = &mut self.memory {
            return m.next();
        }
        loop {
            let Reverse((row, k)) = self.heap.pop()?;
            self.refill(k);
            if self.last != Some(row) {
                self.last = Some(row);
                return Some(row);
            }
        }
    }
}

/// Gives the terms of one role to `emit` in the registry's sorted order, as (entry, Data). The terms are read from the
/// file they were written to while registering (in entry order). They are sorted in pieces of about `budget` bytes;
/// more than one piece: each is written to a file and the files are merged. `cmp` is the registry's order.
#[allow(clippy::type_complexity)]
fn sorted_terms(path: &Path, n: usize, budget: usize, tmp: &Path, name: &str,
                cmp: &dyn Fn(&(u32, String), &(u32, String)) -> Ordering,
                emit: &mut dyn FnMut(u32, &str) -> std::io::Result<()>) -> std::io::Result<()> {
    let bad = |e: std::string::FromUtf8Error| std::io::Error::new(std::io::ErrorKind::InvalidData, e);
    let mut input = BufReader::with_capacity(1 << 20, File::open(path)?);
    let mut runs: Vec<PathBuf> = Vec::new();
    let mut piece: Vec<(u32, String)> = Vec::new();
    let mut held = 0usize;
    let mut four = [0u8; 4];
    let write_run = |piece: &[(u32, String)], runs: &mut Vec<PathBuf>| -> std::io::Result<()> {
        let path = tmp.join(format!("{name}.terms.{}.run", runs.len()));
        let mut w = BufWriter::with_capacity(1 << 20, File::create(&path)?);
        for (k, text) in piece {
            w.write_all(&k.to_le_bytes())?;
            w.write_all(&(text.len() as u32).to_le_bytes())?;
            w.write_all(text.as_bytes())?;
        }
        w.flush()?;
        runs.push(path);
        Ok(())
    };
    for k in 0..n {
        input.read_exact(&mut four)?;
        let mut text = vec![0u8; u32::from_le_bytes(four) as usize];
        input.read_exact(&mut text)?;
        held += text.len() + 40;
        piece.push((k as u32, String::from_utf8(text).map_err(bad)?));
        if held >= budget && k + 1 < n {
            piece.sort_by(|a, b| cmp(a, b));
            write_run(&piece, &mut runs)?;
            piece.clear();
            held = 0;
        }
    }
    piece.sort_by(|a, b| cmp(a, b));
    if runs.is_empty() {
        for (k, text) in &piece {
            emit(*k, text)?;
        }
        return Ok(());
    }
    write_run(&piece, &mut runs)?;
    drop(piece);
    // merge: a heap of the next term of each run, smallest on top
    let mut readers: Vec<BufReader<File>> = Vec::new();
    for path in &runs {
        readers.push(BufReader::with_capacity(1 << 18, File::open(path)?));
    }
    let next = |r: &mut BufReader<File>| -> std::io::Result<Option<(u32, String)>> {
        let mut head = [0u8; 8];
        match r.read_exact(&mut head) {
            Ok(()) => {}
            Err(e) if e.kind() == std::io::ErrorKind::UnexpectedEof => return Ok(None),
            Err(e) => return Err(e),
        }
        let mut text = vec![0u8; u32::from_le_bytes(head[4..].try_into().unwrap()) as usize];
        r.read_exact(&mut text)?;
        Ok(Some((u32::from_le_bytes(head[..4].try_into().unwrap()), String::from_utf8(text).map_err(bad)?)))
    };
    let mut heap: Vec<((u32, String), usize)> = Vec::new();
    let less = |heap: &[((u32, String), usize)], i: usize, j: usize| cmp(&heap[i].0, &heap[j].0) == Ordering::Less;
    let up = |heap: &mut Vec<((u32, String), usize)>| {
        let mut i = heap.len() - 1;
        while i > 0 && less(heap, i, (i - 1) / 2) {
            heap.swap(i, (i - 1) / 2);
            i = (i - 1) / 2;
        }
    };
    let down = |heap: &mut Vec<((u32, String), usize)>| {
        let mut i = 0;
        loop {
            let (l, r) = (2 * i + 1, 2 * i + 2);
            let mut m = i;
            if l < heap.len() && less(heap, l, m) {
                m = l;
            }
            if r < heap.len() && less(heap, r, m) {
                m = r;
            }
            if m == i {
                return;
            }
            heap.swap(i, m);
            i = m;
        }
    };
    for (run, r) in readers.iter_mut().enumerate() {
        if let Some(rec) = next(r)? {
            heap.push((rec, run));
            up(&mut heap);
        }
    }
    while !heap.is_empty() {
        let run = heap[0].1;
        emit(heap[0].0.0, &heap[0].0.1)?;
        match next(&mut readers[run])? {
            Some(rec) => heap[0] = (rec, run),
            None => {
                let last = heap.pop().unwrap();
                if heap.is_empty() {
                    break;
                }
                heap[0] = last;
            }
        }
        down(&mut heap);
    }
    Ok(())
}

/// One file of numbers of one width, written as they come.
struct Col {
    w: BufWriter<File>,
    wide: bool,
    n: u64,
}

impl Col {
    fn new(path: PathBuf, wide: bool) -> std::io::Result<Col> {
        Ok(Col { w: BufWriter::with_capacity(1 << 20, File::create(path)?), wide, n: 0 })
    }

    fn put(&mut self, v: u64) -> std::io::Result<()> {
        self.n += 1;
        if self.wide { self.w.write_all(&v.to_le_bytes()) } else { self.w.write_all(&(v as u32).to_le_bytes()) }
    }

    /// Closes the file; the bytes written.
    fn done(mut self) -> std::io::Result<u64> {
        self.w.flush()?;
        Ok(self.n * if self.wide { 8 } else { 4 })
    }
}

/// Writes a table reached through a registry entry (`name`.start, .keys, .offs, .vals) from rows sorted by (entry,
/// key, value), each once; `pick` gives those three of a row. `on_key` is called for each new key with its position.
/// Returns the bytes written and the number of keys.
#[allow(clippy::too_many_arguments)]
fn write_two_level<const N: usize>(rows: impl Iterator<Item = [u64; N]>, entries: usize, out: &Path, name: &str,
                                   id_wide: bool, offs_wide: bool, pick: impl Fn(&[u64; N]) -> (u64, u64, u64),
                                   on_key: &mut dyn FnMut(u64, &[u64; N]) -> std::io::Result<()>) -> std::io::Result<(u64, u64)> {
    let mut start = vec![0u64; entries + 1];
    let mut keys = Col::new(out.join(format!("{name}.keys")), id_wide)?;
    let mut offs = Col::new(out.join(format!("{name}.offs")), offs_wide)?;
    let mut vals = Col::new(out.join(format!("{name}.vals")), id_wide)?;
    let mut last: Option<(u64, u64)> = None;
    for r in rows {
        let (e, k, v) = pick(&r);
        if last != Some((e, k)) {
            on_key(keys.n, &r)?;
            keys.put(k)?;
            offs.put(vals.n)?;
            start[e as usize + 1] += 1;
            last = Some((e, k));
        }
        vals.put(v)?;
    }
    offs.put(vals.n)?;
    for e in 0..entries {
        start[e + 1] += start[e];
    }
    let n_keys = keys.n;
    let bytes = put(&out.join(format!("{name}.start")), start.iter().copied(), n_keys > u32::MAX as u64)?
        + keys.done()? + offs.done()? + vals.done()?;
    Ok((bytes, n_keys))
}

/// Groups sorted rows on their first `k` columns, with column `v` as the value; `skip` key columns are left out of the
/// written keys (a sort column such as the value order of table 3, or the graph when there are no named graphs).
fn group<const N: usize>(rows: &[[u64; N]], k: usize, v: usize, written: &[usize]) -> Grouped {
    let mut g = Grouped { keys: Vec::new(), offs: Vec::new(), vals: Vec::with_capacity(rows.len()), k: written.len() };
    let mut last: Option<&[u64]> = None;
    for r in rows {
        let key = &r[..k];
        let new_key = last != Some(key);
        if new_key {
            g.keys.extend(written.iter().map(|c| r[*c]));
            g.offs.push(g.vals.len() as u64);
            last = Some(key);
        }
        if new_key || *g.vals.last().unwrap() != r[v] {
            g.vals.push(r[v]);
        }
    }
    g.offs.push(g.vals.len() as u64);
    g
}

/// `sort_mb`: the memory, in megabytes, the build may use for sorting triples. More triples than fit are sorted in
/// pieces on disk (in `build-tmp` inside `out`, removed at the end). The registries are held in memory whole.
/// `sources`: the files, read one after the other into the one database. An error in any of them ends the build.
pub fn build(sources: &[Source], out: &Path, prefixes: Vec<String>, load: u32, sort_mb: usize) -> Result<Stats, String> {
    build_after(sources, out, prefixes, load, sort_mb, None)
}

/// As `build`. `after`: a database that the one built here is to be merged into (see merge.rs). Its datatypes come
/// first in this one's list, so both number them alike, and the blank nodes of every file here are marked with a
/// file number that no label of that database has.
pub fn build_after(sources: &[Source], out: &Path, prefixes: Vec<String>, load: u32, sort_mb: usize, after: Option<&Path>)
    -> Result<Stats, String> {
    let io = |e: std::io::Error| e.to_string();
    if sources.is_empty() {
        return Err("no source file was given".to_string());
    }
    let mut stats = Stats {
        lines: 0, quads: 0, repeated: 0, rejected: Vec::new(), role_terms: [0; 4], datatypes: 0, prefixes: 0,
        cross_terms: 0, triples: 0, table_keys: [0; 3], bytes: 0, id_bits: [0; 3], id_bytes: 0, text_grams: 0, seconds: Vec::new(),
        notes: crate::turtle::Notes::default(), files: Vec::new(), merged: false,
    };
    let mut reg = Registries::new(prefixes, load)?;
    stats.prefixes = reg.prefixes.list.len();
    let mut marks_after = None;
    if let Some(a) = after {
        let before = crate::store::Store::open(a)?;
        reg.datatypes = Datatypes::from_names(&before.datatypes.names[1..]);
        marks_after = Some(before.highest_file_mark().max(1));
    }

    // 1. read and register (steps 2 and 3)
    let t = Instant::now();
    let made = !out.exists();
    fs::create_dir_all(out).map_err(io)?;
    let tmp = out.join("build-tmp");
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).map_err(io)?;
    // five sorters share the memory for sorting; a row is some numbers of 8 bytes
    let cap = |numbers: usize| (sort_mb.max(16) << 20) / 5 / (numbers * 8);
    // the text of the terms goes to files as they are registered; in memory a term is its two hashes and its numbers
    reg.spill_to(&tmp).map_err(io)?;
    let mut quads: Sorter<4> = Sorter::new(&tmp, "quads", cap(4)); // s, p, o, g; g = 0 for the default graph
    let mut pushed = 0u64;
    let many = sources.len() > 1;
    // The number each source's blank nodes are marked with (see `scoped`). With a database among the sources the
    // files go on counting where its labels end, so a label of a new file meets none that is there already.
    let databases: Vec<&Source> = sources.iter().filter(|s| s.format == Format::Database).collect();
    if databases.len() > 1 {
        return Err("one database can be a source of a build, not several".to_string());
    }
    let mut next = match (databases.first(), marks_after) {
        (Some(d), _) => crate::store::Store::open(&d.path)?.highest_file_mark().max(1) + 1,
        (None, Some(m)) => m + 1,
        (None, None) => 1,
    };
    let numbers: Vec<u32> = sources.iter().map(|s| {
        if s.format == Format::Database || s.as_is || (!many && marks_after.is_none()) {
            0
        } else {
            next += 1;
            next - 1
        }
    }).collect();
    let read = (|| -> Result<(), String> {
        for (k, source) in sources.iter().enumerate() {
            let started = Instant::now();
            let number = numbers[k];
            // with several files, what is said about one of them begins with its name
            let name = source.path.file_name().map_or_else(|| source.path.display().to_string(), |n| n.to_string_lossy().into_owned());
            let named = |text: String| if many { format!("{name}: {text}") } else { text };
            // an error that ends the build: for a gzip file it is looked up whether damage is the cause
            let fatal = |text: String| named(crate::gzip::explain(&source.path, text));
            let before = pushed;
            if source.format == Format::Database {
                // The statements of a database that exists. A term is made and registered once, when it is first
                // met; after that its place in the old database leads straight to its number here.
                let old = crate::store::Store::open(&source.path).map_err(&named)?;
                let mut known: Vec<Vec<u64>> = (0..4).map(|role| vec![0u64; old.count(role)]).collect();
                let skip: std::collections::HashSet<u64> = source.without.iter().filter_map(|g| old.lookup(GRAPH, g)).collect();
                old.each_quad(&mut |g, s, p, o| {
                    if (g == 0 && source.without_default) || (g != 0 && skip.contains(&g))
                        || (!source.without_statements.is_empty() && source.without_statements.binary_search(&[g, s, p, o]).is_ok()) {
                        return Ok(());
                    }
                    let mut row = [0u64; 4];
                    for (i, (role, id)) in [(SUBJECT, s), (PREDICATE, p), (OBJECT, o), (GRAPH, g)].into_iter().enumerate() {
                        if role == GRAPH && id == 0 {
                            continue;
                        }
                        let at = old.entry_of(role, id);
                        if known[role][at] == 0 {
                            known[role][at] = reg.id(role, &old.term(role, id))?;
                        }
                        row[i] = known[role][at];
                    }
                    quads.push(row).map_err(io)?;
                    pushed += 1;
                    Ok(())
                }).map_err(&named)?;
                stats.files.push(FileStats { lines: 0, statements: pushed - before, rejected: 0, notes: 0,
                                             seconds: started.elapsed().as_secs_f64() });
                continue;
            }
            // a gzip file is read as what it holds
            let file = crate::gzip::open(&source.path).map_err(|e| format!("{}: {e}", source.path.display()))?;
            let mut add = |s: &Term, p: &Term, o: &Term, g: Option<&Term>| -> Result<(), String> {
                let gid = match g.or(source.graph.as_ref()) {
                    Some(g) => reg.id(GRAPH, &scoped(g, number))?,
                    None => 0,
                };
                let sid = reg.id(SUBJECT, &scoped(s, number))?;
                let pid = reg.id(PREDICATE, p)?;
                let oid = reg.id(OBJECT, &scoped(o, number))?;
                quads.push([sid, pid, oid, gid]).map_err(io)?;
                pushed += 1;
                Ok(())
            };
            let mut notes = crate::turtle::Notes::default();
            let (mut lines, mut rejected) = (0u64, 0u64);
            match source.format {
                Format::RdfXml => {
                    lines = crate::rdfxml::read(file, source.base.as_deref(), source.strict, &mut notes, &mut add).map_err(&fatal)?;
                }
                Format::Turtle | Format::Trig => {
                    lines = crate::turtle::read(file, source.format == Format::Trig, source.base.as_deref(), source.strict,
                                                &mut notes, &mut add).map_err(&fatal)?;
                }
                Format::Database => unreachable!(),
                Format::Lines => {
                    let mut reader = BufReader::with_capacity(1 << 20, file);
                    let mut line = String::new();
                    loop {
                        line.clear();
                        if reader.read_line(&mut line).map_err(|e| named(e.to_string()))? == 0 {
                            break;
                        }
                        lines += 1;
                        match parse_line(line.trim_end_matches(['\n', '\r'])) {
                            Ok(None) => {}
                            Ok(Some((s, p, o, g))) => add(&s, &p, &o, g.as_ref())?,
                            Err(e) => {
                                rejected += 1;
                                if stats.rejected.len() < 100 {
                                    stats.rejected.push((lines, named(e)));
                                }
                            }
                        }
                    }
                }
            }
            stats.lines += lines;
            stats.notes.count += notes.count;
            for (line, text) in notes.first {
                if stats.notes.first.len() < crate::turtle::NOTES_KEPT {
                    stats.notes.first.push((line, named(text)));
                }
            }
            stats.files.push(FileStats { lines, statements: pushed - before, rejected, notes: notes.count,
                                         seconds: started.elapsed().as_secs_f64() });
        }
        Ok(())
    })();
    if let Err(e) = read {
        // nothing of a build that ended while reading is left behind
        let _ = fs::remove_dir_all(&tmp);
        if made {
            let _ = fs::remove_dir(out);
        }
        return Err(e);
    }
    stats.seconds.push(("read and register", t.elapsed().as_secs_f64()));

    for r in reg.roles.iter_mut() {
        r.finish_spill().map_err(io)?;
    }

    // 3. cross occurrences (solution 9): the roles each term is used in. A term has the same two hashes in every
    // role, so no text is needed. An entry registered by its text (another term has its first hash) is looked up by
    // that text; what is found is marked on both sides, so such an entry is found from either role.
    let t = Instant::now();
    let named = !reg.roles[GRAPH].is_empty();
    let mut masks: Vec<Vec<u8>> = (0..4).map(|r| vec![0u8; reg.roles[r].len()]).collect();
    for from in 0..4 {
        for to in 0..4 {
            if from == to {
                continue;
            }
            let both = (1u8 << from) | (1u8 << to);
            let found: Vec<(u32, u32)> = reg.roles[from].by_text()
                .filter_map(|(dt, text, k)| reg.roles[to].find(dt, "", text).map(|k2| (k, k2))).collect();
            for (h, c, k) in reg.roles[from].hashes() {
                if let Some(k2) = reg.roles[to].find_hashes(h, c) {
                    masks[from][k as usize] |= both;
                    masks[to][k2 as usize] |= both;
                }
            }
            for (k, k2) in found {
                masks[from][k as usize] |= both;
                masks[to][k2 as usize] |= both;
            }
        }
    }
    // a term in several roles is counted where it comes first
    stats.cross_terms = (0..4).map(|r| masks[r].iter().filter(|m| **m != 0 && m.trailing_zeros() as usize == r).count()).sum();
    stats.seconds.push(("cross table", t.elapsed().as_secs_f64()));

    // 4. the registries, each sorted (step 4) and written in that order: IRIs by their full text (prefix and Data
    // together), other text by Data, numbers by value. `place`: where each entry stands in its role's registry once
    // sorted (datatype by datatype); it is also its rank. For an entry: its number, its prefix, its Data, its role
    // mask. The text index (solution 13) is gathered while the objects pass.
    let t = Instant::now();
    let max_dt = reg.datatypes.names.len() as u64 - 1;
    let max_number = reg.roles.iter().flat_map(|r| r.by_number.iter().map(|v| v.len() as u64)).max().unwrap_or(1);
    // An ID on disk is datatype and number. The prefix is kept once, beside the entry in the registry: it follows
    // from the datatype and number, so the tables do not repeat it.
    let layout = Layout { num_bits: bits_for(max_number), wide: bits_for(max_dt) + bits_for(max_number) > 32 };
    stats.id_bits = [bits_for(max_dt), layout.num_bits, bits_for(reg.prefixes.list.len() as u64)];
    stats.id_bytes = if layout.wide { 8 } else { 4 };
    let mut bytes = 0u64;
    let kinds: Vec<SortKind> = (0..256).map(|d| reg.datatypes.kind(d as u8)).collect();
    let mut place: Vec<Vec<u32>> = (0..4).map(|r| vec![0u32; reg.roles[r].len()]).collect();
    // Each trigram's list is written as it grows: the entries come in rising order, so a list holds the gaps between
    // them as variable-length numbers (7 bits a byte).
    let mut grams_of: std::collections::HashMap<u64, (Vec<u8>, u32), crate::store::Quick> = Default::default();
    let mut text_seconds = 0.0;
    for role in 0..4 {
        let r = &reg.roles[role];
        let name = ROLES[role];
        let n = r.len();
        let ptext = |p: u16| if p == 0 { "" } else { reg.prefixes.list[p as usize - 1].as_str() };
        let cmp = |a: &(u32, String), b: &(u32, String)| -> Ordering {
            let (ka, kb) = (a.0 as usize, b.0 as usize);
            r.dt[ka].cmp(&r.dt[kb]).then_with(|| {
                if r.dt[ka] == DT_IRI {
                    compare_split((ptext(r.prefix[ka]), &a.1), (ptext(r.prefix[kb]), &b.1))
                } else {
                    compare_data(kinds[r.dt[ka] as usize], (&a.1, r.prefix[ka]), (&b.1, r.prefix[kb]))
                }
            })
        };
        let mut number = Col::new(out.join(format!("{name}.number")), max_number > u32::MAX as u64).map_err(io)?;
        let mut prefix = BufWriter::with_capacity(1 << 16, File::create(out.join(format!("{name}.prefix"))).map_err(io)?);
        let mut mask = BufWriter::with_capacity(1 << 16, File::create(out.join(format!("{name}.roles"))).map_err(io)?);
        let mut data = BufWriter::with_capacity(1 << 20, File::create(out.join(format!("{name}.data"))).map_err(io)?);
        // Data, front coded: the registry is in sorted order, so an entry mostly begins like the one before it. In
        // blocks of front_block(role) entries, the first is written whole; each next one as how many bytes it shares
        // with the one before, and the rest. Numbers are variable-length (7 bits a byte). `dataoff` has where each
        // block starts; it is 8 bytes wide when the Data could pass 4 GB.
        let mut doff = Col::new(out.join(format!("{name}.dataoff")), r.text_bytes + 10 * n as u64 > u32::MAX as u64).map_err(io)?;
        let block = front_block(role);
        let (mut i, mut written) = (0usize, 0u64);
        let mut before: Vec<u8> = Vec::new();
        let mut piece: Vec<u8> = Vec::new();
        let place_of = &mut place[role];
        let mask_of = &masks[role];
        let grams_of = &mut grams_of;
        let text_seconds = &mut text_seconds;
        let datatypes = &reg.datatypes;
        let mut emit = |k: u32, text: &str| -> std::io::Result<()> {
            let k = k as usize;
            place_of[k] = i as u32;
            number.put(r.number[k] as u64)?;
            prefix.write_all(&r.prefix[k].to_le_bytes())?;
            mask.write_all(&[mask_of[k]])?;
            let bytes = text.as_bytes();
            piece.clear();
            if i % block == 0 {
                doff.put(written)?;
                varint(&mut piece, bytes.len() as u64);
                piece.extend_from_slice(bytes);
            } else {
                let same = before.iter().zip(bytes).take_while(|(a, b)| a == b).count();
                varint(&mut piece, same as u64);
                varint(&mut piece, (bytes.len() - same) as u64);
                piece.extend_from_slice(&bytes[same..]);
            }
            data.write_all(&piece)?;
            written += piece.len() as u64;
            before.clear();
            before.extend_from_slice(bytes);
            if role == OBJECT && is_text_datatype(&datatypes.names[r.dt[k] as usize]) {
                let t = Instant::now();
                for g in grams(&fold(text)) {
                    let (list, last) = grams_of.entry(g).or_insert_with(|| (Vec::new(), 0));
                    varint(list, (i as u32 - *last) as u64);
                    *last = i as u32;
                }
                *text_seconds += t.elapsed().as_secs_f64();
            }
            i += 1;
            Ok(())
        };
        sorted_terms(&Registries::spill_path(&tmp, role), n, (sort_mb.max(16) << 20) / 2, &tmp, name, &cmp, &mut emit).map_err(io)?;
        doff.put(written).map_err(io)?;
        prefix.flush().map_err(io)?;
        mask.flush().map_err(io)?;
        data.flush().map_err(io)?;
        bytes += written + 3 * n as u64 + number.done().map_err(io)? + doff.done().map_err(io)?;
        let _ = fs::remove_file(Registries::spill_path(&tmp, role));
    }
    stats.seconds.push(("sort and write registries", t.elapsed().as_secs_f64() - text_seconds));
    stats.seconds.push(("text index", text_seconds));

    // 5. the tables (step 5), over the union of all graphs: each triple once, whatever graphs it is in. A query
    // without GRAPH reads these. A table is reached through a registry entry, so the first column is not stored:
    //   table 2: subject entry -> its predicates; (subject, predicate) -> objects
    //   table 3: predicate entry -> its objects in value order; (predicate, object) -> subjects
    //   table 4: object entry -> its predicates, each with the place of that (predicate, object) in table 3
    //   table 1: predicate entry -> subjects (kept as gaps; the engine reads only how many there are)
    // The quads come sorted from their sorter. Each table's rows go to a sorter of their own and are written to the
    // table's files as they are merged, so no table is held in memory.
    let t = Instant::now();
    // the entry of an ID as registered, and its place in the sorted registry
    let old = |role: usize, id: u64| -> usize { reg.roles[role].entry_of(id) };
    let entry = |role: usize, id: u64| -> u64 { place[role][old(role, id)] as u64 };
    // The ID written into the tables is the datatype and the term's rank among the terms of that datatype in the
    // sorted registry (from 1), not the number it got when it was first seen. So a list of IDs in rising order is in
    // the registry's order, which is the order of the tables: a join reads forward through them. The first-seen
    // number stays in the registry, as a column of its own.
    let first_of: Vec<Vec<u64>> = (0..4).map(|role| {
        let mut at = vec![0u64; 257];
        for dt in 0..256 {
            at[dt + 1] = at[dt] + reg.roles[role].by_number[dt].len() as u64;
        }
        at
    }).collect();
    let ranked = |role: usize, k: usize| -> u64 {
        let dt = reg.roles[role].dt[k] as u64;
        (dt << layout.num_bits) | (place[role][k] as u64 - first_of[role][dt as usize] + 1)
    };
    let table_id = |role: usize, id: u64| -> u64 { if id == 0 { 0 } else { ranked(role, old(role, id)) } };
    let order_key = |id: u64| entry(OBJECT, id); // the place in the sorted registry: datatype, then value
    // Lists [(graph, count)] of every entry; without named graphs a List is one pair, so a count is kept
    let mut counts: Vec<Vec<u32>> = (0..4).map(|r| if named { Vec::new() } else { vec![0u32; reg.roles[r].len()] }).collect();
    let mut term_lists: Vec<Vec<Vec<(u32, u32)>>> =
        (0..4).map(|r| if named { vec![Vec::new(); reg.roles[r].len()] } else { Vec::new() }).collect();
    let graph_no = |g: u64| if g == 0 { 0u32 } else { unpack(g).1 as u32 };
    let mut s2: Sorter<3> = Sorter::new(&tmp, "t2", cap(3));
    let mut s3: Sorter<4> = Sorter::new(&tmp, "t3", cap(4));
    let mut s1: Sorter<2> = Sorter::new(&tmp, "t1", cap(2));
    let mut sg: Sorter<4> = Sorter::new(&tmp, "tg", cap(4));
    let mut small: Vec<[u64; 4]> = Vec::new(); // the quads themselves, kept only for the summary of tiny data
    let mut last: Option<[u64; 3]> = None;
    for q in quads.finish().map_err(io)? {
        stats.quads += 1;
        if small.len() <= 1000 {
            small.push(q);
        }
        let gn = graph_no(q[3]);
        for (role, id) in [(SUBJECT, q[0]), (PREDICATE, q[1]), (OBJECT, q[2]), (GRAPH, q[3])] {
            if id != 0 {
                let k = old(role, id);
                if named { bump(&mut term_lists[role][k], gn) } else { counts[role][k] += 1 }
            }
        }
        let (sd, pd, od) = (table_id(SUBJECT, q[0]), table_id(PREDICATE, q[1]), table_id(OBJECT, q[2]));
        if named {
            sg.push([table_id(GRAPH, q[3]), sd, pd, od]).map_err(io)?;
        }
        // quads are sorted by subject, predicate, object, graph: the same triple in several graphs is in a row
        if last != Some([q[0], q[1], q[2]]) {
            last = Some([q[0], q[1], q[2]]);
            stats.triples += 1;
            let (ps, po) = (entry(PREDICATE, q[1]), entry(OBJECT, q[2]));
            s2.push([entry(SUBJECT, q[0]), pd, od]).map_err(io)?;
            s3.push([ps, po, od, sd]).map_err(io)?;
            s1.push([ps, sd]).map_err(io)?;
        }
    }
    stats.repeated = pushed - stats.quads;
    let offs_wide = stats.triples > u32::MAX as u64;
    let (ns, np, no) = (reg.roles[SUBJECT].len(), reg.roles[PREDICATE].len(), reg.roles[OBJECT].len());
    let (b2, keys2) = write_two_level(s2.finish().map_err(io)?, ns, out, "table2", layout.wide, offs_wide,
                                      |r| (r[0], r[1], r[2]), &mut |_, _| Ok(())).map_err(io)?;
    // table 4 is made from the keys of table 3 (each is one predicate and object), with the position of each
    let pdisk: Vec<u64> = {
        let mut at = vec![0u64; np];
        for (k, p) in place[PREDICATE].iter().enumerate() {
            at[*p as usize] = ranked(PREDICATE, k);
        }
        at
    };
    let mut s4: Sorter<3> = Sorter::new(&tmp, "t4", cap(3));
    let (b3, keys3) = write_two_level(s3.finish().map_err(io)?, np, out, "table3", layout.wide, offs_wide,
                                      |r| (r[0], r[2], r[3]), &mut |i, r| s4.push([r[1], pdisk[r[0] as usize], i])).map_err(io)?;
    bytes += b2 + b3;
    {
        let mut start = vec![0u64; no + 1];
        let mut vals = Col::new(out.join("table4.vals"), layout.wide).map_err(io)?;
        let mut at = Col::new(out.join("table4.at"), keys3 > u32::MAX as u64).map_err(io)?;
        for r in s4.finish().map_err(io)? {
            start[r[0] as usize + 1] += 1;
            vals.put(r[1]).map_err(io)?;
            at.put(r[2]).map_err(io)?;
        }
        for k in 0..no {
            start[k + 1] += start[k];
        }
        bytes += put(&out.join("table4.start"), start.iter().copied(), keys3 > u32::MAX as u64).map_err(io)?
            + vals.done().map_err(io)? + at.done().map_err(io)?;
    }
    {
        // table 1: for each predicate entry, its subjects as gaps between their IDs (as written on disk), 7 bits a byte
        let mut counts1 = vec![0u64; np];
        let mut start = vec![0u64; np + 1];
        let mut w = BufWriter::with_capacity(1 << 20, File::create(out.join("table1.vals")).map_err(io)?);
        let (mut written, mut cur, mut before) = (0u64, 0usize, 0u64);
        let mut gap: Vec<u8> = Vec::new();
        for r in s1.finish().map_err(io)? {
            let k = r[0] as usize;
            if k != cur {
                for x in start.iter_mut().take(k + 1).skip(cur + 1) {
                    *x = written;
                }
                cur = k;
                before = 0;
            }
            gap.clear();
            varint(&mut gap, r[1] - before);
            before = r[1];
            w.write_all(&gap).map_err(io)?;
            written += gap.len() as u64;
            counts1[k] += 1;
        }
        for x in start.iter_mut().skip(cur + 1) {
            *x = written;
        }
        w.flush().map_err(io)?;
        bytes += written
            + put(&out.join("table1.start"), start.iter().copied(), written > u32::MAX as u64).map_err(io)?
            + put(&out.join("table1.counts"), counts1.iter().copied(), stats.triples > u32::MAX as u64).map_err(io)?;
    }
    if named {
        // With named graphs: which graph holds what, as graph, subject, predicate -> objects. Nothing reads it yet
        // (GRAPH is not supported); it keeps what the union tables leave out.
        let mut keys = Col::new(out.join("tableg.keys"), layout.wide).map_err(io)?;
        let mut offs = Col::new(out.join("tableg.offs"), stats.quads > u32::MAX as u64).map_err(io)?;
        let mut vals = Col::new(out.join("tableg.vals"), layout.wide).map_err(io)?;
        let mut last: Option<[u64; 3]> = None;
        for r in sg.finish().map_err(io)? {
            if last != Some([r[0], r[1], r[2]]) {
                last = Some([r[0], r[1], r[2]]);
                for v in &r[..3] {
                    keys.put(*v).map_err(io)?;
                }
                offs.put(vals.n).map_err(io)?;
            }
            vals.put(r[3]).map_err(io)?;
        }
        offs.put(vals.n).map_err(io)?;
        bytes += keys.done().map_err(io)? + offs.done().map_err(io)? + vals.done().map_err(io)?;
    }
    stats.table_keys = [np, keys2 as usize, keys3 as usize];
    stats.seconds.push(("tables", t.elapsed().as_secs_f64()));

    // 6. what is left: the text index files, the cross table, the Lists, and the way from a number to its place
    let t = Instant::now();
    {
        let mut text_keys: Vec<u64> = grams_of.keys().copied().collect();
        text_keys.sort_unstable();
        let total: u64 = grams_of.values().map(|v| v.0.len() as u64).sum();
        let mut offs = Col::new(out.join("text.offs"), total > u32::MAX as u64).map_err(io)?;
        let mut post = BufWriter::with_capacity(1 << 20, File::create(out.join("text.post")).map_err(io)?);
        let mut written = 0u64;
        for g in &text_keys {
            offs.put(written).map_err(io)?;
            post.write_all(&grams_of[g].0).map_err(io)?;
            written += grams_of[g].0.len() as u64;
        }
        offs.put(written).map_err(io)?;
        post.flush().map_err(io)?;
        bytes += written + offs.done().map_err(io)? + put(&out.join("text.keys"), text_keys.iter().copied(), true).map_err(io)?;
        stats.text_grams = text_keys.len();
    }
    drop(grams_of);
    // Cross table (solution 9), one file for each pair of roles that share a term: for a term of the first role,
    // its ID in the second. Read in place, nothing is loaded. When at least one entry in eight of the first role is
    // also in the second: one number for every entry of the first role (0: not there), found in one step. Else: the
    // (entry, ID) pairs in entry order, found by binary search.
    for from in 0..4 {
        for to in 0..4 {
            let shared = masks[from].iter().filter(|m| **m & (1 << to) != 0).count();
            if from == to || shared == 0 {
                continue;
            }
            let (rf, rt) = (&reg.roles[from], &reg.roles[to]);
            let mut pairs: Sorter<2> = Sorter::new(&tmp, "cross", cap(2));
            let mut add = |k: u32, k2: u32| pairs.push([place[from][k as usize] as u64, ranked(to, k2 as usize)]);
            for (h, c, k) in rf.hashes() {
                if let Some(k2) = rt.find_hashes(h, c) {
                    add(k, k2).map_err(io)?;
                }
            }
            for (dt, text, k) in rf.by_text() {
                if let Some(k2) = rt.find(dt, "", text) {
                    add(k, k2).map_err(io)?;
                }
            }
            for (dt, text, k2) in rt.by_text() {
                if let Some(k) = rf.find(dt, "", text) {
                    add(k, k2).map_err(io)?;
                }
            }
            let n = rf.len();
            let name = format!("cross.{}{}", &ROLES[from][..1], &ROLES[to][..1]);
            if shared * 8 >= n {
                let mut dense = Col::new(out.join(format!("{name}.dense")), layout.wide).map_err(io)?;
                let mut next = 0u64;
                for [p, id] in pairs.finish().map_err(io)? {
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
                bytes += dense.done().map_err(io)?;
            } else {
                let mut sparse = Col::new(out.join(format!("{name}.pairs")), true).map_err(io)?;
                for [p, id] in pairs.finish().map_err(io)? {
                    sparse.put(p).map_err(io)?;
                    sparse.put(id).map_err(io)?;
                }
                bytes += sparse.done().map_err(io)?;
            }
        }
    }
    for role in 0..4 {
        let r = &reg.roles[role];
        let name = ROLES[role];
        let n = r.len();
        if named {
            // the Lists, in the registry's order
            let mut at = vec![0u32; n];
            for (k, p) in place[role].iter().enumerate() {
                at[*p as usize] = k as u32;
            }
            let mut lists = Col::new(out.join(format!("{name}.lists")), false).map_err(io)?;
            let total: u64 = term_lists[role].iter().map(|l| l.len() as u64).sum();
            let mut off = Col::new(out.join(format!("{name}.listoff")), total > u32::MAX as u64).map_err(io)?;
            for k in &at {
                off.put(lists.n / 2).map_err(io)?;
                for (g, c) in &term_lists[role][*k as usize] {
                    lists.put(*g as u64).map_err(io)?;
                    lists.put(*c as u64).map_err(io)?;
                }
            }
            off.put(lists.n / 2).map_err(io)?;
            bytes += lists.done().map_err(io)? + off.done().map_err(io)?;
        } else {
            // without named graphs every List is one pair (default graph, count): the count alone is kept
            let mut by_place = vec![0u32; n];
            for (k, p) in place[role].iter().enumerate() {
                by_place[*p as usize] = counts[role][k];
            }
            bytes += put(&out.join(format!("{name}.counts")), by_place.iter().map(|c| *c as u64), false).map_err(io)?;
        }
        // where each datatype starts in the registry (257 numbers): an ID is a datatype and a rank inside it, so its
        // entry is found by adding, without reading anything
        let bynum_off = &first_of[role];
        bytes += put(&out.join(format!("{name}.bynumoff")), bynum_off.iter().copied(), true).map_err(io)?;
    }
    let dts = reg.datatypes.names[1..].join("\n");
    fs::write(out.join("datatypes.txt"), &dts).map_err(io)?;
    fs::write(out.join("prefixes.txt"), reg.prefixes.list.join("\n")).map_err(io)?;
    bytes += (dts.len() + reg.prefixes.list.iter().map(|p| p.len() + 1).sum::<usize>()) as u64;
    stats.role_terms = [reg.roles[0].len(), reg.roles[1].len(), reg.roles[2].len(), reg.roles[3].len()];
    stats.datatypes = reg.datatypes.names.len() - 1;
    stats.bytes = bytes;
    if stats.quads <= 1000 {
        // the summary shows the tables with their graph column, as the design note draws them
        let quads = small;
        let mut r: Vec<[u64; 3]> = quads.iter().map(|q| [q[3], q[1], q[0]]).collect();
        r.sort_unstable();
        let t1 = group(&r, 2, 2, if named { &[0, 1] } else { &[1] });
        let mut r: Vec<[u64; 4]> = quads.iter().map(|q| [q[3], q[0], q[1], q[2]]).collect();
        r.sort_unstable();
        let t2 = group(&r, 3, 3, if named { &[0, 1, 2] } else { &[1, 2] });
        let mut r: Vec<[u64; 5]> = quads.iter().map(|q| [q[3], q[1], order_key(q[2]), q[2], q[0]]).collect();
        r.sort_unstable();
        let t3 = group(&r, 4, 4, if named { &[0, 1, 3] } else { &[1, 3] });
        let shown: Vec<Vec<Vec<(u32, u32)>>> = (0..4).map(|role| (0..reg.roles[role].len()).map(|k| {
            if named { term_lists[role][k].clone() } else { vec![(0, counts[role][k])] }
        }).collect()).collect();
        // the registries' sorted order, and the cross rows (a term's ID in each role it is in), as the note draws them
        let sorted: Vec<Vec<u32>> = (0..4).map(|role| {
            let mut at = vec![0u32; reg.roles[role].len()];
            for (k, p) in place[role].iter().enumerate() {
                at[*p as usize] = k as u32;
            }
            at
        }).collect();
        let mut cross: Vec<[u64; 4]> = Vec::new();
        for role in 0..4 {
            for k in 0..reg.roles[role].len() {
                let m = masks[role][k];
                if m == 0 || m.trailing_zeros() as usize != role {
                    continue;
                }
                let r = &reg.roles[role];
                let ptext = if r.prefix[k] == 0 { "" } else { reg.prefixes.list[r.prefix[k] as usize - 1].as_str() };
                let mut row = [0u64; 4];
                for (other, cell) in row.iter_mut().enumerate() {
                    if let Some(k2) = reg.roles[other].find(r.dt[k], ptext, &r.texts[k]) {
                        *cell = reg.roles[other].id_at(k2 as usize);
                    }
                }
                cross.push(row);
            }
        }
        cross.sort_unstable_by_key(|r| (r[OBJECT], r[SUBJECT]));
        let text = summary(&reg, &sorted, &cross, &quads, named, &t1, &t2, &t3, &shown);
        fs::write(out.join("summary.txt"), text).map_err(io)?;
    }
    let meta = format!(
        "{{\"format\": \"trigraph-0.2.9\", \"front_graph\": {}, \"front_subject\": {}, \"front_predicate\": {}, \"front_object\": {}, \"triples\": {}, \"id_bits\": {{\"datatype\": {}, \"number\": {}, \"prefix\": {}}}, \
         \"id_bytes\": {}, \"named_graphs\": {}, \"quads\": {}, \"graphs\": {}, \"subjects\": {}, \"predicates\": {}, \
         \"objects\": {}, \"datatypes\": {}, \"prefixes\": {}, \"cross_terms\": {}, \"load\": {}}}\n",
        front_block(GRAPH), front_block(SUBJECT), front_block(PREDICATE), front_block(OBJECT), stats.triples, stats.id_bits[0], stats.id_bits[1], stats.id_bits[2], stats.id_bytes, named, stats.quads,
        stats.role_terms[0], stats.role_terms[1], stats.role_terms[2], stats.role_terms[3], stats.datatypes,
        stats.prefixes, stats.cross_terms, load);
    fs::write(out.join("meta.json"), meta).map_err(io)?;
    let _ = fs::remove_dir_all(&tmp);
    stats.seconds.push(("write", t.elapsed().as_secs_f64()));
    // 7. statistics for the planner, read off the finished tables: the join sizes of pairs of predicates
    let t = Instant::now();
    let built = crate::store::Store::open(out)?;
    stats.bytes += built.write_pair_counts(out)?;
    stats.seconds.push(("pair counts", t.elapsed().as_secs_f64()));
    Ok(stats)
}

fn bump(list: &mut Vec<(u32, u32)>, graph: u32) {
    match list.iter_mut().find(|(g, _)| *g == graph) {
        Some((_, c)) => *c += 1,
        None => {
            list.push((graph, 1));
            list.sort_unstable();
        }
    }
}

#[allow(clippy::too_many_arguments)]
#[allow(clippy::too_many_arguments)]
fn summary(reg: &Registries, sorted: &[Vec<u32>], cross: &[[u64; 4]], quads: &[[u64; 4]], named: bool,
           t1: &Grouped, t2: &Grouped, t3: &Grouped, lists: &[Vec<Vec<(u32, u32)>>]) -> String {
    let mut s = String::new();
    s.push_str("Datatype registry\n");
    for (k, n) in reg.datatypes.names.iter().enumerate().skip(1) {
        s.push_str(&format!("  {k}  {n}\n"));
    }
    s.push_str("Prefix registry\n");
    for (k, p) in reg.prefixes.list.iter().enumerate() {
        s.push_str(&format!("  {}  {}\n", k + 1, p));
    }
    for role in 0..4 {
        let r = &reg.roles[role];
        s.push_str(&format!("{} registry (default order): ID  Data  List\n", ROLES[role]));
        for k in 0..r.len() {
            let list: Vec<String> = lists[role][k].iter().map(|(g, c)| format!("{g}({c})")).collect();
            s.push_str(&format!("  {}  {}  [{}]\n", reg.show(role, r.id_at(k)), r.texts[k], list.join(", ")));
        }
        s.push_str(&format!("{} registry (sorted by Data): ID  Data\n", ROLES[role]));
        for k in &sorted[role] {
            s.push_str(&format!("  {}  {}\n", reg.show(role, r.id_at(*k as usize)), r.texts[*k as usize]));
        }
    }
    s.push_str("Quads as IDs (subject, predicate, object, graph)\n");
    for q in quads {
        s.push_str(&format!("  {}  {}  {}  {}\n", reg.show(SUBJECT, q[0]), reg.show(PREDICATE, q[1]),
                            reg.show(OBJECT, q[2]), reg.show(GRAPH, q[3])));
    }
    let g = if named { vec![GRAPH] } else { vec![] };
    let tables: [(&str, &Grouped, Vec<usize>, usize); 3] = [
        ("Table 1: graph, predicate -> [subjects]", t1, [g.clone(), vec![PREDICATE]].concat(), SUBJECT),
        ("Table 2: graph, subject, predicate -> [objects]", t2, [g.clone(), vec![SUBJECT, PREDICATE]].concat(), OBJECT),
        ("Table 3: graph, predicate, object -> [subjects], objects in value order", t3,
         [g.clone(), vec![PREDICATE, OBJECT]].concat(), SUBJECT),
    ];
    for (title, t, key_roles, val_role) in tables {
        s.push_str(title);
        s.push('\n');
        for i in 0..t.offs.len() - 1 {
            let key: Vec<String> = (0..t.k).map(|j| reg.show(key_roles[j], t.keys[i * t.k + j])).collect();
            let vals: Vec<String> = t.vals[t.offs[i] as usize..t.offs[i + 1] as usize].iter()
                .map(|v| reg.show(val_role, *v)).collect();
            s.push_str(&format!("  {}: [{}]\n", key.join("  "), vals.join(", ")));
        }
    }
    s.push_str("Cross table (graph, subject, predicate, object; - where absent)\n");
    for r in cross {
        let cells: Vec<String> = (0..4).map(|k| if r[k] == 0 { "-".into() } else { reg.show(k, r[k]) }).collect();
        let role = (0..4).find(|k| r[*k] != 0).unwrap();
        let k = reg.roles[role].entry_of(r[role]);
        s.push_str(&format!("  {}   {}\n", cells.join("  "), reg.full(role, k)));
    }
    s
}
