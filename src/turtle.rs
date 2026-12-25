// Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later
//! A reader for Turtle and TriG (RDF 1.1), written for this engine: no other library is used.
//!
//! The file is read in pieces through one open file, from start to end, and each statement is given to `emit` as it
//! is read. What is held in memory is the piece being read and the prefixes, so a file larger than memory can be
//! read. A syntax error ends the reading with the line and column: a Turtle file cannot be read on past an error,
//! because the reader no longer knows where a statement begins.
//!
//! Relative IRIs are resolved against the base as RFC 3986 section 5.2 says. An IRI that is written in full is kept
//! as it is written. Blank nodes written as [ ] or made for a list ( ) are named genid1, genid2 and so on; a label
//! of the file that begins with "genid" gets "genid_" in its place, so the two never meet.
//!
//! An IRI in < > that holds a character an IRI may not hold (a blank, " { } | ^ ` or a backslash by its escape) is
//! kept as it is written and noted, because real files have them; with `strict` it is an error, as the grammar
//! says. A line end, a tab or < inside < >, and a control character, < or > by an escape, are always errors: so
//! an IRI that lacks its > is found at the end of its line.
//!
//! Not read: RDF 1.2 (triple terms, VERSION, text direction).

use std::collections::HashMap;
use std::io::Read;

use crate::term::{Term, XSD};

const RDF: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#";
/// How much of the file is asked for at a time.
const CHUNK: usize = 1 << 20;
/// How deep [ ] and ( ) may be nested. Each level uses the stack; real data stays far below this.
const DEPTH: u32 = 128;
/// What `emit` returns to end the reading early without an error.
pub const STOP: &str = "\u{0}stop";

pub type Emit<'e> = &'e mut dyn FnMut(&Term, &Term, &Term, Option<&Term>) -> Result<(), String>;

/// What a reader kept although the standard does not allow it: how many, and the first of them with their lines.
#[derive(Default)]
pub struct Notes {
    pub count: u64,
    pub first: Vec<(u64, String)>,
}

/// How many notes are kept with their text.
pub const NOTES_KEPT: usize = 100;

/// A character of an IRI that the standard does not allow, and whether no reader here takes it: a control
/// character, < or >. The others (blank " { } | ^ ` \) are kept and noted unless the reading is strict.
pub fn iri_fault(iri: &str) -> Option<(char, bool)> {
    let fatal = |c: char| c < ' ' || c == '<' || c == '>';
    iri.chars().find(|c| fatal(*c)).map(|c| (c, true)).or_else(|| iri.chars().find(|c| bad_in_iri(*c)).map(|c| (c, false)))
}

pub(crate) fn fault_text(iri: &str, c: char) -> String {
    let name = if c == ' ' { "a blank".to_string() } else { format!("the character {c}") };
    format!("the IRI <{iri}> holds {name}, which an IRI may not hold; it is kept as it is written")
}

/// Reads a Turtle document (a TriG document when `trig`) and gives each statement to `emit` as subject, predicate,
/// object and graph (None: the default graph). `base`: the IRI that relative IRIs are resolved against until the
/// document names its own. `strict`: an IRI with a character the grammar does not allow is an error; otherwise it
/// is kept and counted in `notes`. Returns the number of lines read.
pub fn read<R: Read>(src: R, trig: bool, base: Option<&str>, strict: bool, notes: &mut Notes, emit: Emit)
    -> Result<u64, String> {
    let mut r = Reader {
        src, buf: Vec::new(), i: 0, eof: false, failed: None, lines: 0, col: 0, last: b'\n', trig, strict, notes,
        base: base.map(|b| Base::new(b.to_string())), ns: HashMap::new(), anon: 0, depth: 0, graph: None, emit,
        rdf_type: Term::Iri(format!("{RDF}type")), first: Term::Iri(format!("{RDF}first")),
        rest: Term::Iri(format!("{RDF}rest")), nil: Term::Iri(format!("{RDF}nil")),
    };
    let done = r.doc();
    if let Some(e) = r.failed.take() {
        return Err(format!("reading the file: {e}"));
    }
    match done {
        Err(e) if e == STOP => {}
        Err(e) => return Err(e),
        Ok(()) => {}
    }
    r.i = r.buf.len();
    r.compact();
    Ok(r.lines + (r.last != b'\n') as u64)
}

/// The base IRI, cut into its parts once.
pub(crate) struct Base {
    text: String,
    scheme_end: usize, // after the ':'
    auth_end: usize,   // after the authority; scheme_end when there is none
    has_auth: bool,
    path_end: usize,
    query_end: usize,
}

impl Base {
    pub(crate) fn new(text: String) -> Base {
        let scheme_end = if has_scheme(&text) { text.find(':').unwrap() + 1 } else { 0 };
        let rest = &text[scheme_end..];
        let (has_auth, auth_end) = match rest.strip_prefix("//") {
            Some(a) => (true, scheme_end + 2 + a.find(['/', '?', '#']).unwrap_or(a.len())),
            None => (false, scheme_end),
        };
        let path_end = text[auth_end..].find(['?', '#']).map_or(text.len(), |k| k + auth_end);
        let query_end = text[path_end..].find('#').map_or(text.len(), |k| k + path_end);
        Base { text, scheme_end, auth_end, has_auth, path_end, query_end }
    }

    /// RFC 3986 section 5.2.2, for a reference without a scheme.
    pub(crate) fn resolve(&self, r: &str) -> String {
        let t = &self.text;
        if r.is_empty() {
            return t[..self.query_end].to_string();
        }
        let b = r.as_bytes()[0];
        if b == b'#' {
            return format!("{}{}", &t[..self.query_end], r);
        }
        if b == b'?' {
            return format!("{}{}", &t[..self.path_end], r);
        }
        let (path, tail) = r.split_at(r.find(['?', '#']).unwrap_or(r.len()));
        if let Some(a) = path.strip_prefix("//") {
            let cut = a.find('/').map_or(path.len(), |k| k + 2);
            return format!("{}{}{}{}", &t[..self.scheme_end], &path[..cut], remove_dots(&path[cut..]), tail);
        }
        if b == b'/' {
            return format!("{}{}{}", &t[..self.auth_end], remove_dots(path), tail);
        }
        let bpath = &t[self.auth_end..self.path_end];
        let merged = if self.has_auth && bpath.is_empty() {
            format!("/{path}")
        } else {
            match bpath.rfind('/') {
                Some(k) => format!("{}{}", &bpath[..=k], path),
                None => path.to_string(),
            }
        };
        format!("{}{}{}", &t[..self.auth_end], remove_dots(&merged), tail)
    }
}

/// True when the text begins with a scheme and a colon (RFC 3986: a letter, then letters, digits, + - .).
pub fn has_scheme(s: &str) -> bool {
    let b = s.as_bytes();
    if b.is_empty() || !b[0].is_ascii_alphabetic() {
        return false;
    }
    for c in &b[1..] {
        match c {
            b':' => return true,
            c if c.is_ascii_alphanumeric() || matches!(c, b'+' | b'-' | b'.') => {}
            _ => return false,
        }
    }
    false
}

/// RFC 3986 section 5.2.4.
fn remove_dots(path: &str) -> String {
    if !path.contains("./") && !path.ends_with('.') {
        return path.to_string();
    }
    fn pop(out: &mut String) {
        let k = out.rfind('/').unwrap_or(0);
        out.truncate(k);
    }
    let mut out = String::with_capacity(path.len());
    let mut input = path;
    while !input.is_empty() {
        if let Some(r) = input.strip_prefix("../") {
            input = r;
        } else if let Some(r) = input.strip_prefix("./") {
            input = r;
        } else if input.starts_with("/./") {
            input = &input[2..];
        } else if input == "/." {
            input = "/";
        } else if input.starts_with("/../") {
            input = &input[3..];
            pop(&mut out);
        } else if input == "/.." {
            input = "/";
            pop(&mut out);
        } else if input == "." || input == ".." {
            input = "";
        } else {
            let from = input.starts_with('/') as usize;
            let end = input[from..].find('/').map_or(input.len(), |k| k + from);
            out.push_str(&input[..end]);
            input = &input[end..];
        }
    }
    out
}

fn pn_base(c: char) -> bool {
    c.is_ascii_alphabetic()
        || (c as u32 >= 0xC0
            && matches!(c, '\u{C0}'..='\u{D6}' | '\u{D8}'..='\u{F6}' | '\u{F8}'..='\u{2FF}' | '\u{370}'..='\u{37D}'
                | '\u{37F}'..='\u{1FFF}' | '\u{200C}'..='\u{200D}' | '\u{2070}'..='\u{218F}' | '\u{2C00}'..='\u{2FEF}'
                | '\u{3001}'..='\u{D7FF}' | '\u{F900}'..='\u{FDCF}' | '\u{FDF0}'..='\u{FFFD}' | '\u{10000}'..='\u{EFFFF}'))
}

pub(crate) fn pn_u(c: char) -> bool {
    c == '_' || pn_base(c)
}

pub(crate) fn pn_chars(c: char) -> bool {
    pn_u(c) || c == '-' || c.is_ascii_digit() || matches!(c, '\u{B7}' | '\u{300}'..='\u{36F}' | '\u{203F}'..='\u{2040}')
}

/// The characters an IRI may not hold, written out or as an escape.
fn bad_in_iri(c: char) -> bool {
    c <= ' ' || matches!(c, '<' | '>' | '"' | '{' | '}' | '|' | '^' | '`' | '\\')
}

/// A prefixed name, or a word with no colon after it (a, true, false, PREFIX, BASE, GRAPH), as where it stands.
enum Name {
    Iri(String),
    Word(usize, usize),
}

struct Reader<'e, R: Read> {
    src: R,
    /// The part of the file being read. Bytes before `i` are done with; `compact` drops them between two tokens.
    buf: Vec<u8>,
    i: usize,
    eof: bool,
    failed: Option<String>,
    /// Line ends in the bytes dropped so far, and the bytes dropped since the last of them.
    lines: u64,
    col: u64,
    last: u8,
    trig: bool,
    strict: bool,
    notes: &'e mut Notes,
    base: Option<Base>,
    ns: HashMap<String, String>,
    anon: u64,
    depth: u32,
    graph: Option<Term>,
    emit: Emit<'e>,
    rdf_type: Term,
    first: Term,
    rest: Term,
    nil: Term,
}

impl<R: Read> Reader<'_, R> {
    // ---- the bytes ----

    #[inline]
    fn at(&mut self, j: usize) -> Option<u8> {
        if j < self.buf.len() {
            return Some(self.buf[j]);
        }
        self.more(j)
    }

    #[cold]
    fn more(&mut self, j: usize) -> Option<u8> {
        while j >= self.buf.len() {
            if self.eof {
                return None;
            }
            let old = self.buf.len();
            self.buf.resize(old + CHUNK, 0);
            let got = self.src.read(&mut self.buf[old..]);
            self.buf.truncate(old + *got.as_ref().unwrap_or(&0));
            match got {
                Ok(0) => self.eof = true,
                Ok(_) => {}
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
                Err(e) => {
                    self.eof = true;
                    self.failed = Some(e.to_string());
                }
            }
        }
        Some(self.buf[j])
    }

    #[inline]
    fn peek(&mut self) -> Option<u8> {
        self.at(self.i)
    }

    /// The character at `j` and its length in bytes.
    fn ch(&mut self, j: usize) -> Result<Option<(char, usize)>, String> {
        let b = match self.at(j) {
            Some(b) => b,
            None => return Ok(None),
        };
        if b < 0x80 {
            return Ok(Some((b as char, 1)));
        }
        let n = if b >= 0xf0 { 4 } else if b >= 0xe0 { 3 } else { 2 };
        self.at(j + n - 1);
        let end = (j + n).min(self.buf.len());
        match std::str::from_utf8(&self.buf[j..end]) {
            Ok(s) => Ok(s.chars().next().map(|c| (c, n))),
            Err(_) => Err(self.fail(j, "the text is not UTF-8")),
        }
    }

    fn utf8(&self, a: usize, b: usize) -> Result<&str, String> {
        std::str::from_utf8(&self.buf[a..b]).map_err(|_| self.fail(a, "the text is not UTF-8"))
    }

    fn starts(&mut self, word: &[u8]) -> bool {
        (0..word.len()).all(|k| self.at(self.i + k) == Some(word[k]))
    }

    /// Drops the bytes that are done with. Called only between two tokens, where no position is being held.
    fn compact(&mut self) {
        let gone = &self.buf[..self.i];
        if let Some(b) = gone.last() {
            self.last = *b;
        }
        match gone.iter().rposition(|b| *b == b'\n') {
            Some(k) => {
                self.lines += gone.iter().filter(|b| **b == b'\n').count() as u64;
                self.col = (self.i - k - 1) as u64;
            }
            None => self.col += self.i as u64,
        }
        self.buf.drain(..self.i);
        self.i = 0;
    }

    fn fail(&self, j: usize, what: &str) -> String {
        let seen = &self.buf[..j.min(self.buf.len())];
        let line = self.lines + seen.iter().filter(|b| **b == b'\n').count() as u64 + 1;
        let col = match seen.iter().rposition(|b| *b == b'\n') {
            Some(k) => (j - k) as u64,
            None => self.col + j as u64 + 1,
        };
        format!("{}, line {}, column {}: {}", if self.trig { "TriG" } else { "Turtle" }, line, col, what)
    }

    fn err<T>(&self, what: &str) -> Result<T, String> {
        Err(self.fail(self.i, what))
    }

    /// White space and comments.
    fn skip(&mut self) {
        if self.i >= CHUNK {
            self.compact();
        }
        loop {
            match self.peek() {
                Some(b' ' | b'\t' | b'\n' | b'\r') => self.i += 1,
                Some(b'#') => {
                    while let Some(c) = self.peek() {
                        if c == b'\n' || c == b'\r' {
                            break;
                        }
                        self.i += 1;
                    }
                }
                _ => return,
            }
        }
    }

    fn expect(&mut self, c: u8, what: &str) -> Result<(), String> {
        if self.peek() == Some(c) {
            self.i += 1;
            Ok(())
        } else {
            self.err(what)
        }
    }

    // ---- the document ----

    fn doc(&mut self) -> Result<(), String> {
        if self.starts(b"\xEF\xBB\xBF") {
            self.i = 3;
        }
        loop {
            self.skip();
            if self.peek().is_none() {
                return Ok(());
            }
            self.statement()?;
        }
    }

    fn statement(&mut self) -> Result<(), String> {
        match self.peek() {
            Some(b'@') => {
                let (n, prefix) = if self.starts(b"@prefix") {
                    (7, true)
                } else if self.starts(b"@base") {
                    (5, false)
                } else {
                    return self.err("expected @prefix or @base");
                };
                if !matches!(self.at(self.i + n), Some(b' ' | b'\t' | b'\n' | b'\r' | b'#' | b'<' | b':')) {
                    return self.err("expected @prefix or @base");
                }
                self.i += n;
                return if prefix { self.prefix_decl(false) } else { self.base_decl(false) };
            }
            Some(b'{') if self.trig => return self.wrapped(None),
            Some(b'{') => return self.err("a graph block { } belongs to TriG, not to Turtle"),
            _ => {}
        }
        // PREFIX, BASE and GRAPH are words with no colon after them; with a colon the word is a prefix
        let save = self.i;
        let end = self.prefix_end()?;
        if end > save && self.at(end) != Some(b':') {
            let word = self.buf[save..end].to_ascii_lowercase();
            self.i = end;
            match word.as_slice() {
                b"prefix" => return self.prefix_decl(true),
                b"base" => return self.base_decl(true),
                b"graph" if self.trig => {
                    self.skip();
                    let label = if self.peek() == Some(b'[') {
                        if !self.anon_ahead() {
                            return self.err("a graph is named by an IRI or a blank node");
                        }
                        self.fresh()
                    } else {
                        self.subject_term("a graph is named by an IRI or a blank node")?
                    };
                    self.skip();
                    if self.peek() != Some(b'{') {
                        return self.err("expected { after the name of the graph");
                    }
                    return self.wrapped(Some(label));
                }
                _ => {
                    self.i = save;
                    return self.err("expected a subject");
                }
            }
        }
        self.i = save;
        if self.trig {
            return self.block();
        }
        self.triples()?;
        self.skip();
        self.expect(b'.', "expected . at the end of the statement")
    }

    fn prefix_decl(&mut self, sparql: bool) -> Result<(), String> {
        self.skip();
        let start = self.i;
        let end = self.prefix_end()?;
        if self.at(end) != Some(b':') {
            return self.err("expected a prefix that ends with :");
        }
        let key = self.utf8(start, end)?.to_string();
        self.i = end + 1;
        self.skip();
        if self.peek() != Some(b'<') {
            return self.err("expected the IRI of the prefix in < >");
        }
        let iri = self.iri_ref()?;
        if !sparql {
            self.skip();
            self.expect(b'.', "expected . after @prefix")?;
        }
        self.ns.insert(key, iri);
        Ok(())
    }

    fn base_decl(&mut self, sparql: bool) -> Result<(), String> {
        self.skip();
        if self.peek() != Some(b'<') {
            return self.err("expected the base IRI in < >");
        }
        let iri = self.iri_ref()?;
        if !sparql {
            self.skip();
            self.expect(b'.', "expected . after @base")?;
        }
        self.base = Some(Base::new(iri));
        Ok(())
    }

    /// TriG: a statement of the default graph, or a graph block that begins with its name.
    fn block(&mut self) -> Result<(), String> {
        match self.peek() {
            Some(b'[') => {
                if self.anon_ahead() {
                    let node = self.fresh();
                    self.skip();
                    if self.peek() == Some(b'{') {
                        return self.wrapped(Some(node));
                    }
                    self.predicate_object_list(&node)?;
                } else {
                    let node = self.property_list()?;
                    self.skip();
                    if self.peek() != Some(b'.') {
                        self.predicate_object_list(&node)?;
                    }
                }
            }
            Some(b'(') => {
                let s = self.collection()?;
                self.predicate_object_list(&s)?;
            }
            _ => {
                let s = self.subject_term("expected a subject")?;
                self.skip();
                if self.peek() == Some(b'{') {
                    return self.wrapped(Some(s));
                }
                self.predicate_object_list(&s)?;
            }
        }
        self.skip();
        self.expect(b'.', "expected . at the end of the statement")
    }

    /// TriG: { statements }, the last . may be left out.
    fn wrapped(&mut self, label: Option<Term>) -> Result<(), String> {
        self.i += 1;
        self.graph = label;
        loop {
            self.skip();
            match self.peek() {
                Some(b'}') => break,
                None => return self.err("the graph block has no }"),
                _ => {}
            }
            self.triples()?;
            self.skip();
            match self.peek() {
                Some(b'.') => self.i += 1,
                Some(b'}') => break,
                _ => return self.err("expected . or } after the statement"),
            }
        }
        self.i += 1;
        self.graph = None;
        Ok(())
    }

    fn triples(&mut self) -> Result<(), String> {
        match self.peek() {
            Some(b'[') => {
                if self.anon_ahead() {
                    let s = self.fresh();
                    self.predicate_object_list(&s)
                } else {
                    let s = self.property_list()?;
                    self.skip();
                    match self.peek() {
                        Some(b'.' | b'}') | None => Ok(()),
                        _ => self.predicate_object_list(&s),
                    }
                }
            }
            Some(b'(') => {
                let s = self.collection()?;
                self.predicate_object_list(&s)
            }
            _ => {
                let s = self.subject_term("expected a subject")?;
                self.predicate_object_list(&s)
            }
        }
    }

    fn predicate_object_list(&mut self, s: &Term) -> Result<(), String> {
        loop {
            self.skip();
            let p = self.verb()?;
            loop {
                self.skip();
                let o = self.object()?;
                (self.emit)(s, &p, &o, self.graph.as_ref())?;
                self.skip();
                if self.peek() != Some(b',') {
                    break;
                }
                self.i += 1;
            }
            if self.peek() != Some(b';') {
                return Ok(());
            }
            while self.peek() == Some(b';') {
                self.i += 1;
                self.skip();
            }
            if matches!(self.peek(), Some(b'.' | b']' | b'}') | None) {
                return Ok(());
            }
        }
    }

    // ---- terms ----

    fn subject_term(&mut self, what: &str) -> Result<Term, String> {
        match self.peek() {
            Some(b'<') => Ok(Term::Iri(self.iri_ref()?)),
            Some(b'_') if self.at(self.i + 1) == Some(b':') => self.blank_label(),
            _ => {
                let at = self.i;
                match self.name()? {
                    Name::Iri(i) => Ok(Term::Iri(i)),
                    Name::Word(..) => {
                        self.i = at;
                        self.err(what)
                    }
                }
            }
        }
    }

    fn verb(&mut self) -> Result<Term, String> {
        if self.peek() == Some(b'<') {
            return Ok(Term::Iri(self.iri_ref()?));
        }
        let at = self.i;
        match self.name()? {
            Name::Iri(i) => Ok(Term::Iri(i)),
            Name::Word(a, b) if &self.buf[a..b] == b"a" => Ok(self.rdf_type.clone()),
            Name::Word(..) => {
                self.i = at;
                self.err("expected a predicate: an IRI, a prefixed name or a")
            }
        }
    }

    fn object(&mut self) -> Result<Term, String> {
        match self.peek() {
            Some(b'<') => Ok(Term::Iri(self.iri_ref()?)),
            Some(b'_') if self.at(self.i + 1) == Some(b':') => self.blank_label(),
            Some(b'[') => {
                if self.anon_ahead() {
                    Ok(self.fresh())
                } else {
                    self.property_list()
                }
            }
            Some(b'(') => self.collection(),
            Some(b'"' | b'\'') => self.literal(),
            Some(b'0'..=b'9' | b'+' | b'-' | b'.') => self.number(),
            Some(_) => {
                let at = self.i;
                match self.name()? {
                    Name::Iri(i) => Ok(Term::Iri(i)),
                    Name::Word(a, b) if matches!(&self.buf[a..b], b"true" | b"false") => Ok(Term::Literal {
                        value: self.utf8(a, b)?.to_string(),
                        datatype: format!("{XSD}boolean"),
                    }),
                    Name::Word(..) => {
                        self.i = at;
                        self.err("expected an object")
                    }
                }
            }
            None => self.err("expected an object, but the file ends here"),
        }
    }

    fn fresh(&mut self) -> Term {
        self.anon += 1;
        Term::Blank(format!("genid{}", self.anon))
    }

    /// At [ : true, and past it, when only white space stands before the ].
    fn anon_ahead(&mut self) -> bool {
        let mut j = self.i + 1;
        while matches!(self.at(j), Some(b' ' | b'\t' | b'\n' | b'\r')) {
            j += 1;
        }
        if self.at(j) == Some(b']') {
            self.i = j + 1;
            return true;
        }
        false
    }

    fn deeper(&mut self) -> Result<(), String> {
        self.depth += 1;
        if self.depth > DEPTH {
            return self.err("[ ] and ( ) are nested more than 128 deep");
        }
        Ok(())
    }

    /// [ predicate object ; ... ]
    fn property_list(&mut self) -> Result<Term, String> {
        self.deeper()?;
        self.i += 1;
        let node = self.fresh();
        self.predicate_object_list(&node)?;
        self.skip();
        self.expect(b']', "expected ]")?;
        self.depth -= 1;
        Ok(node)
    }

    /// ( object ... ): an RDF list.
    fn collection(&mut self) -> Result<Term, String> {
        self.deeper()?;
        self.i += 1;
        let mut head: Option<Term> = None;
        let mut before: Option<Term> = None;
        loop {
            self.skip();
            match self.peek() {
                Some(b')') => break,
                None => return self.err("the list has no )"),
                _ => {}
            }
            let o = self.object()?;
            let node = self.fresh();
            (self.emit)(&node, &self.first, &o, self.graph.as_ref())?;
            match &before {
                Some(b) => (self.emit)(b, &self.rest, &node, self.graph.as_ref())?,
                None => head = Some(node.clone()),
            }
            before = Some(node);
        }
        self.i += 1;
        self.depth -= 1;
        match before {
            Some(b) => {
                (self.emit)(&b, &self.rest, &self.nil, self.graph.as_ref())?;
                Ok(head.unwrap())
            }
            None => Ok(self.nil.clone()),
        }
    }

    /// Four or eight hexadecimal digits after \u or \U, which stands at i.
    fn uchar(&mut self) -> Result<char, String> {
        let n = if self.peek() == Some(b'u') { 4 } else { 8 };
        let mut v = 0u32;
        for k in 1..=n {
            match self.at(self.i + k).and_then(|b| (b as char).to_digit(16)) {
                Some(d) => v = v * 16 + d,
                None => return self.err("a \\u escape needs 4 hexadecimal digits and \\U needs 8"),
            }
        }
        match char::from_u32(v) {
            Some(c) => {
                self.i += n + 1;
                Ok(c)
            }
            None => self.err("the escape is not a character"),
        }
    }

    /// <...>: the IRI, resolved against the base.
    fn iri_ref(&mut self) -> Result<String, String> {
        let open = self.i;
        let (mut from, mut j) = (open + 1, open + 1);
        let mut out = String::new();
        let mut kept: Option<char> = None;
        loop {
            match self.at(j) {
                None => {
                    self.i = open;
                    return self.err("the IRI has no >");
                }
                Some(b'>') => break,
                Some(b'\\') => {
                    out.push_str(self.utf8(from, j)?);
                    self.i = j + 1;
                    if !matches!(self.peek(), Some(b'u' | b'U')) {
                        return self.err("in an IRI only \\u and \\U escapes are allowed");
                    }
                    let c = self.uchar()?;
                    if bad_in_iri(c) {
                        if self.strict || c < ' ' || c == '<' || c == '>' {
                            self.i = j;
                            return self.err("the escape gives a character that an IRI may not hold");
                        }
                        kept = Some(c);
                    }
                    out.push(c);
                    j = self.i;
                    from = j;
                }
                Some(b'\n' | b'\r') => {
                    self.i = j;
                    return self.err("a line end inside an IRI (is the > missing?)");
                }
                Some(0..=0x1f | b'<') => {
                    self.i = j;
                    return self.err("this character may not stand in an IRI");
                }
                Some(c @ (b' ' | b'"' | b'{' | b'}' | b'|' | b'^' | b'`')) => {
                    if self.strict {
                        self.i = j;
                        return self.err("this character may not stand in an IRI");
                    }
                    kept = Some(c as char);
                    j += 1;
                }
                Some(_) => j += 1,
            }
        }
        out.push_str(self.utf8(from, j)?);
        self.i = j + 1;
        if let Some(c) = kept {
            self.notes.count += 1;
            if self.notes.first.len() < NOTES_KEPT {
                let seen = &self.buf[..open];
                let line = self.lines + seen.iter().filter(|b| **b == b'\n').count() as u64 + 1;
                self.notes.first.push((line, fault_text(&out, c)));
            }
        }
        if has_scheme(&out) {
            return Ok(out);
        }
        match &self.base {
            Some(b) => Ok(b.resolve(&out)),
            None => {
                self.i = open;
                self.err("the IRI is relative, and there is no base IRI")
            }
        }
    }

    /// Where the prefix that begins at i ends (PN_PREFIX); i itself when there is none.
    fn prefix_end(&mut self) -> Result<usize, String> {
        let mut j = self.i;
        let mut end = j;
        match self.ch(j)? {
            Some((c, n)) if pn_base(c) => j += n,
            _ => return Ok(end),
        }
        end = j;
        loop {
            match self.ch(j)? {
                Some(('.', _)) => j += 1,
                Some((c, n)) if pn_chars(c) => {
                    j += n;
                    end = j;
                }
                _ => return Ok(end),
            }
        }
    }

    fn name(&mut self) -> Result<Name, String> {
        let start = self.i;
        let end = self.prefix_end()?;
        if self.at(end) != Some(b':') {
            self.i = end;
            return Ok(Name::Word(start, end));
        }
        let mut out = String::new();
        match self.ns.get(self.utf8(start, end)?) {
            Some(ns) => {
                out.reserve(ns.len() + 24);
                out.push_str(ns);
            }
            None => {
                let what = format!("the prefix {}: is not declared", self.utf8(start, end)?);
                return self.err(&what);
            }
        }
        self.i = end + 1;
        self.local(&mut out)?;
        Ok(Name::Iri(out))
    }

    /// The part of a prefixed name after the colon (PN_LOCAL), added to `out`. It may be empty.
    fn local(&mut self, out: &mut String) -> Result<(), String> {
        let mut j = self.i;
        let (mut end, mut kept) = (j, out.len());
        let mut first = true;
        loop {
            let (c, n) = match self.ch(j)? {
                Some(x) => x,
                None => break,
            };
            if c == '%' {
                let hex = |b: Option<u8>| b.is_some_and(|b| b.is_ascii_hexdigit());
                if !(hex(self.at(j + 1)) && hex(self.at(j + 2))) {
                    self.i = j;
                    return self.err("% in a name needs two hexadecimal digits after it");
                }
                out.push_str(self.utf8(j, j + 3)?);
                j += 3;
            } else if c == '\\' {
                match self.at(j + 1) {
                    Some(e) if b"_~.-!$&'()*+,;=/?#@%".contains(&e) => out.push(e as char),
                    _ => {
                        self.i = j;
                        return self.err("this escape is not allowed in a name");
                    }
                }
                j += 2;
            } else if c == '.' && !first {
                out.push('.');
                j += 1;
                continue; // a name does not end with a dot: `end` stays where it was
            } else if c == ':' || (first && (pn_u(c) || c.is_ascii_digit())) || (!first && pn_chars(c)) {
                out.push(c);
                j += n;
            } else {
                break;
            }
            first = false;
            end = j;
            kept = out.len();
        }
        out.truncate(kept);
        self.i = end;
        Ok(())
    }

    fn blank_label(&mut self) -> Result<Term, String> {
        let start = self.i + 2;
        let mut j = start;
        match self.ch(j)? {
            Some((c, n)) if pn_u(c) || c.is_ascii_digit() => j += n,
            _ => return self.err("a blank node needs a label after _:"),
        }
        let mut end = j;
        loop {
            match self.ch(j)? {
                Some(('.', _)) => j += 1,
                Some((c, n)) if pn_chars(c) => {
                    j += n;
                    end = j;
                }
                _ => break,
            }
        }
        self.i = end;
        let label = self.utf8(start, end)?;
        Ok(Term::Blank(match label.strip_prefix("genid") {
            Some(rest) => format!("genid_{rest}"),
            None => label.to_string(),
        }))
    }

    /// A quoted string with what may follow it: @language or ^^datatype.
    fn literal(&mut self) -> Result<Term, String> {
        let value = self.string()?;
        self.skip();
        let datatype = match self.peek() {
            Some(b'@') => {
                let start = self.i + 1;
                let mut j = start;
                while self.at(j).is_some_and(|b| b.is_ascii_alphabetic()) {
                    j += 1;
                }
                if j == start {
                    return self.err("expected a language tag after @");
                }
                while self.at(j) == Some(b'-') && self.at(j + 1).is_some_and(|b| b.is_ascii_alphanumeric()) {
                    j += 1;
                    while self.at(j).is_some_and(|b| b.is_ascii_alphanumeric()) {
                        j += 1;
                    }
                }
                self.i = j;
                format!("@{}", self.utf8(start, j)?.to_ascii_lowercase())
            }
            Some(b'^') => {
                if self.at(self.i + 1) != Some(b'^') {
                    return self.err("expected ^^");
                }
                self.i += 2;
                self.skip();
                if self.peek() == Some(b'<') {
                    self.iri_ref()?
                } else {
                    let at = self.i;
                    match self.name()? {
                        Name::Iri(i) => i,
                        Name::Word(..) => {
                            self.i = at;
                            return self.err("expected the datatype after ^^");
                        }
                    }
                }
            }
            _ => format!("{XSD}string"),
        };
        Ok(Term::Literal { value, datatype })
    }

    fn string(&mut self) -> Result<String, String> {
        let open = self.i;
        let q = self.buf[open];
        let long = self.at(open + 1) == Some(q) && self.at(open + 2) == Some(q);
        let (mut from, mut j) = if long { (open + 3, open + 3) } else { (open + 1, open + 1) };
        let mut out = String::new();
        loop {
            let b = match self.at(j) {
                Some(b) => b,
                None => {
                    self.i = open;
                    return self.err("the string that begins here has no end");
                }
            };
            if b == q {
                if !long || (self.at(j + 1) == Some(q) && self.at(j + 2) == Some(q)) {
                    out.push_str(self.utf8(from, j)?);
                    self.i = j + if long { 3 } else { 1 };
                    return Ok(out);
                }
                j += 1;
            } else if b == b'\\' {
                out.push_str(self.utf8(from, j)?);
                self.i = j + 1;
                let c = match self.peek() {
                    Some(b't') => '\t',
                    Some(b'b') => '\u{8}',
                    Some(b'n') => '\n',
                    Some(b'r') => '\r',
                    Some(b'f') => '\u{c}',
                    Some(b'"') => '"',
                    Some(b'\'') => '\'',
                    Some(b'\\') => '\\',
                    Some(b'u' | b'U') => {
                        let c = self.uchar()?;
                        self.i -= 1; // one is added below
                        c
                    }
                    _ => {
                        self.i = j;
                        return self.err("unknown escape in a string");
                    }
                };
                out.push(c);
                self.i += 1;
                j = self.i;
                from = j;
            } else if !long && (b == b'\n' || b == b'\r') {
                self.i = j;
                return self.err("a line end inside a string; use \\n, or three quotes around the string");
            } else {
                j += 1;
            }
        }
    }

    /// The end of an exponent (e or E, a sign or none, digits) that begins at j.
    fn exponent(&mut self, j: usize) -> Option<usize> {
        if !matches!(self.at(j), Some(b'e' | b'E')) {
            return None;
        }
        let mut k = j + 1;
        if matches!(self.at(k), Some(b'+' | b'-')) {
            k += 1;
        }
        let from = k;
        while self.at(k).is_some_and(|b| b.is_ascii_digit()) {
            k += 1;
        }
        (k > from).then_some(k)
    }

    /// An integer, a decimal or a double, kept as it is written.
    fn number(&mut self) -> Result<Term, String> {
        let start = self.i;
        let mut j = start;
        if matches!(self.at(j), Some(b'+' | b'-')) {
            j += 1;
        }
        let whole = j;
        while self.at(j).is_some_and(|b| b.is_ascii_digit()) {
            j += 1;
        }
        let digits = j - whole;
        let mut kind = "integer";
        if self.at(j) == Some(b'.') {
            let mut k = j + 1;
            while self.at(k).is_some_and(|b| b.is_ascii_digit()) {
                k += 1;
            }
            if k > j + 1 {
                kind = "decimal";
                j = k;
            } else if digits > 0 && self.exponent(k).is_some() {
                j = k; // 1.e5
            }
        }
        if digits == 0 && kind == "integer" {
            return self.err("expected an object");
        }
        if let Some(end) = self.exponent(j) {
            kind = "double";
            j = end;
        }
        self.i = j;
        Ok(Term::Literal { value: self.utf8(start, j)?.to_string(), datatype: format!("{XSD}{kind}") })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lines_of<R: Read>(src: R, trig: bool, base: Option<&str>) -> Result<Vec<String>, String> {
        let mut out = Vec::new();
        let mut emit = |s: &Term, p: &Term, o: &Term, g: Option<&Term>| -> Result<(), String> {
            let mut l = String::new();
            for t in [Some(s), Some(p), Some(o), g].into_iter().flatten() {
                t.write(&mut l);
                l.push(' ');
            }
            l.push('.');
            out.push(l);
            Ok(())
        };
        read(src, trig, base, true, &mut Notes::default(), &mut emit)?;
        Ok(out)
    }

    fn ttl(text: &str) -> Result<Vec<String>, String> {
        lines_of(text.as_bytes(), false, Some("http://base/dir/file"))
    }

    /// Gives one byte for each read, so every token is cut by the end of a piece.
    struct Slow<'a>(&'a [u8]);
    impl Read for Slow<'_> {
        fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
            if self.0.is_empty() {
                return Ok(0);
            }
            buf[0] = self.0[0];
            self.0 = &self.0[1..];
            Ok(1)
        }
    }

    const DOC: &str = r#"@prefix : <http://e/> . @prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
BASE <http://other/x/>
:s a :C ; :p "a\tb"@EN-us , 'q' , """long "x"
line""" , 12 , -1.5 , 1.e3 , true , <rel> , :o.x , "5"^^xsd:int ;
   :q [ :r ( 1 :two "3" ) ; :s [] ] ;; .
_:genid1 :p _:b.c . # the end
é:x\~ :p%20 "\u00e9\U0001F600" ."#;

    #[test]
    fn reads_turtle() {
        let doc = format!("@prefix é: <http://f/> .\n{DOC}");
        let got = lines_of(doc.as_bytes(), false, None).unwrap();
        let x = "http://www.w3.org/2001/XMLSchema#";
        let r = "http://www.w3.org/1999/02/22-rdf-syntax-ns#";
        let want = vec![
            format!("<http://e/s> <{r}type> <http://e/C> ."),
            "<http://e/s> <http://e/p> \"a\\tb\"@en-us .".to_string(),
            "<http://e/s> <http://e/p> \"q\" .".to_string(),
            "<http://e/s> <http://e/p> \"long \\\"x\\\"\\nline\" .".to_string(),
            format!("<http://e/s> <http://e/p> \"12\"^^<{x}integer> ."),
            format!("<http://e/s> <http://e/p> \"-1.5\"^^<{x}decimal> ."),
            format!("<http://e/s> <http://e/p> \"1.e3\"^^<{x}double> ."),
            format!("<http://e/s> <http://e/p> \"true\"^^<{x}boolean> ."),
            "<http://e/s> <http://e/p> <http://other/x/rel> .".to_string(),
            "<http://e/s> <http://e/p> <http://e/o.x> .".to_string(),
            format!("<http://e/s> <http://e/p> \"5\"^^<{x}int> ."),
            format!("_:genid2 <{r}first> \"1\"^^<{x}integer> ."),
            format!("_:genid3 <{r}first> <http://e/two> ."),
            format!("_:genid2 <{r}rest> _:genid3 ."),
            format!("_:genid4 <{r}first> \"3\" ."),
            format!("_:genid3 <{r}rest> _:genid4 ."),
            format!("_:genid4 <{r}rest> <{r}nil> ."),
            "_:genid1 <http://e/r> _:genid2 .".to_string(),
            "_:genid1 <http://e/s> _:genid5 .".to_string(),
            "<http://e/s> <http://e/q> _:genid1 .".to_string(),
            "_:genid_1 <http://e/p> _:b.c .".to_string(),
            "<http://f/x~> <http://e/p%20> \"\u{e9}\u{1F600}\" .".to_string(),
        ];
        assert_eq!(got, want);
        // the same when every read gives one byte
        assert_eq!(lines_of(Slow(doc.as_bytes()), false, None).unwrap(), want);
    }

    #[test]
    fn keeps_and_notes() {
        // IRIs as real files have them: kept and noted, or refused when strict
        let doc = "<http://e/a|b> <http://e/p> <http://e/x,\\u0020y> .\n\n<http://e/s> <http://e/p> <http://e/{q}> , <http://e/ok> .\n";
        let mut notes = Notes::default();
        let mut got = Vec::new();
        let mut emit = |s: &Term, _: &Term, o: &Term, _: Option<&Term>| -> Result<(), String> {
            for t in [s, o] {
                if let Term::Iri(i) = t {
                    got.push(i.clone());
                }
            }
            Ok(())
        };
        read(doc.as_bytes(), false, None, false, &mut notes, &mut emit).unwrap();
        assert_eq!(got, vec!["http://e/a|b", "http://e/x, y", "http://e/s", "http://e/{q}", "http://e/s", "http://e/ok"]);
        assert_eq!(notes.count, 3);
        assert_eq!(notes.first.iter().map(|(l, _)| *l).collect::<Vec<_>>(), vec![1, 1, 3]);
        assert!(notes.first[1].1.contains("holds a blank") && notes.first[0].1.contains("the character |"));
        assert!(read(doc.as_bytes(), false, None, true, &mut Notes::default(), &mut |_, _, _, _| Ok(())).unwrap_err().contains("line 1, column 12"));
        // a blank written out is kept too
        let mut notes = Notes::default();
        read(&b"<http://e/a b> <http://e/p> 1 ."[..], false, None, false, &mut notes, &mut |_, _, _, _| Ok(())).unwrap();
        assert_eq!(notes.count, 1);
        // never taken: a line end, a tab or < written out, and < > or a control character by an escape
        let e = read(&b"<http://e/a <http://e/p> 1 .\n"[..], false, None, false, &mut Notes::default(), &mut |_, _, _, _| Ok(())).unwrap_err();
        assert!(e.contains("line 1, column 13"), "{e}");
        for bad in ["<http://e/a\nb> <http://e/p> 1 .", "<http://e/a\tb> <http://e/p> 1 .", "<http://e/a\\u003Eb> <http://e/p> 1 .", "<http://e/a\\u000Ab> <http://e/p> 1 ."] {
            assert!(read(bad.as_bytes(), false, None, false, &mut Notes::default(), &mut |_, _, _, _| Ok(())).is_err(), "{bad}");
        }
    }

    #[test]
    fn resolves() {
        let b = Base::new("http://a/b/c/d;p?q".to_string());
        let r = |x: &str| if has_scheme(x) { x.to_string() } else { b.resolve(x) };
        for (x, want) in [
            ("g:h", "g:h"), ("g", "http://a/b/c/g"), ("./g", "http://a/b/c/g"), ("g/", "http://a/b/c/g/"),
            ("/g", "http://a/g"), ("//g", "http://g"), ("?y", "http://a/b/c/d;p?y"), ("g?y", "http://a/b/c/g?y"),
            ("#s", "http://a/b/c/d;p?q#s"), ("g#s", "http://a/b/c/g#s"), ("g?y#s", "http://a/b/c/g?y#s"),
            (";x", "http://a/b/c/;x"), ("g;x", "http://a/b/c/g;x"), ("g;x?y#s", "http://a/b/c/g;x?y#s"),
            ("", "http://a/b/c/d;p?q"), (".", "http://a/b/c/"), ("./", "http://a/b/c/"), ("..", "http://a/b/"),
            ("../", "http://a/b/"), ("../g", "http://a/b/g"), ("../..", "http://a/"), ("../../", "http://a/"),
            ("../../g", "http://a/g"), ("../../../g", "http://a/g"), ("../../../../g", "http://a/g"),
            ("/./g", "http://a/g"), ("/../g", "http://a/g"), ("g.", "http://a/b/c/g."), (".g", "http://a/b/c/.g"),
            ("g..", "http://a/b/c/g.."), ("..g", "http://a/b/c/..g"), ("./../g", "http://a/b/g"),
            ("./g/.", "http://a/b/c/g/"), ("g/./h", "http://a/b/c/g/h"), ("g/../h", "http://a/b/c/h"),
            ("g;x=1/./y", "http://a/b/c/g;x=1/y"), ("g;x=1/../y", "http://a/b/c/y"),
            ("g?y/./x", "http://a/b/c/g?y/./x"), ("g?y/../x", "http://a/b/c/g?y/../x"),
            ("g#s/./x", "http://a/b/c/g#s/./x"), ("g#s/../x", "http://a/b/c/g#s/../x"), ("http:g", "http:g"),
        ] {
            assert_eq!(r(x), want, "{x}");
        }
        assert_eq!(Base::new("http://a".to_string()).resolve("g"), "http://a/g");
        assert_eq!(Base::new("file:///d/f.ttl".to_string()).resolve("#x"), "file:///d/f.ttl#x");
        assert_eq!(Base::new("urn:x:y".to_string()).resolve("g"), "urn:g");
    }

    #[test]
    fn reads_trig() {
        let doc = "@prefix : <http://e/> .\n:a :b :c .\n:g { :s :p :o . :s :p 1 }\nGRAPH <h> { [] :p :o }\n\
                   _:g { :x :y :z . }\n{ :d :e :f }\n[ :p :o ] .\n";
        let got = lines_of(doc.as_bytes(), true, Some("http://base/")).unwrap();
        assert_eq!(got, vec![
            "<http://e/a> <http://e/b> <http://e/c> .",
            "<http://e/s> <http://e/p> <http://e/o> <http://e/g> .",
            "<http://e/s> <http://e/p> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer> <http://e/g> .",
            "_:genid1 <http://e/p> <http://e/o> <http://base/h> .",
            "<http://e/x> <http://e/y> <http://e/z> _:g .",
            "<http://e/d> <http://e/e> <http://e/f> .",
            "_:genid2 <http://e/p> <http://e/o> .",
        ]);
        assert!(lines_of(doc.as_bytes(), false, Some("http://base/")).unwrap_err().contains("line 3, column 4"));
    }

    #[test]
    fn says_where() {
        for (doc, place, what) in [
            ("<s> <p> <o>", "line 1, column 12", "expected ."),
            ("<s> <p> <o> .\n<s> <p> .", "line 2, column 9", "expected an object"),
            ("<s> <p> \"a\nb\" .", "line 1, column 11", "line end"),
            ("<s> x:p <o> .", "line 1, column 5", "prefix x: is not declared"),
            ("<s> <p> \"abc", "line 1, column 9", "no end"),
            ("<s> <p> <a b> .", "line 1, column 11", "may not stand in an IRI"),
            ("<s> <p> \"x\"^^<a> .\n\n  <s> a 1 , .", "line 3, column 13", "expected an object"),
            ("<s> <p> \"\\q\" .", "line 1, column 10", "unknown escape"),
            ("<s> <p> ((((1)))) .\n<s> <p> [ <q> 1 .", "line 2, column 17", "expected ]"),
            ("a <p> <o> .", "line 1, column 1", "expected a subject"),
            ("<s> <p> \"\\uD800\" .", "line 1, column 11", "not a character"),
            ("@prefix a: <http://e/> .\n<s> a:p \u{e9}\"\" .", "line 2, column 9", "expected an object"),
        ] {
            let e = ttl(doc).unwrap_err();
            assert!(e.contains(place) && e.contains(what), "{doc:?} gave {e}");
        }
        assert!(lines_of(&b"<s> <p> \"\xff\" ."[..], false, Some("http://b/")).unwrap_err().contains("not UTF-8"));
        assert!(lines_of(&b"<s> <p> <o> ."[..], false, None).unwrap_err().contains("no base IRI"));
        let deep = format!("<http://s> <http://p> {}1{} .", "(".repeat(200), ")".repeat(200));
        assert!(ttl(&deep).unwrap_err().contains("nested"));
    }

    #[test]
    fn reads_in_pieces() {
        // more than three pieces: lines, positions and long strings must hold when the read bytes are dropped
        let mut doc = String::from("@prefix : <http://e/> .\n");
        let mut n = 0u64;
        while doc.len() < 3 * CHUNK + 1000 {
            doc.push_str(&format!(":s{n} :p \"text {n}\" ; :q {n} .\n"));
            n += 1;
        }
        doc.push_str(&format!(":long :p \"\"\"{}\"\"\" .\n", "x".repeat(CHUNK + 17)));
        let mut count = 0u64;
        let mut longest = 0usize;
        let mut emit = |_: &Term, _: &Term, o: &Term, _: Option<&Term>| -> Result<(), String> {
            count += 1;
            if let Term::Literal { value, .. } = o {
                longest = longest.max(value.len());
            }
            Ok(())
        };
        let lines = read(doc.as_bytes(), false, None, true, &mut Notes::default(), &mut emit).unwrap();
        assert_eq!((count, longest, lines), (2 * n + 1, CHUNK + 17, n + 2));
        // an error after the pieces were dropped still has its line and column
        doc.push_str("  :s :p ;\n");
        let e = read(doc.as_bytes(), false, None, true, &mut Notes::default(), &mut |_, _, _, _| Ok(())).unwrap_err();
        assert!(e.contains(&format!("line {}, column 9", n + 3)), "{e}");
        // the reading can be ended early
        let mut seen = 0;
        let mut stop = |_: &Term, _: &Term, _: &Term, _: Option<&Term>| -> Result<(), String> {
            seen += 1;
            if seen == 5 { Err(STOP.to_string()) } else { Ok(()) }
        };
        assert!(read(doc.as_bytes(), false, None, true, &mut Notes::default(), &mut stop).is_ok());
        assert_eq!(seen, 5);
    }
}
