// Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later
//! A reader for RDF/XML (RDF 1.1 XML Syntax), with the XML reader it stands on. Written for this engine: no other
//! library is used.
//!
//! The file is read in pieces through one open file, from start to end, and each statement is given to `emit` as
//! soon as it is known. What is held in memory is the piece being read, the namespaces of the open elements, the
//! entities of the DOCTYPE, and 16 bytes for each rdf:ID (the same ID may not be used twice). A syntax error ends
//! the reading with the line and column.
//!
//! Of XML: elements, attributes, namespaces, character and entity references, CDATA, comments, processing
//! instructions, and the internal entities of a DOCTYPE (`<!ENTITY owl "http://www.w3.org/2002/07/owl#">`, as
//! ontology editors write them). Nothing outside the file is ever fetched: an entity or DTD kept in another file
//! is not read. The text of the entities may not grow past 100 times the file plus 1 MB. Encodings: UTF-8, US-ASCII and
//! ISO-8859-1.
//!
//! An IRI that holds a character an IRI may not hold (a blank, " { } | ^ ` \) is kept as it is written and noted;
//! with `strict` it is an error. A control character, < or > in an IRI is always an error.
//!
//! Relative IRIs are resolved against xml:base, as RFC 3986 section 5.2 says. Blank nodes without rdf:nodeID are
//! named genid1, genid2 and so on; an rdf:nodeID that begins with "genid" gets "genid_" in its place.

use std::collections::{HashMap, HashSet};
use std::hash::{Hash, Hasher};
use std::io::Read;
use std::rc::Rc;

use crate::term::{Term, XSD};
use crate::turtle::{fault_text, has_scheme, iri_fault, pn_chars, pn_u, Base, Emit, Notes, NOTES_KEPT, STOP};

const RDF: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#";
const XML_NS: &str = "http://www.w3.org/XML/1998/namespace";
const OWL: &str = "http://www.w3.org/2002/07/owl#";
const CHUNK: usize = 1 << 20;
/// How deep elements may be nested. Each level uses the stack.
const DEPTH: usize = 256;
/// How deep an entity may refer to other entities.
const ENTITY_DEPTH: u32 = 16;

/// Reads an RDF/XML document and gives each statement to `emit` (the graph is always None). `base`: the IRI that
/// relative IRIs are resolved against where the document names no xml:base. `strict`: an IRI with a character the
/// standard does not allow is an error; otherwise it is kept and counted in `notes`. Returns the number of lines
/// read.
pub fn read<R: Read>(src: R, base: Option<&str>, strict: bool, notes: &mut Notes, emit: Emit) -> Result<u64, String> {
    let mut r = Reader {
        x: Xml {
            src, buf: Vec::new(), i: 0, mark: 0, eof: false, failed: None, lines: 0, col: 0, last: b'\n',
            latin1: false, total: 0, spent: 0, ns: Vec::new(), marks: Vec::new(), open: Vec::new(),
            entities: HashMap::new(), outside: HashSet::new(), pending_end: false, root_done: false,
            xml_ns: Rc::from(XML_NS), none: Rc::from(""),
        },
        emit, strict, notes, anon: 0, ids: HashSet::new(), owl_root: false,
        rdf_type: Term::Iri(format!("{RDF}type")), first: Term::Iri(format!("{RDF}first")),
        rest: Term::Iri(format!("{RDF}rest")), nil: Term::Iri(format!("{RDF}nil")),
    };
    let scope = Scope { base: base.map(|b| Rc::new(Base::new(b.to_string()))), lang: Rc::from("") };
    let done = r.doc(&scope);
    if let Some(e) = r.x.failed.take() {
        return Err(format!("reading the file: {e}"));
    }
    match done {
        Err(e) if e == STOP => {}
        Err(e) if r.owl_root => {
            return Err(format!("{e}. The file looks like OWL/XML, which is another format than RDF/XML: save it \
                                as RDF/XML or Turtle in the ontology editor"));
        }
        Err(e) => return Err(e),
        Ok(()) => {}
    }
    r.x.i = r.x.buf.len();
    r.x.compact();
    Ok(r.x.lines + (r.x.last != b'\n') as u64)
}

// ---------------------------------------------------------------------------------------------------------------
// XML
// ---------------------------------------------------------------------------------------------------------------

struct Attr {
    /// The name as written, with its prefix.
    qname: String,
    /// The namespace; None for a name without a prefix.
    ns: Option<Rc<str>>,
    /// Where the local name begins in `qname`.
    at: usize,
    value: String,
}

impl Attr {
    fn local(&self) -> &str {
        &self.qname[self.at..]
    }
}

struct Tag {
    qname: String,
    /// The namespace; empty when there is none.
    ns: Rc<str>,
    at: usize,
    /// Without the xmlns attributes.
    attrs: Vec<Attr>,
}

impl Tag {
    fn local(&self) -> &str {
        &self.qname[self.at..]
    }
    fn is(&self, ns: &str, local: &str) -> bool {
        &*self.ns == ns && self.local() == local
    }
}

enum Event {
    Start(Tag),
    End,
    Text(String),
    /// White space only, at these places of the piece being read. They hold until the next event is asked for.
    Space(usize, usize),
    Eof,
}

struct Xml<R: Read> {
    src: R,
    buf: Vec<u8>,
    i: usize,
    /// Where the last event began.
    mark: usize,
    eof: bool,
    failed: Option<String>,
    lines: u64,
    col: u64,
    last: u8,
    latin1: bool,
    /// Bytes read from the file, and bytes of text that entities gave.
    total: u64,
    spent: u64,
    /// The namespaces in force: prefix and IRI, the innermost last. `marks`: how many there were at each open element.
    ns: Vec<(String, Rc<str>)>,
    marks: Vec<usize>,
    open: Vec<String>,
    entities: HashMap<String, Rc<str>>,
    outside: HashSet<String>,
    pending_end: bool,
    root_done: bool,
    xml_ns: Rc<str>,
    none: Rc<str>,
}

fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\r')
}

fn name_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_' || b == b':' || b >= 0x80
}

fn name_byte(b: u8) -> bool {
    name_start(b) || b.is_ascii_digit() || b == b'-' || b == b'.'
}

/// A name without a colon, as rdf:ID and rdf:nodeID must be: the letters XML allows at the start of a name, then
/// those and digits, - . and the marks that join a letter.
fn nc_name(s: &str) -> bool {
    let mut chars = s.chars();
    chars.next().is_some_and(pn_u) && chars.all(|c| pn_chars(c) || c == '.')
}

fn char_of(reference: &str) -> Option<char> {
    let v = match reference.strip_prefix('x') {
        Some(hex) => u32::from_str_radix(hex, 16).ok()?,
        None => reference.parse::<u32>().ok()?,
    };
    char::from_u32(v).filter(|c| matches!(c, '\t' | '\n' | '\r') || *c >= ' ')
}

fn predefined(name: &str) -> Option<char> {
    match name {
        "lt" => Some('<'),
        "gt" => Some('>'),
        "amp" => Some('&'),
        "apos" => Some('\''),
        "quot" => Some('"'),
        _ => None,
    }
}

fn escape_text(s: &str, out: &mut String) {
    for c in s.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '\r' => out.push_str("&#xD;"),
            c => out.push(c),
        }
    }
}

fn escape_attr(s: &str, out: &mut String) {
    for c in s.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '"' => out.push_str("&quot;"),
            '\t' => out.push_str("&#x9;"),
            '\n' => out.push_str("&#xA;"),
            '\r' => out.push_str("&#xD;"),
            c => out.push(c),
        }
    }
}

impl<R: Read> Xml<R> {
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
            let n = *got.as_ref().unwrap_or(&0);
            self.buf.truncate(old + n);
            self.total += n as u64;
            match got {
                Ok(0) => self.eof = true,
                Ok(_) => {
                    if self.latin1 {
                        self.widen(old);
                    }
                }
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
                Err(e) => {
                    self.eof = true;
                    self.failed = Some(e.to_string());
                }
            }
        }
        Some(self.buf[j])
    }

    /// ISO-8859-1 to UTF-8, from `from` to the end of what is read.
    fn widen(&mut self, from: usize) {
        if self.buf[from..].is_ascii() {
            return;
        }
        let tail = self.buf.split_off(from);
        for b in tail {
            if b < 0x80 {
                self.buf.push(b);
            } else {
                self.buf.push(0xC0 | (b >> 6));
                self.buf.push(0x80 | (b & 0x3F));
            }
        }
    }

    #[inline]
    fn peek(&mut self) -> Option<u8> {
        self.at(self.i)
    }

    fn starts(&mut self, word: &[u8]) -> bool {
        (0..word.len()).all(|k| self.at(self.i + k) == Some(word[k]))
    }

    fn utf8(&self, a: usize, b: usize) -> Result<&str, String> {
        std::str::from_utf8(&self.buf[a..b]).map_err(|_| self.fail(a, "the text is not in the encoding the file names (UTF-8 when it names none)"))
    }

    /// Drops the bytes that are done with. Called only before an event, where no position is being held.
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
        self.mark = 0;
    }

    fn fail(&self, j: usize, what: &str) -> String {
        let seen = &self.buf[..j.min(self.buf.len())];
        let line = self.lines + seen.iter().filter(|b| **b == b'\n').count() as u64 + 1;
        let col = match seen.iter().rposition(|b| *b == b'\n') {
            Some(k) => (j - k) as u64,
            None => self.col + j as u64 + 1,
        };
        format!("RDF/XML, line {line}, column {col}: {what}")
    }

    fn err<T>(&self, what: &str) -> Result<T, String> {
        Err(self.fail(self.i, what))
    }

    /// An error at the place where the last event began.
    fn bad<T>(&self, what: &str) -> Result<T, String> {
        Err(self.fail(self.mark, what))
    }

    fn skip_space(&mut self) {
        while self.peek().is_some_and(is_space) {
            self.i += 1;
        }
    }

    /// Moves past `end`, which must come.
    fn skip_to(&mut self, end: &[u8], what: &str) -> Result<(), String> {
        let from = self.i;
        loop {
            if self.peek().is_none() {
                self.i = from;
                return self.err(what);
            }
            if self.starts(end) {
                self.i += end.len();
                return Ok(());
            }
            self.i += 1;
        }
    }

    // ---- the start of the file ----

    fn start(&mut self) -> Result<(), String> {
        if self.starts(b"\xEF\xBB\xBF") {
            self.i = 3;
        } else if self.starts(b"\xFE\xFF") || self.starts(b"\xFF\xFE") || self.starts(b"<\0") || self.starts(b"\0<") {
            return self.err("the file is in UTF-16, which is not read: save it as UTF-8");
        }
        if !(self.starts(b"<?xml") && self.at(self.i + 5).is_some_and(is_space)) {
            return Ok(());
        }
        let from = self.i;
        self.skip_to(b"?>", "the <?xml line has no ?>")?;
        let decl = self.utf8(from, self.i)?.to_string();
        if let Some(k) = decl.find("encoding") {
            let rest = decl[k + 8..].trim_start().strip_prefix('=').unwrap_or("").trim_start();
            let name: String = rest.chars().skip(1).take_while(|c| *c != '"' && *c != '\'').collect();
            match name.to_ascii_lowercase().as_str() {
                "utf-8" | "utf8" | "us-ascii" | "ascii" => {}
                "iso-8859-1" | "iso_8859-1" | "latin1" | "latin-1" => {
                    self.latin1 = true;
                    self.widen(self.i);
                }
                _ => {
                    self.i = from;
                    return self.err(&format!("the encoding {name} is not read: save the file as UTF-8"));
                }
            }
        }
        Ok(())
    }

    /// <!DOCTYPE ... [ declarations ] >. Only the entities kept in the file itself are taken from it.
    fn doctype(&mut self) -> Result<(), String> {
        let from = self.i;
        self.i += 9;
        loop {
            match self.peek() {
                None => {
                    self.i = from;
                    return self.err("the DOCTYPE has no end");
                }
                Some(b'>') => {
                    self.i += 1;
                    return Ok(());
                }
                Some(q @ (b'"' | b'\'')) => {
                    self.i += 1;
                    self.skip_to(&[q], "a quoted text in the DOCTYPE has no end")?;
                }
                Some(b'[') => {
                    self.i += 1;
                    break;
                }
                Some(_) => self.i += 1,
            }
        }
        loop {
            self.skip_space();
            if self.starts(b"]") {
                self.i += 1;
                self.skip_space();
                if self.peek() != Some(b'>') {
                    return self.err("expected > at the end of the DOCTYPE");
                }
                self.i += 1;
                return Ok(());
            } else if self.starts(b"<!--") {
                self.skip_to(b"-->", "the comment has no -->")?;
            } else if self.starts(b"<?") {
                self.skip_to(b"?>", "the processing instruction has no ?>")?;
            } else if self.starts(b"%") {
                self.skip_to(b";", "expected ; after the name")?;
            } else if self.starts(b"<!ENTITY") && self.at(self.i + 8).is_some_and(is_space) {
                self.i += 8;
                self.skip_space();
                let general = self.peek() != Some(b'%');
                let mut name = String::new();
                if general {
                    name = self.name()?;
                    self.skip_space();
                }
                match self.peek() {
                    Some(b'"' | b'\'') if general => {
                        let value = self.entity_value()?;
                        // the first declaration of a name is the one that counts
                        self.entities.entry(name).or_insert_with(|| Rc::from(value));
                    }
                    _ => {
                        if general {
                            self.outside.insert(name);
                        }
                    }
                }
                self.declaration_end()?;
            } else if self.starts(b"<!") {
                self.declaration_end()?;
            } else {
                return self.err("expected a declaration or ] in the DOCTYPE");
            }
        }
    }

    /// Moves past the > of a declaration; a > inside quotes does not end it.
    fn declaration_end(&mut self) -> Result<(), String> {
        let from = self.i;
        loop {
            match self.peek() {
                None => {
                    self.i = from;
                    return self.err("the declaration has no >");
                }
                Some(b'>') => {
                    self.i += 1;
                    return Ok(());
                }
                Some(q @ (b'"' | b'\'')) => {
                    self.i += 1;
                    self.skip_to(&[q], "a quoted text in the declaration has no end")?;
                }
                Some(_) => self.i += 1,
            }
        }
    }

    /// The quoted text of an entity. Character references are read now; references to entities when it is used.
    fn entity_value(&mut self) -> Result<String, String> {
        let q = self.buf[self.i];
        let from = self.i + 1;
        self.i = from;
        self.skip_to(&[q], "the text of the entity has no end")?;
        let raw = self.utf8(from, self.i - 1)?.to_string();
        let mut out = String::with_capacity(raw.len());
        let mut rest = raw.as_str();
        while let Some(k) = rest.find("&#") {
            out.push_str(&rest[..k]);
            let end = match rest[k..].find(';') {
                Some(e) => k + e,
                None => return self.err("a character reference in the entity has no ;"),
            };
            match char_of(&rest[k + 2..end]) {
                Some(c) => out.push(c),
                None => return self.err("a character reference in the entity is not a character"),
            }
            rest = &rest[end + 1..];
        }
        out.push_str(rest);
        Ok(out)
    }

    // ---- names, references, values ----

    fn name(&mut self) -> Result<String, String> {
        let start = self.i;
        if !self.peek().is_some_and(name_start) {
            return self.err("expected a name");
        }
        let mut j = start + 1;
        while self.at(j).is_some_and(name_byte) {
            j += 1;
        }
        self.i = j;
        Ok(self.utf8(start, j)?.to_string())
    }

    /// A reference, the & already read: &#10; &#xA; &lt; or the name of an entity. Its text is added to `out`.
    fn reference(&mut self, out: &mut String, attr: bool) -> Result<(), String> {
        let amp = self.i - 1;
        let mut j = self.i;
        while self.at(j).is_some_and(|b| b != b';' && b != b'<' && b != b'&' && !is_space(b)) {
            j += 1;
        }
        if self.at(j) != Some(b';') || j == self.i {
            self.i = amp;
            return self.err("& must begin a reference such as &amp; or &#38; (write &amp; for the sign itself)");
        }
        let name = self.utf8(self.i, j)?.to_string();
        self.i = j + 1;
        if let Some(number) = name.strip_prefix('#') {
            match char_of(number) {
                Some(c) => out.push(c),
                None => {
                    self.i = amp;
                    return self.err("the reference is not a character that XML allows");
                }
            }
        } else if let Some(c) = predefined(&name) {
            out.push(c);
        } else {
            // what the entities of a file may give in all: 100 times the file, and 1 MB
            let before = out.len();
            let room = (100 * self.total + (1 << 20)).saturating_sub(self.spent) as usize;
            if let Err(what) = self.expand(&name, out, attr, 0, before + room) {
                return Err(self.fail(amp, &what));
            }
            self.spent += (out.len() - before) as u64;
        }
        Ok(())
    }

    /// The text an entity stands for, with the references inside it read in their turn.
    /// `most`: how long `out` may grow.
    fn expand(&self, name: &str, out: &mut String, attr: bool, depth: u32, most: usize) -> Result<(), String> {
        if depth > ENTITY_DEPTH {
            return Err(format!("the entity &{name}; leads to itself, or lies more than {ENTITY_DEPTH} entities deep"));
        }
        let value = match self.entities.get(name) {
            Some(v) => v.clone(),
            None if self.outside.contains(name) => {
                return Err(format!("the entity &{name}; is kept in another file; nothing outside this file is read"));
            }
            None => return Err(format!("the entity &{name}; is not declared")),
        };
        let mut rest: &str = &value;
        while !rest.is_empty() {
            let k = rest.find(['&', '<']).unwrap_or(rest.len());
            if attr {
                out.extend(rest[..k].chars().map(|c| if matches!(c, '\t' | '\n' | '\r') { ' ' } else { c }));
            } else {
                out.push_str(&rest[..k]);
            }
            if out.len() > most {
                return Err("the entities of this file give far more text than the file holds".to_string());
            }
            rest = &rest[k..];
            if rest.starts_with('<') {
                return Err(format!("the entity &{name}; holds elements; only text in an entity is read"));
            }
            if rest.starts_with('&') {
                let end = rest.find(';').ok_or_else(|| format!("the entity &{name}; holds & without a ;"))?;
                let inner = &rest[1..end];
                if let Some(number) = inner.strip_prefix('#') {
                    out.push(char_of(number).ok_or_else(|| format!("the entity &{name}; holds a reference that is not a character"))?);
                } else if let Some(c) = predefined(inner) {
                    out.push(c);
                } else {
                    self.expand(inner, out, attr, depth + 1, most)?;
                }
                rest = &rest[end + 1..];
            }
        }
        Ok(())
    }

    /// A quoted attribute value: references read, and a tab or line end taken as a blank, as XML says.
    fn attr_value(&mut self) -> Result<String, String> {
        let q = match self.peek() {
            Some(q @ (b'"' | b'\'')) => q,
            _ => return self.err("expected the value of the attribute in quotes"),
        };
        let open = self.i;
        let (mut from, mut j) = (open + 1, open + 1);
        let mut out = String::new();
        loop {
            match self.at(j) {
                None => {
                    self.i = open;
                    return self.err("the value that begins here has no closing quote");
                }
                Some(b) if b == q => break,
                Some(b'<') => {
                    self.i = j;
                    return self.err("< inside an attribute value (write &lt;, or the closing quote is missing)");
                }
                Some(b'&') => {
                    out.push_str(self.utf8(from, j)?);
                    self.i = j + 1;
                    self.reference(&mut out, true)?;
                    j = self.i;
                    from = j;
                }
                Some(b @ (b'\t' | b'\n' | b'\r')) => {
                    out.push_str(self.utf8(from, j)?);
                    out.push(' ');
                    j += 1;
                    if b == b'\r' && self.at(j) == Some(b'\n') {
                        j += 1;
                    }
                    from = j;
                }
                Some(_) => j += 1,
            }
        }
        out.push_str(self.utf8(from, j)?);
        self.i = j + 1;
        Ok(out)
    }

    /// Text up to the next <, references read and line ends made \n.
    fn text(&mut self) -> Result<String, String> {
        let (mut from, mut j) = (self.i, self.i);
        let mut out = String::new();
        loop {
            match self.at(j) {
                None | Some(b'<') => break,
                Some(b'&') => {
                    out.push_str(self.utf8(from, j)?);
                    self.i = j + 1;
                    self.reference(&mut out, false)?;
                    j = self.i;
                    from = j;
                }
                Some(b'\r') => {
                    out.push_str(self.utf8(from, j)?);
                    out.push('\n');
                    j += 1;
                    if self.at(j) == Some(b'\n') {
                        j += 1;
                    }
                    from = j;
                }
                Some(_) => j += 1,
            }
        }
        out.push_str(self.utf8(from, j)?);
        self.i = j;
        Ok(out)
    }

    /// The white space of a Space event as text.
    fn space(&self, a: usize, b: usize) -> String {
        let s = String::from_utf8_lossy(&self.buf[a..b]);
        if s.contains('\r') { s.replace("\r\n", "\n").replace('\r', "\n") } else { s.into_owned() }
    }

    fn cdata(&mut self) -> Result<String, String> {
        let from = self.i + 9;
        self.skip_to(b"]]>", "the CDATA section has no ]]>")?;
        let s = self.utf8(from, self.i - 3)?;
        Ok(if s.contains('\r') { s.replace("\r\n", "\n").replace('\r', "\n") } else { s.to_string() })
    }

    // ---- elements ----

    fn lookup(&self, prefix: &str) -> Result<Rc<str>, String> {
        if prefix == "xml" {
            return Ok(self.xml_ns.clone());
        }
        match self.ns.iter().rev().find(|(p, _)| p == prefix) {
            Some((_, uri)) if !prefix.is_empty() || !uri.is_empty() => Ok(uri.clone()),
            _ if prefix.is_empty() => Ok(self.none.clone()),
            _ => self.bad(&format!("the prefix {prefix}: is not declared")),
        }
    }

    /// <name attributes> or <name attributes/>, which stands at i. Returns the tag and whether it is the empty form.
    fn start_tag(&mut self) -> Result<(Tag, bool), String> {
        if self.root_done {
            return self.err("a second element after the end of the first: an XML file has one outermost element");
        }
        if self.open.len() >= DEPTH {
            return self.err("elements are nested more than 256 deep");
        }
        self.i += 1;
        let qname = self.name()?;
        let mut raw: Vec<(String, String)> = Vec::new();
        let empty = loop {
            self.skip_space();
            match self.peek() {
                Some(b'>') => {
                    self.i += 1;
                    break false;
                }
                Some(b'/') if self.at(self.i + 1) == Some(b'>') => {
                    self.i += 2;
                    break true;
                }
                None => {
                    self.i = self.mark;
                    return self.err("the tag that begins here has no >");
                }
                _ => {
                    let name = self.name()?;
                    self.skip_space();
                    if self.peek() != Some(b'=') {
                        return self.err("expected = after the name of the attribute");
                    }
                    self.i += 1;
                    self.skip_space();
                    let value = self.attr_value()?;
                    raw.push((name, value));
                }
            }
        };
        self.marks.push(self.ns.len());
        self.open.push(qname.clone());
        let mut attrs = Vec::with_capacity(raw.len());
        for (name, value) in &raw {
            if name == "xmlns" {
                self.ns.push((String::new(), Rc::from(value.as_str())));
            } else if let Some(p) = name.strip_prefix("xmlns:") {
                if value.is_empty() {
                    return self.bad(&format!("xmlns:{p} is given no namespace"));
                }
                self.ns.push((p.to_string(), Rc::from(value.as_str())));
            }
        }
        for (name, value) in raw {
            if name == "xmlns" || name.starts_with("xmlns:") {
                continue;
            }
            let (ns, at) = match name.find(':') {
                Some(k) => (Some(self.lookup(&name[..k])?), k + 1),
                None => (None, 0),
            };
            attrs.push(Attr { qname: name, ns, at, value });
        }
        for (k, a) in attrs.iter().enumerate() {
            if attrs[..k].iter().any(|b| b.local() == a.local() && b.ns == a.ns) {
                return self.bad(&format!("the attribute {} is given twice", a.qname));
            }
        }
        let (ns, at) = match qname.find(':') {
            Some(k) => (self.lookup(&qname[..k])?, k + 1),
            None => (self.lookup("")?, 0),
        };
        Ok((Tag { qname, ns, at, attrs }, empty))
    }

    fn end_tag(&mut self) -> Result<(), String> {
        let from = self.i;
        self.i += 2;
        let name = self.name()?;
        self.skip_space();
        if self.peek() != Some(b'>') {
            return self.err("expected > at the end of the closing tag");
        }
        self.i += 1;
        match self.open.last() {
            Some(open) if *open == name => {}
            Some(open) => {
                let what = format!("</{name}> closes <{open}>, which is the element open here");
                return Err(self.fail(from, &what));
            }
            None => return Err(self.fail(from, "a closing tag with no element open")),
        }
        self.close();
        Ok(())
    }

    fn close(&mut self) {
        self.open.pop();
        let n = self.marks.pop().unwrap_or(0);
        self.ns.truncate(n);
        self.root_done = self.open.is_empty();
    }

    fn next(&mut self) -> Result<Event, String> {
        if self.pending_end {
            self.pending_end = false;
            self.close();
            return Ok(Event::End);
        }
        loop {
            if self.i >= CHUNK {
                self.compact();
            }
            self.mark = self.i;
            match self.peek() {
                None => {
                    if let Some(open) = self.open.last() {
                        let what = format!("the file ends inside <{open}>");
                        return self.err(&what);
                    }
                    if !self.root_done {
                        return self.err("the file holds no element");
                    }
                    return Ok(Event::Eof);
                }
                Some(b'<') => match self.at(self.i + 1) {
                    Some(b'/') => {
                        self.end_tag()?;
                        return Ok(Event::End);
                    }
                    Some(b'?') => self.skip_to(b"?>", "the processing instruction has no ?>")?,
                    Some(b'!') => {
                        if self.starts(b"<!--") {
                            self.skip_to(b"-->", "the comment has no -->")?;
                        } else if self.starts(b"<![CDATA[") && !self.open.is_empty() {
                            return Ok(Event::Text(self.cdata()?));
                        } else if self.starts(b"<!DOCTYPE") && self.open.is_empty() && !self.root_done {
                            self.doctype()?;
                        } else {
                            return self.err("this <! is not a comment, a CDATA section or a DOCTYPE in its place");
                        }
                    }
                    _ => {
                        let (tag, empty) = self.start_tag()?;
                        self.pending_end = empty;
                        return Ok(Event::Start(tag));
                    }
                },
                Some(_) => {
                    let mut j = self.i;
                    while self.at(j).is_some_and(is_space) {
                        j += 1;
                    }
                    let only_space = matches!(self.at(j), None | Some(b'<'));
                    if self.open.is_empty() {
                        self.i = j;
                        if !only_space {
                            return self.err("text outside the outermost element");
                        }
                    } else if only_space {
                        let from = self.i;
                        self.i = j;
                        return Ok(Event::Space(from, j));
                    } else {
                        return Ok(Event::Text(self.text()?));
                    }
                }
            }
        }
    }

    /// What stands inside the element just opened, up to its closing tag, as exclusive canonical XML with comments:
    /// the form an rdf:XMLLiteral has. The closing tag is left for the next event.
    fn literal_xml(&mut self) -> Result<String, String> {
        let mut out = String::new();
        if self.pending_end {
            return Ok(out);
        }
        let floor = self.open.len();
        let mut shown: Vec<(String, Rc<str>)> = Vec::new();
        let mut shown_marks: Vec<usize> = Vec::new();
        loop {
            if self.pending_end {
                self.pending_end = false;
                out.push_str("</");
                out.push_str(self.open.last().map_or("", |s| s.as_str()));
                out.push('>');
                self.close();
                shown.truncate(shown_marks.pop().unwrap_or(0));
                continue;
            }
            self.mark = self.i;
            match self.peek() {
                None => return self.err("the file ends inside an XML literal"),
                Some(b'<') => match self.at(self.i + 1) {
                    Some(b'/') => {
                        if self.open.len() == floor {
                            return Ok(out);
                        }
                        out.push_str("</");
                        out.push_str(self.open.last().map_or("", |s| s.as_str()));
                        out.push('>');
                        self.end_tag()?;
                        shown.truncate(shown_marks.pop().unwrap_or(0));
                    }
                    Some(b'?') => {
                        let from = self.i;
                        self.skip_to(b"?>", "the processing instruction has no ?>")?;
                        out.push_str(self.utf8(from, self.i)?);
                    }
                    Some(b'!') => {
                        if self.starts(b"<!--") {
                            let from = self.i;
                            self.skip_to(b"-->", "the comment has no -->")?;
                            out.push_str(self.utf8(from, self.i)?);
                        } else if self.starts(b"<![CDATA[") {
                            let t = self.cdata()?;
                            escape_text(&t, &mut out);
                        } else {
                            return self.err("this <! is not a comment or a CDATA section");
                        }
                    }
                    _ => {
                        let (tag, empty) = self.start_tag()?;
                        self.pending_end = empty;
                        shown_marks.push(shown.len());
                        self.show(&tag, &mut shown, &mut out)?;
                    }
                },
                Some(_) => {
                    let t = self.text()?;
                    escape_text(&t, &mut out);
                }
            }
        }
    }

    /// A start tag in canonical form: the namespaces it uses and that are not shown yet, then its attributes, each
    /// group in order.
    fn show(&self, tag: &Tag, shown: &mut Vec<(String, Rc<str>)>, out: &mut String) -> Result<(), String> {
        out.push('<');
        out.push_str(&tag.qname);
        let mut used: Vec<&str> = vec![&tag.qname[..tag.at.saturating_sub(1)]];
        used.extend(tag.attrs.iter().filter(|a| a.at > 0).map(|a| &a.qname[..a.at - 1]));
        used.sort_unstable();
        used.dedup();
        for p in used {
            if p == "xml" {
                continue;
            }
            let uri = self.lookup(p)?;
            let same = match shown.iter().rev().find(|(q, _)| q == p) {
                Some((_, u)) => *u == uri,
                None => p.is_empty() && uri.is_empty(),
            };
            if !same {
                out.push_str(if p.is_empty() { " xmlns" } else { " xmlns:" });
                out.push_str(p);
                out.push_str("=\"");
                escape_attr(&uri, out);
                out.push('"');
                shown.push((p.to_string(), uri));
            }
        }
        let mut attrs: Vec<&Attr> = tag.attrs.iter().collect();
        attrs.sort_by(|a, b| (a.ns.as_deref().unwrap_or(""), a.local()).cmp(&(b.ns.as_deref().unwrap_or(""), b.local())));
        for a in attrs {
            out.push(' ');
            out.push_str(&a.qname);
            out.push_str("=\"");
            escape_attr(&a.value, out);
            out.push('"');
        }
        out.push('>');
        Ok(())
    }
}

// ---------------------------------------------------------------------------------------------------------------
// RDF/XML
// ---------------------------------------------------------------------------------------------------------------

/// What an element hands down to the elements inside it.
#[derive(Clone)]
struct Scope {
    base: Option<Rc<Base>>,
    lang: Rc<str>,
}

/// What an attribute means on a node element or a property element.
enum Kind {
    Skip,
    Id,
    About,
    NodeId,
    Resource,
    ParseType,
    Datatype,
    Type,
    Property(String),
}

struct Reader<'e, R: Read> {
    x: Xml<R>,
    emit: Emit<'e>,
    strict: bool,
    notes: &'e mut Notes,
    anon: u64,
    /// Two hashes of every IRI made from an rdf:ID.
    ids: HashSet<(u64, u64)>,
    owl_root: bool,
    rdf_type: Term,
    first: Term,
    rest: Term,
    nil: Term,
}

fn all_space(s: &str) -> bool {
    s.bytes().all(is_space)
}

impl<R: Read> Reader<'_, R> {
    fn out(&mut self, s: &Term, p: &Term, o: &Term) -> Result<(), String> {
        (self.emit)(s, p, o, None)
    }

    fn fresh(&mut self) -> Term {
        self.anon += 1;
        Term::Blank(format!("genid{}", self.anon))
    }

    fn blank(&self, label: &str) -> Result<Term, String> {
        if !nc_name(label) {
            return self.x.bad(&format!("rdf:nodeID=\"{label}\" is not a name (letters, digits, _ - . and no colon)"));
        }
        Ok(Term::Blank(match label.strip_prefix("genid") {
            Some(rest) => format!("genid_{rest}"),
            None => label.to_string(),
        }))
    }

    fn resolve(&mut self, scope: &Scope, iri: &str) -> Result<String, String> {
        if let Some((c, fatal)) = iri_fault(iri) {
            if fatal || self.strict {
                let name = if c == ' ' { "a blank".to_string() } else if c < ' ' { "a control character".to_string() } else { format!("the character {c}") };
                return self.x.bad(&format!("the IRI \"{iri}\" holds {name}, which an IRI may not hold"));
            }
            self.notes.count += 1;
            if self.notes.first.len() < NOTES_KEPT {
                let seen = &self.x.buf[..self.x.mark.min(self.x.buf.len())];
                let line = self.x.lines + seen.iter().filter(|b| **b == b'\n').count() as u64 + 1;
                self.notes.first.push((line, fault_text(iri, c)));
            }
        }
        if has_scheme(iri) {
            return Ok(iri.to_string());
        }
        match &scope.base {
            Some(b) => Ok(b.resolve(iri)),
            None => self.x.bad(&format!("the IRI \"{iri}\" is relative, and there is no base IRI")),
        }
    }

    /// The IRI of an rdf:ID: the base, #, and the ID. The same one may not be made twice.
    fn id(&mut self, scope: &Scope, id: &str) -> Result<String, String> {
        if !nc_name(id) {
            return self.x.bad(&format!("rdf:ID=\"{id}\" is not a name (letters, digits, _ - . and no colon)"));
        }
        let iri = self.resolve(scope, &format!("#{id}"))?;
        let mut a = std::collections::hash_map::DefaultHasher::new();
        iri.hash(&mut a);
        let mut b = std::collections::hash_map::DefaultHasher::new();
        (0x9e37_79b9_7f4a_7c15u64, &iri).hash(&mut b);
        if !self.ids.insert((a.finish(), b.finish())) {
            return self.x.bad(&format!("rdf:ID=\"{id}\" is used twice; an ID names one thing"));
        }
        Ok(iri)
    }

    fn literal(value: String, scope: &Scope) -> Term {
        let datatype = if scope.lang.is_empty() { format!("{XSD}string") } else { format!("@{}", scope.lang) };
        Term::Literal { value, datatype }
    }

    /// xml:lang and xml:base of an element, laid over what it got from outside.
    fn scope(&mut self, tag: &Tag, outer: &Scope) -> Result<Scope, String> {
        let mut s = outer.clone();
        for a in &tag.attrs {
            if a.ns.as_deref() != Some(XML_NS) {
                continue;
            }
            match a.local() {
                "lang" => s.lang = Rc::from(a.value.to_ascii_lowercase()),
                "base" => {
                    let iri = self.resolve(outer, &a.value)?;
                    let iri = iri.split('#').next().unwrap_or("").to_string();
                    s.base = Some(Rc::new(Base::new(iri)));
                }
                _ => {}
            }
        }
        Ok(s)
    }

    fn kind(&self, a: &Attr) -> Result<Kind, String> {
        let local = a.local();
        match a.ns.as_deref() {
            None => Ok(match local {
                // the old way of writing them, without rdf: in front
                "ID" => Kind::Id,
                "about" => Kind::About,
                "resource" => Kind::Resource,
                "parseType" => Kind::ParseType,
                "type" => Kind::Type,
                _ if local.len() >= 3 && local[..3].eq_ignore_ascii_case("xml") => Kind::Skip,
                _ => return self.x.bad(&format!("the attribute {local} has no namespace; RDF/XML needs a prefix on it")),
            }),
            Some(XML_NS) => Ok(Kind::Skip),
            Some(RDF) => Ok(match local {
                "ID" => Kind::Id,
                "about" => Kind::About,
                "nodeID" => Kind::NodeId,
                "resource" => Kind::Resource,
                "parseType" => Kind::ParseType,
                "datatype" => Kind::Datatype,
                "type" => Kind::Type,
                "RDF" | "Description" | "li" | "aboutEach" | "aboutEachPrefix" | "bagID" => {
                    return self.x.bad(&format!("rdf:{local} may not be used as an attribute"));
                }
                _ => Kind::Property(format!("{RDF}{local}")),
            }),
            Some(ns) => Ok(Kind::Property(format!("{ns}{local}"))),
        }
    }

    fn doc(&mut self, outer: &Scope) -> Result<(), String> {
        self.x.start()?;
        let tag = match self.x.next()? {
            Event::Start(tag) => tag,
            _ => return self.x.err("the file holds no element"),
        };
        if tag.is(RDF, "RDF") {
            let scope = self.scope(&tag, outer)?;
            if let Some(a) = tag.attrs.iter().find(|a| a.ns.as_deref() != Some(XML_NS)) {
                return self.x.bad(&format!("rdf:RDF takes no attribute such as {}", a.qname));
            }
            loop {
                match self.x.next()? {
                    Event::Start(t) => {
                        self.node(t, &scope)?;
                    }
                    Event::End => break,
                    Event::Space(..) => {}
                    Event::Text(t) if all_space(&t) => {}
                    Event::Text(_) => return self.x.bad("text between the elements of rdf:RDF"),
                    Event::Eof => return self.x.err("the file ends inside rdf:RDF"),
                }
            }
        } else {
            self.owl_root = tag.is(OWL, "Ontology") && tag.attrs.iter().all(|a| a.ns.as_deref() != Some(RDF));
            self.node(tag, outer)?;
        }
        match self.x.next()? {
            Event::Eof => Ok(()),
            _ => self.x.bad("a second element after the end of the first: an XML file has one outermost element"),
        }
    }

    /// A node element, its start tag read: gives its statements and returns the node. Reads up to its closing tag.
    fn node(&mut self, tag: Tag, outer: &Scope) -> Result<Term, String> {
        let scope = self.scope(&tag, outer)?;
        if &*tag.ns == RDF
            && matches!(tag.local(), "RDF" | "ID" | "about" | "parseType" | "resource" | "nodeID" | "datatype" | "li"
                | "aboutEach" | "aboutEachPrefix" | "bagID")
        {
            return self.x.bad(&format!("rdf:{} cannot be a node", tag.local()));
        }
        if tag.ns.is_empty() {
            return self.x.bad(&format!("the element <{}> has no namespace; this does not look like RDF/XML", tag.qname));
        }
        let mut subject: Option<Term> = None;
        let mut properties: Vec<(Option<String>, &str)> = Vec::new();
        for a in &tag.attrs {
            let named = match self.kind(a)? {
                Kind::Skip => continue,
                Kind::Id => Term::Iri(self.id(&scope, &a.value)?),
                Kind::About => Term::Iri(self.resolve(&scope, &a.value)?),
                Kind::NodeId => self.blank(&a.value)?,
                Kind::Type => {
                    properties.push((None, &a.value));
                    continue;
                }
                Kind::Property(p) => {
                    properties.push((Some(p), &a.value));
                    continue;
                }
                Kind::Resource | Kind::ParseType | Kind::Datatype => {
                    return self.x.bad(&format!("{} belongs on a property, not on a node", a.qname));
                }
            };
            if subject.replace(named).is_some() {
                return self.x.bad("a node takes one of rdf:about, rdf:ID and rdf:nodeID, not two");
            }
        }
        let subject = match subject {
            Some(s) => s,
            None => self.fresh(),
        };
        if !tag.is(RDF, "Description") {
            let class = Term::Iri(format!("{}{}", tag.ns, tag.local()));
            (self.emit)(&subject, &self.rdf_type, &class, None)?;
        }
        for (p, value) in properties {
            match p {
                None => {
                    let class = Term::Iri(self.resolve(&scope, value)?);
                    (self.emit)(&subject, &self.rdf_type, &class, None)?;
                }
                Some(p) => self.out(&subject, &Term::Iri(p), &Self::literal(value.to_string(), &scope))?,
            }
        }
        drop(tag);
        self.properties(&subject, &scope)?;
        Ok(subject)
    }

    /// The property elements of a node, up to the node's closing tag.
    fn properties(&mut self, subject: &Term, scope: &Scope) -> Result<(), String> {
        let mut li = 0u64;
        loop {
            match self.x.next()? {
                Event::Start(t) => self.property(subject, t, scope, &mut li)?,
                Event::End => return Ok(()),
                Event::Space(..) => {}
                Event::Text(t) if all_space(&t) => {}
                Event::Text(_) => return self.x.bad("text where a property element is expected"),
                Event::Eof => return self.x.err("the file ends inside an element"),
            }
        }
    }

    /// A property element, its start tag read. Reads up to its closing tag.
    fn property(&mut self, subject: &Term, tag: Tag, outer: &Scope, li: &mut u64) -> Result<(), String> {
        let scope = self.scope(&tag, outer)?;
        let predicate = if &*tag.ns == RDF {
            match tag.local() {
                "li" => {
                    *li += 1;
                    format!("{RDF}_{li}")
                }
                "Description" | "RDF" | "ID" | "about" | "parseType" | "resource" | "nodeID" | "datatype"
                | "aboutEach" | "aboutEachPrefix" | "bagID" => {
                    return self.x.bad(&format!("rdf:{} cannot be a property", tag.local()));
                }
                local => format!("{RDF}{local}"),
            }
        } else {
            if tag.ns.is_empty() {
                return self.x.bad(&format!("the property <{}> has no namespace", tag.qname));
            }
            format!("{}{}", tag.ns, tag.local())
        };
        let predicate = Term::Iri(predicate);
        let (mut id, mut parse, mut resource, mut node_id, mut datatype) = (None, None, None, None, None);
        let mut properties: Vec<(Option<String>, &str)> = Vec::new();
        for a in &tag.attrs {
            let (slot, name) = match self.kind(a)? {
                Kind::Skip => continue,
                Kind::Id => (&mut id, "rdf:ID"),
                Kind::ParseType => (&mut parse, "rdf:parseType"),
                Kind::Resource => (&mut resource, "rdf:resource"),
                Kind::NodeId => (&mut node_id, "rdf:nodeID"),
                Kind::Datatype => (&mut datatype, "rdf:datatype"),
                Kind::About => return self.x.bad("rdf:about belongs on a node, not on a property"),
                Kind::Type => {
                    properties.push((None, &a.value));
                    continue;
                }
                Kind::Property(p) => {
                    properties.push((Some(p), &a.value));
                    continue;
                }
            };
            if slot.replace(a.value.as_str()).is_some() {
                return self.x.bad(&format!("{name} is given twice"));
            }
        }
        // the IRI of the statement itself, when the property has an rdf:ID
        let statement = match id {
            Some(id) => Some(Term::Iri(self.id(&scope, id)?)),
            None => None,
        };
        let object: Term;
        if let Some(parse) = parse {
            if resource.is_some() || node_id.is_some() || datatype.is_some() || !properties.is_empty() {
                return self.x.bad("a property with rdf:parseType takes no other attribute but rdf:ID");
            }
            match parse {
                "Resource" => {
                    object = self.fresh();
                    self.out(subject, &predicate, &object)?;
                    self.properties(&object, &scope)?;
                    return self.reify(statement, subject, &predicate, &object);
                }
                "Collection" => {
                    let mut head: Option<Term> = None;
                    let mut before: Option<Term> = None;
                    loop {
                        match self.x.next()? {
                            Event::Start(t) => {
                                let item = self.node(t, &scope)?;
                                let cell = self.fresh();
                                (self.emit)(&cell, &self.first, &item, None)?;
                                match &before {
                                    Some(b) => (self.emit)(b, &self.rest, &cell, None)?,
                                    None => head = Some(cell.clone()),
                                }
                                before = Some(cell);
                            }
                            Event::End => break,
                            Event::Space(..) => {}
                            Event::Text(t) if all_space(&t) => {}
                            Event::Text(_) => return self.x.bad("text inside a list; a list holds nodes"),
                            Event::Eof => return self.x.err("the file ends inside a list"),
                        }
                    }
                    object = match before {
                        Some(b) => {
                            (self.emit)(&b, &self.rest, &self.nil, None)?;
                            head.unwrap()
                        }
                        None => self.nil.clone(),
                    };
                }
                _ => {
                    // "Literal", and any other value, which the recommendation says to read as Literal
                    let value = self.x.literal_xml()?;
                    match self.x.next()? {
                        Event::End => {}
                        _ => return self.x.bad("expected the closing tag of the property"),
                    }
                    object = Term::Literal { value, datatype: format!("{RDF}XMLLiteral") };
                }
            }
        } else {
            let mut text = String::new();
            let mut inner: Option<Term> = None;
            loop {
                match self.x.next()? {
                    Event::Space(a, b) => {
                        if inner.is_none() {
                            text.push_str(&self.x.space(a, b));
                        }
                    }
                    Event::Text(t) => {
                        if inner.is_some() && !all_space(&t) {
                            return self.x.bad("text after the node of a property");
                        }
                        text.push_str(&t);
                    }
                    Event::Start(t) => {
                        if inner.is_some() {
                            return self.x.bad("a property holds one node; this is a second one (for several values, repeat the property)");
                        }
                        if !all_space(&text) {
                            return self.x.bad("a property holds text or a node, not both");
                        }
                        if resource.is_some() || node_id.is_some() || datatype.is_some() || !properties.is_empty() {
                            return self.x.bad("a property with a node inside takes no attribute but rdf:ID");
                        }
                        inner = Some(self.node(t, &scope)?);
                    }
                    Event::End => break,
                    Event::Eof => return self.x.err("the file ends inside a property"),
                }
            }
            if let Some(node) = inner {
                object = node;
            } else if resource.is_none() && node_id.is_none() && properties.is_empty() {
                object = match datatype {
                    Some(d) => Term::Literal { value: text, datatype: self.resolve(&scope, d)? },
                    None => Self::literal(text, &scope),
                };
            } else {
                if datatype.is_some() {
                    return self.x.bad("rdf:datatype goes with text, not with rdf:resource, rdf:nodeID or property attributes");
                }
                if !all_space(&text) {
                    return self.x.bad("a property with rdf:resource, rdf:nodeID or property attributes holds no text");
                }
                object = match (resource, node_id) {
                    (Some(_), Some(_)) => return self.x.bad("a property takes rdf:resource or rdf:nodeID, not both"),
                    (Some(r), None) => Term::Iri(self.resolve(&scope, r)?),
                    (None, Some(n)) => self.blank(n)?,
                    (None, None) => self.fresh(),
                };
                for (p, value) in properties {
                    match p {
                        None => {
                            let class = Term::Iri(self.resolve(&scope, value)?);
                            (self.emit)(&object, &self.rdf_type, &class, None)?;
                        }
                        Some(p) => self.out(&object, &Term::Iri(p), &Self::literal(value.to_string(), &scope))?,
                    }
                }
            }
        }
        self.out(subject, &predicate, &object)?;
        self.reify(statement, subject, &predicate, &object)
    }

    /// The four statements about a statement that has an rdf:ID.
    fn reify(&mut self, statement: Option<Term>, s: &Term, p: &Term, o: &Term) -> Result<(), String> {
        let st = match statement {
            Some(st) => st,
            None => return Ok(()),
        };
        self.out(&st, &Term::Iri(format!("{RDF}type")), &Term::Iri(format!("{RDF}Statement")))?;
        self.out(&st, &Term::Iri(format!("{RDF}subject")), s)?;
        self.out(&st, &Term::Iri(format!("{RDF}predicate")), p)?;
        self.out(&st, &Term::Iri(format!("{RDF}object")), o)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lines_of<R: Read>(src: R, base: Option<&str>) -> Result<Vec<String>, String> {
        let mut out = Vec::new();
        let mut emit = |s: &Term, p: &Term, o: &Term, _: Option<&Term>| -> Result<(), String> {
            let mut l = String::new();
            for t in [s, p, o] {
                t.write(&mut l);
                l.push(' ');
            }
            l.push('.');
            out.push(l);
            Ok(())
        };
        read(src, base, true, &mut Notes::default(), &mut emit)?;
        Ok(out)
    }

    fn xml(text: &str) -> Result<Vec<String>, String> {
        lines_of(text.as_bytes(), Some("http://base/dir/file"))
    }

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

    const HEAD: &str = "xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\" xmlns:e=\"http://e/\"";

    const DOC: &str = r##"<?xml version="1.0" encoding="UTF-8"?>
<!-- an ontology as an editor writes it -->
<!DOCTYPE rdf:RDF [
    <!ENTITY owl "http://www.w3.org/2002/07/owl#" >
    <!ENTITY e "http://e/" >
    <!ENTITY both "&e;x &amp; &#38;#38; y" >
]>
<rdf:RDF xmlns:rdf="http://www.w3.org/1999/02/22-rdf-syntax-ns#" xmlns:owl="&owl;" xmlns:e="http://e/"
         xml:base="http://e/onto" xml:lang="EN">
  <owl:Class rdf:about="&e;A" e:note="a &lt; b">
    <e:label>First &amp; <![CDATA[<last>]]></e:label>
    <e:label xml:lang="">plain</e:label>
    <e:n rdf:datatype="http://www.w3.org/2001/XMLSchema#integer">7</e:n>
    <e:sub rdf:resource="#B"/>
    <e:both>&both;</e:both>
    <e:empty/>
    <e:same rdf:resource=""/>
  </owl:Class>
  <rdf:Description rdf:ID="B">
    <e:has rdf:parseType="Resource"><e:p>1</e:p></e:has>
    <e:list rdf:parseType="Collection"><rdf:Description rdf:about="x"/><e:T/></e:list>
    <e:xml rdf:parseType="Literal">a <e:b q="1" xml:lang="fr">c</e:b><br/></e:xml>
    <e:node><e:T rdf:nodeID="n1" e:k="v"/></e:node>
    <rdf:li>one</rdf:li>
    <rdf:li rdf:ID="st" rdf:nodeID="genid7"/>
    <e:short e:k="w"/>
  </rdf:Description>
</rdf:RDF>
"##;

    #[test]
    fn reads_rdf_xml() {
        let got = lines_of(DOC.as_bytes(), None).unwrap();
        let r = "http://www.w3.org/1999/02/22-rdf-syntax-ns#";
        let want = vec![
            format!("<http://e/A> <{r}type> <http://www.w3.org/2002/07/owl#Class> ."),
            "<http://e/A> <http://e/note> \"a < b\"@en .".to_string(),
            "<http://e/A> <http://e/label> \"First & <last>\"@en .".to_string(),
            "<http://e/A> <http://e/label> \"plain\" .".to_string(),
            "<http://e/A> <http://e/n> \"7\"^^<http://www.w3.org/2001/XMLSchema#integer> .".to_string(),
            "<http://e/A> <http://e/sub> <http://e/onto#B> .".to_string(),
            "<http://e/A> <http://e/both> \"http://e/x & & y\"@en .".to_string(),
            "<http://e/A> <http://e/empty> \"\"@en .".to_string(),
            "<http://e/A> <http://e/same> <http://e/onto> .".to_string(),
            "<http://e/onto#B> <http://e/has> _:genid1 .".to_string(),
            "_:genid1 <http://e/p> \"1\"@en .".to_string(),
            format!("_:genid2 <{r}first> <http://e/x> ."),
            format!("_:genid3 <{r}type> <http://e/T> ."),
            format!("_:genid4 <{r}first> _:genid3 ."),
            format!("_:genid2 <{r}rest> _:genid4 ."),
            format!("_:genid4 <{r}rest> <{r}nil> ."),
            "<http://e/onto#B> <http://e/list> _:genid2 .".to_string(),
            format!("<http://e/onto#B> <http://e/xml> \"a <e:b xmlns:e=\\\"http://e/\\\" q=\\\"1\\\" xml:lang=\\\"fr\\\">c</e:b><br></br>\"^^<{r}XMLLiteral> ."),
            format!("_:n1 <{r}type> <http://e/T> ."),
            "_:n1 <http://e/k> \"v\"@en .".to_string(),
            "<http://e/onto#B> <http://e/node> _:n1 .".to_string(),
            format!("<http://e/onto#B> <{r}_1> \"one\"@en ."),
            format!("<http://e/onto#B> <{r}_2> _:genid_7 ."),
            format!("<http://e/onto#st> <{r}type> <{r}Statement> ."),
            format!("<http://e/onto#st> <{r}subject> <http://e/onto#B> ."),
            format!("<http://e/onto#st> <{r}predicate> <{r}_2> ."),
            format!("<http://e/onto#st> <{r}object> _:genid_7 ."),
            "_:genid5 <http://e/k> \"w\"@en .".to_string(),
            "<http://e/onto#B> <http://e/short> _:genid5 .".to_string(),
        ];
        assert_eq!(got, want);
        assert_eq!(lines_of(Slow(DOC.as_bytes()), None).unwrap(), want);
        // a file without rdf:RDF, in ISO-8859-1, with Windows line ends
        let mut latin = format!("<?xml version='1.0' encoding='ISO-8859-1'?>\r\n<e:T {HEAD} rdf:about='t'>\r\n<e:p>caf").into_bytes();
        latin.extend_from_slice(b"\xe9\r\nx</e:p></e:T>\r\n");
        assert_eq!(lines_of(&latin[..], Some("http://b/")).unwrap(), vec![
            format!("<http://b/t> <{r}type> <http://e/T> ."),
            "<http://b/t> <http://e/p> \"caf\u{e9}\\nx\" .".to_string(),
        ]);
    }

    #[test]
    fn says_where() {
        for (doc, place, what) in [
            (format!("<rdf:RDF {HEAD}>\n<e:T>\n</rdf:RDF>"), "line 3, column 1", "closes <e:T>"),
            (format!("<rdf:RDF {HEAD}>\n<e:T><e:p>a</e:q></e:T></rdf:RDF>"), "line 2, column 12", "closes <e:p>"),
            (format!("<rdf:RDF {HEAD}>\n <f:T/></rdf:RDF>"), "line 2, column 2", "prefix f: is not declared"),
            (format!("<rdf:RDF {HEAD}>\n<e:T e:p=\"a&b\"/></rdf:RDF>"), "line 2, column 12", "& must begin a reference"),
            (format!("<rdf:RDF {HEAD}>\n<e:T><e:p>&nope;</e:p></e:T></rdf:RDF>"), "line 2, column 11", "&nope; is not declared"),
            (format!("<rdf:RDF {HEAD}>\n<e:T rdf:about=\"a\" rdf:nodeID=\"b\"/></rdf:RDF>"), "line 2, column 1", "not two"),
            (format!("<rdf:RDF {HEAD}>\n<e:T rdf:ID=\"a\"/>\n  <e:T rdf:ID=\"a\"/></rdf:RDF>"), "line 3, column 3", "used twice"),
            (format!("<rdf:RDF {HEAD}>\n<e:T><e:p>x<e:T/></e:p></e:T></rdf:RDF>"), "line 2, column 12", "text or a node, not both"),
            (format!("<rdf:RDF {HEAD}>\n<e:T><e:p><e:T/><e:T/></e:p></e:T></rdf:RDF>"), "line 2, column 17", "a second one"),
            (format!("<rdf:RDF {HEAD}>\n<e:T about2=\"x\"/></rdf:RDF>"), "line 2, column 1", "has no namespace"),
            (format!("<rdf:RDF {HEAD}>\n<e:T><rdf:Description/></e:T></rdf:RDF>"), "line 2, column 6", "cannot be a property"),
            (format!("<rdf:RDF {HEAD}>\n<e:T></rdf:RDF>\n"), "line 2, column 6", "closes <e:T>"),
            (format!("<rdf:RDF {HEAD}>\n<e:T>"), "line 2, column 6", "the file ends inside <e:T>"),
            (format!("<rdf:RDF {HEAD}/>\n<e:T/>"), "line 2, column 1", "a second element"),
            (format!("<rdf:RDF {HEAD}>\n<e:T e:p=\"1\" e:p=\"2\"/></rdf:RDF>"), "line 2, column 1", "given twice"),
            ("<html>\n<body>a page</body></html>".to_string(), "line 1, column 1", "does not look like RDF/XML"),
            ("plain words".to_string(), "line 1, column 1", "text outside"),
            ("".to_string(), "line 1, column 1", "holds no element"),
        ] {
            let e = xml(&doc).unwrap_err();
            assert!(e.contains(place) && e.contains(what), "{doc:?} gave {e}");
        }
        let e = lines_of(format!("<e:T {HEAD} rdf:about=\"rel\"/>").as_bytes(), None).unwrap_err();
        assert!(e.contains("no base IRI"), "{e}");
        let owl = "<Ontology xmlns=\"http://www.w3.org/2002/07/owl#\" ontologyIRI=\"http://e/o\"><Declaration><Class IRI=\"#A\"/></Declaration></Ontology>";
        assert!(xml(owl).unwrap_err().contains("looks like OWL/XML"));
        let utf16 = b"\xFF\xFE<\0r\0";
        assert!(lines_of(&utf16[..], None).unwrap_err().contains("UTF-16"));
    }

    #[test]
    fn keeps_and_notes() {
        let doc = format!("<rdf:RDF {HEAD}>\n<e:T rdf:about=\"http://e/a b\">\n<e:p rdf:resource=\"http://e/x|y\"/></e:T></rdf:RDF>");
        let mut notes = Notes::default();
        let mut n = 0;
        read(doc.as_bytes(), None, false, &mut notes, &mut |_, _, _, _| { n += 1; Ok(()) }).unwrap();
        assert_eq!((n, notes.count), (2, 2));
        assert_eq!(notes.first.iter().map(|(l, _)| *l).collect::<Vec<_>>(), vec![2, 3]);
        assert!(notes.first[0].1.contains("<http://e/a b> holds a blank"));
        let e = read(doc.as_bytes(), None, true, &mut Notes::default(), &mut |_, _, _, _| Ok(())).unwrap_err();
        assert!(e.contains("line 2, column 1") && e.contains("holds a blank"), "{e}");
        let never = format!("<e:T {HEAD} rdf:about=\"http://e/a&lt;b\"/>");
        assert!(read(never.as_bytes(), None, false, &mut Notes::default(), &mut |_, _, _, _| Ok(())).is_err());
    }

    #[test]
    fn entities_are_bounded() {
        // an entity that names itself, entities that multiply, and an entity kept in another file
        let own = format!("<!DOCTYPE x [<!ENTITY a \"&b;\"><!ENTITY b \"&a;\">]><e:T {HEAD}><e:p>&a;</e:p></e:T>");
        assert!(xml(&own).unwrap_err().contains("leads to itself"));
        let mut many = String::from("<!DOCTYPE x [<!ENTITY a0 \"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\">");
        for k in 1..12 {
            many.push_str(&format!("<!ENTITY a{k} \"&a{};&a{};&a{};&a{};&a{};&a{};&a{};&a{};\">", k - 1, k - 1, k - 1, k - 1, k - 1, k - 1, k - 1, k - 1));
        }
        many.push_str(&format!("]><e:T {HEAD}><e:p>&a11;</e:p></e:T>"));
        // 64 * 8^11 bytes, 550 GB, if it were built
        assert!(xml(&many).unwrap_err().contains("far more text"));
        let outside = format!("<!DOCTYPE x [<!ENTITY f SYSTEM \"file:///etc/passwd\">]><e:T {HEAD}><e:p>&f;</e:p></e:T>");
        assert!(xml(&outside).unwrap_err().contains("kept in another file"));
        let markup = format!("<!DOCTYPE x [<!ENTITY m \"<e:q/>\">]><e:T {HEAD}><e:p>&m;</e:p></e:T>");
        assert!(xml(&markup).unwrap_err().contains("holds elements"));
    }

    #[test]
    fn reads_in_pieces() {
        let mut doc = format!("<rdf:RDF {HEAD}>\n");
        let mut n = 0u64;
        while doc.len() < 3 * CHUNK + 1000 {
            doc.push_str(&format!("<e:T rdf:about=\"http://e/s{n}\"><e:p>text {n}</e:p><e:q rdf:resource=\"http://e/o{n}\"/></e:T>\n"));
            n += 1;
        }
        doc.push_str(&format!("<e:T><e:long>{}</e:long></e:T>\n", "x".repeat(CHUNK + 17)));
        let mut count = 0u64;
        let mut longest = 0usize;
        let mut emit = |_: &Term, _: &Term, o: &Term, _: Option<&Term>| -> Result<(), String> {
            count += 1;
            if let Term::Literal { value, .. } = o {
                longest = longest.max(value.len());
            }
            Ok(())
        };
        let good = format!("{doc}</rdf:RDF>\n");
        let lines = read(good.as_bytes(), None, true, &mut Notes::default(), &mut emit).unwrap();
        assert_eq!((count, longest, lines), (3 * n + 2, CHUNK + 17, n + 3));
        doc.push_str("  <e:T><e:p></e:T>\n");
        let e = read(doc.as_bytes(), None, true, &mut Notes::default(), &mut |_, _, _, _| Ok(())).unwrap_err();
        assert!(e.contains(&format!("line {}, column 13", n + 3)), "{e}");
        let mut seen = 0;
        let mut stop = |_: &Term, _: &Term, _: &Term, _: Option<&Term>| -> Result<(), String> {
            seen += 1;
            if seen == 5 { Err(STOP.to_string()) } else { Ok(()) }
        };
        assert!(read(good.as_bytes(), None, true, &mut Notes::default(), &mut stop).is_ok());
        assert_eq!(seen, 5);
    }
}
