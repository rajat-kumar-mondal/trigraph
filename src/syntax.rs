// Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later
//! SPARQL 1.1 query and update text to a syntax tree, following the grammar of the recommendation (section 19.8).
//!
//! The tree is close to the algebra of section 18: a group holds its elements and its FILTERs, simple property paths
//! are already triple patterns, blank nodes in patterns are variables with a name no query can write (".b1").

use std::collections::HashMap;

use crate::sparql::{Agg, Expr, Op, PTerm};
use crate::term::{Term, XSD};

pub const RDF: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#";

// ---------------------------------------------------------------- the tree

#[derive(Debug, Clone)]
pub enum Path {
    Link(Term),
    Inv(Box<Path>),
    Seq(Vec<Path>),
    Alt(Vec<Path>),
    /// '?', '*' or '+'
    Mod(Box<Path>, char),
    /// a negated property set: each IRI with "is inverse"
    Neg(Vec<(Term, bool)>),
}

#[derive(Debug, Clone)]
pub enum Item {
    T([PTerm; 3]),
    P(PTerm, Path, PTerm),
}

#[derive(Debug, Clone)]
pub enum Node {
    /// elements in their order, and the FILTERs of the group
    Group(Vec<Node>, Vec<Expr>),
    Bgp(Vec<Item>),
    /// the optional part (its own FILTERs taken out) and the condition they make
    Optional(Box<Node>, Option<Expr>),
    Minus(Box<Node>),
    Graph(PTerm, Box<Node>),
    Union(Vec<Node>),
    Bind(usize, Expr),
    /// variables, and rows of values (None: UNDEF)
    Values(Vec<usize>, Vec<Vec<Option<Term>>>),
    Sub(Box<Ast>),
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Form {
    Select,
    Ask,
    Construct,
    Describe,
}

#[derive(Debug, Clone)]
pub struct Ast {
    pub form: Form,
    pub distinct: bool,
    pub reduced: bool,
    /// the SELECT list: variable and, for (expr AS ?v), the expression. None for SELECT *
    pub items: Option<Vec<(usize, Option<Expr>)>>,
    pub from: Vec<String>,
    pub from_named: Vec<String>,
    pub pattern: Node,
    /// GROUP BY: expression and, for (expr AS ?v), the variable
    pub group: Vec<(Expr, Option<usize>)>,
    pub having: Vec<Expr>,
    /// ORDER BY: expression, descending
    pub order: Vec<(Expr, bool)>,
    pub limit: Option<usize>,
    pub offset: usize,
    /// a VALUES block after the query
    pub values: Option<Node>,
    /// CONSTRUCT template
    pub template: Vec<[PTerm; 3]>,
    /// DESCRIBE targets; None for DESCRIBE *
    pub describe: Option<Vec<PTerm>>,
    /// every variable of the query text, by number; filled in the outermost query only
    pub vars: Vec<String>,
    /// the BASE in force at the end of the prologue ("" when none); filled in the outermost query only
    pub base: String,
    /// the PREFIX lines of the query, as (name, namespace) by name; filled in the outermost query only
    pub prefixes: Vec<(String, String)>,
}

// ---------------------------------------------------------------- the tree of an update

/// Triples of a template or of data that go to one graph. `graph`: None where the text names none (the default
/// graph, or the graph of WITH).
#[derive(Debug, Clone)]
pub struct Quads {
    pub graph: Option<PTerm>,
    pub triples: Vec<[PTerm; 3]>,
}

/// The graphs an operation names.
#[derive(Debug, Clone, PartialEq)]
pub enum Target {
    Default,
    Graph(String),
    /// every named graph
    Named,
    /// every named graph and the default graph
    All,
}

/// One operation of a SPARQL 1.1 Update request (section 3 of the recommendation).
#[derive(Debug, Clone)]
pub enum Change {
    InsertData(Vec<Quads>),
    DeleteData(Vec<Quads>),
    /// DELETE and INSERT with WHERE; DELETE WHERE is this with its pattern as the DELETE template
    Modify { with: Option<String>, delete: Vec<Quads>, insert: Vec<Quads>, using: Vec<String>, using_named: Vec<String>, pattern: Node },
    Load { silent: bool, from: String, into: Option<String> },
    /// CLEAR and DROP: a graph is there as long as it holds a statement, so both do the same
    Clear { silent: bool, target: Target },
    Create { silent: bool, graph: String },
    /// ADD ('A'), MOVE ('M') or COPY ('C')
    Transfer { kind: char, silent: bool, from: Target, to: Target },
}

#[derive(Debug, Clone)]
pub struct Operation {
    pub change: Change,
    /// every variable of the operation's text, by number
    pub vars: Vec<String>,
    /// the BASE in force
    pub base: String,
}

// ---------------------------------------------------------------- tokens

#[derive(Debug, Clone, PartialEq)]
enum Tok {
    Iri(String),
    PName(String, String),
    BNode(String),
    Var(String),
    Lang(String),
    Int(String),
    Dec(String),
    Dbl(String),
    Str(String),
    Name(String),
    Op(&'static str),
    Eof,
}

struct Lexed {
    tok: Tok,
    pos: usize,
    end: usize,
}

fn is_base(c: char) -> bool {
    c.is_alphabetic()
}

fn is_u(c: char) -> bool {
    is_base(c) || c == '_'
}

fn is_ch(c: char) -> bool {
    is_u(c) || c.is_ascii_digit() || c == '-' || c == '\u{b7}' || ('\u{300}'..='\u{36f}').contains(&c)
        || c == '\u{203f}' || c == '\u{2040}'
}

fn hex(s: &[char]) -> Option<char> {
    let mut n = 0u32;
    for c in s {
        n = n * 16 + c.to_digit(16)?;
    }
    char::from_u32(n)
}

/// \uXXXX and \UXXXXXXXX in an IRI.
fn unescape_u(raw: &[char]) -> Result<String, String> {
    let mut out = String::new();
    let mut i = 0;
    while i < raw.len() {
        if raw[i] == '\\' {
            let n = if raw.get(i + 1) == Some(&'u') { 4 } else { 8 };
            let c = raw.get(i + 2..i + 2 + n).and_then(hex).ok_or("bad \\u escape in an IRI")?;
            out.push(c);
            i += 2 + n;
        } else {
            out.push(raw[i]);
            i += 1;
        }
    }
    Ok(out)
}

fn exp_len(s: &[char], j: usize) -> usize {
    if !matches!(s.get(j), Some('e' | 'E')) {
        return 0;
    }
    let mut k = j + 1;
    if matches!(s.get(k), Some('+' | '-')) {
        k += 1;
    }
    let digits = k;
    while s.get(k).is_some_and(|d| d.is_ascii_digit()) {
        k += 1;
    }
    if k > digits { k - j } else { 0 }
}

const OPS2: [&str; 6] = ["^^", "&&", "||", "!=", "<=", ">="];
const OPS1: [&str; 20] = ["=", "<", ">", "!", "+", "-", "*", "/", "|", "^", "?", ".", ",", ";", "(", ")", "{", "}", "[", "]"];
const PLX: &str = "_~.-!$&'()*+,;=/?#@%";

fn location(s: &[char], pos: usize) -> String {
    let pos = pos.min(s.len());
    let line = s[..pos].iter().filter(|c| **c == '\n').count() + 1;
    let col = pos - s[..pos].iter().rposition(|c| *c == '\n').map(|k| k + 1).unwrap_or(0) + 1;
    format!("line {line}, column {col}")
}

fn lex(s: &[char]) -> Result<Vec<Lexed>, String> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < s.len() {
        let c = s[i];
        if c == ' ' || c == '\t' || c == '\r' || c == '\n' {
            i += 1;
            continue;
        }
        if c == '#' {
            while i < s.len() && s[i] != '\n' && s[i] != '\r' {
                i += 1;
            }
            continue;
        }
        let start = i;
        let mut push = |tok: Tok, end: usize| out.push(Lexed { tok, pos: start, end });
        if c == '<' {
            let mut j = i + 1;
            let mut closed = false;
            while j < s.len() {
                let d = s[j];
                if d == '>' {
                    closed = true;
                    break;
                }
                if d == '\\' && matches!(s.get(j + 1), Some('u' | 'U')) {
                    j += 2;
                    continue;
                }
                if matches!(d, '<' | '"' | '{' | '}' | '|' | '^' | '`' | '\\') || (d as u32) <= 0x20 {
                    break;
                }
                j += 1;
            }
            if closed {
                push(Tok::Iri(unescape_u(&s[i + 1..j])?), j + 1);
                i = j + 1;
                continue;
            }
        }
        if c == '_' && s.get(i + 1) == Some(&':') && s.get(i + 2).is_some_and(|d| is_u(*d) || d.is_ascii_digit()) {
            let mut j = i + 3;
            while j < s.len() && (is_ch(s[j]) || s[j] == '.') {
                j += 1;
            }
            while s[j - 1] == '.' {
                j -= 1;
            }
            push(Tok::BNode(s[i + 2..j].iter().collect()), j);
            i = j;
            continue;
        }
        // a prefixed name: an optional prefix, a colon, an optional local part
        {
            let mut j = i;
            if is_base(c) {
                j += 1;
                while j < s.len() && (is_ch(s[j]) || s[j] == '.') {
                    j += 1;
                }
                while j > i + 1 && s[j - 1] == '.' {
                    j -= 1;
                }
            }
            if s.get(j) == Some(&':') {
                let prefix: String = s[i..j].iter().collect();
                let mut k = j + 1;
                let mut local = String::new();
                let mut dots = 0; // dots at the end are not part of the name
                while k < s.len() {
                    let d = s[k];
                    let first = k == j + 1;
                    if d == '%' && s.get(k + 1).is_some_and(|x| x.is_ascii_hexdigit()) && s.get(k + 2).is_some_and(|x| x.is_ascii_hexdigit()) {
                        local.extend(&s[k..k + 3]);
                        k += 3;
                        dots = 0;
                    } else if d == '\\' && s.get(k + 1).is_some_and(|x| PLX.contains(*x)) {
                        local.push(s[k + 1]);
                        k += 2;
                        dots = 0;
                    } else if is_u(d) || d == ':' || d.is_ascii_digit() || (!first && is_ch(d)) {
                        local.push(d);
                        k += 1;
                        dots = 0;
                    } else if !first && d == '.' {
                        local.push(d);
                        k += 1;
                        dots += 1;
                    } else {
                        break;
                    }
                }
                k -= dots;
                local.truncate(local.len() - dots);
                push(Tok::PName(prefix, local), k);
                i = k;
                continue;
            }
        }
        if (c == '?' || c == '$') && s.get(i + 1).is_some_and(|d| is_u(*d) || d.is_ascii_digit()) {
            let mut j = i + 1;
            while j < s.len() && (is_u(s[j]) || s[j].is_ascii_digit() || s[j] == '\u{b7}' || ('\u{300}'..='\u{36f}').contains(&s[j])
                || s[j] == '\u{203f}' || s[j] == '\u{2040}') {
                j += 1;
            }
            push(Tok::Var(s[i + 1..j].iter().collect()), j);
            i = j;
            continue;
        }
        if c == '@' && s.get(i + 1).is_some_and(|d| d.is_ascii_alphabetic()) {
            let mut j = i + 1;
            while j < s.len() && s[j].is_ascii_alphabetic() {
                j += 1;
            }
            while s.get(j) == Some(&'-') && s.get(j + 1).is_some_and(|d| d.is_ascii_alphanumeric()) {
                j += 1;
                while j < s.len() && s[j].is_ascii_alphanumeric() {
                    j += 1;
                }
            }
            push(Tok::Lang(s[i + 1..j].iter().collect::<String>().to_lowercase()), j);
            i = j;
            continue;
        }
        if c.is_ascii_digit() || (c == '.' && s.get(i + 1).is_some_and(|d| d.is_ascii_digit())) {
            let mut j = i;
            while j < s.len() && s[j].is_ascii_digit() {
                j += 1;
            }
            let mut kind = 0;
            if s.get(j) == Some(&'.') {
                let mut k = j + 1;
                while k < s.len() && s[k].is_ascii_digit() {
                    k += 1;
                }
                // "1." is the integer 1 and a full stop, unless an exponent follows
                if k > j + 1 || exp_len(s, k) > 0 {
                    kind = 1;
                    j = k;
                }
            }
            let e = exp_len(s, j);
            if e > 0 {
                kind = 2;
                j += e;
            }
            let text: String = s[i..j].iter().collect();
            push(match kind { 0 => Tok::Int(text), 1 => Tok::Dec(text), _ => Tok::Dbl(text) }, j);
            i = j;
            continue;
        }
        if c == '"' || c == '\'' {
            let long = s.get(i + 1) == Some(&c) && s.get(i + 2) == Some(&c);
            let mut j = if long { i + 3 } else { i + 1 };
            let mut v = String::new();
            loop {
                let Some(&d) = s.get(j) else { return Err(format!("unfinished string at {}", location(s, start))) };
                if d == '\\' {
                    let e = *s.get(j + 1).ok_or("unfinished string")?;
                    j += 2;
                    match e {
                        't' => v.push('\t'),
                        'b' => v.push('\u{8}'),
                        'n' => v.push('\n'),
                        'r' => v.push('\r'),
                        'f' => v.push('\u{c}'),
                        '\\' | '"' | '\'' => v.push(e),
                        'u' | 'U' => {
                            let n = if e == 'u' { 4 } else { 8 };
                            v.push(s.get(j..j + n).and_then(hex).ok_or("bad \\u escape in a string")?);
                            j += n;
                        }
                        x => return Err(format!("unknown escape \\{x} in a string")),
                    }
                    continue;
                }
                if long {
                    if d == c && s.get(j + 1) == Some(&c) && s.get(j + 2) == Some(&c) {
                        j += 3;
                        break;
                    }
                } else if d == c {
                    j += 1;
                    break;
                } else if d == '\n' || d == '\r' {
                    return Err(format!("unfinished string at {}", location(s, start)));
                }
                v.push(d);
                j += 1;
            }
            push(Tok::Str(v), j);
            i = j;
            continue;
        }
        if c.is_ascii_alphabetic() || c == '_' {
            let mut j = i + 1;
            while j < s.len() && (s[j].is_ascii_alphanumeric() || s[j] == '_') {
                j += 1;
            }
            push(Tok::Name(s[i..j].iter().collect()), j);
            i = j;
            continue;
        }
        if let Some(&d) = s.get(i + 1) {
            if let Some(p) = OPS2.iter().find(|p| p.starts_with(c) && p.ends_with(d)) {
                push(Tok::Op(*p), i + 2);
                i += 2;
                continue;
            }
        }
        match OPS1.iter().find(|p| p.starts_with(c)) {
            Some(p) => {
                push(Tok::Op(*p), i + 1);
                i += 1;
            }
            None => return Err(format!("unexpected {c:?} at {}", location(s, i))),
        }
    }
    out.push(Lexed { tok: Tok::Eof, pos: s.len(), end: s.len() });
    Ok(out)
}

// ---------------------------------------------------------------- IRIs

fn absolute(iri: &str) -> bool {
    let mut cs = iri.chars();
    if !cs.next().is_some_and(|c| c.is_ascii_alphabetic()) {
        return false;
    }
    for c in cs {
        if c == ':' {
            return true;
        }
        if !(c.is_ascii_alphanumeric() || c == '+' || c == '.' || c == '-') {
            return false;
        }
    }
    false
}

fn remove_dots(path: &str) -> String {
    let mut out: Vec<&str> = Vec::new();
    let parts: Vec<&str> = path.split('/').collect();
    for (k, p) in parts.iter().enumerate() {
        let last = k == parts.len() - 1;
        match *p {
            "." => {
                if last {
                    out.push("");
                }
            }
            ".." => {
                if out.len() > 1 {
                    out.pop();
                }
                if last {
                    out.push("");
                }
            }
            x => out.push(x),
        }
    }
    out.join("/")
}

/// A reference resolved against a base IRI (RFC 3986, section 5.2).
pub fn resolve(base: &str, r: &str) -> String {
    if absolute(r) || base.is_empty() {
        return r.to_string();
    }
    let (b_nofrag, _) = base.split_once('#').unwrap_or((base, ""));
    if r.is_empty() {
        return b_nofrag.to_string();
    }
    if r.starts_with('#') {
        return format!("{b_nofrag}{r}");
    }
    let (b_noquery, _) = b_nofrag.split_once('?').unwrap_or((b_nofrag, ""));
    if r.starts_with('?') {
        return format!("{b_noquery}{r}");
    }
    let scheme_end = base.find(':').map(|k| k + 1).unwrap_or(0);
    let scheme = &base[..scheme_end];
    if let Some(rest) = r.strip_prefix("//") {
        return format!("{scheme}//{rest}");
    }
    let after = &b_noquery[scheme_end..];
    let (authority, path) = match after.strip_prefix("//") {
        Some(x) => match x.find('/') {
            Some(k) => (&after[..k + 2], &x[k..]),
            None => (after, ""),
        },
        None => ("", after),
    };
    // the reference's own path, and what follows it
    let cut = r.find(['?', '#']).unwrap_or(r.len());
    let (rpath, rtail) = r.split_at(cut);
    let merged = if rpath.starts_with('/') {
        rpath.to_string()
    } else if path.is_empty() {
        format!("/{rpath}")
    } else {
        format!("{}{rpath}", &path[..path.rfind('/').map(|k| k + 1).unwrap_or(0)])
    };
    format!("{scheme}{authority}{}{rtail}", remove_dots(&merged))
}

// ---------------------------------------------------------------- the parser

fn arity(name: &str) -> Option<(usize, usize)> {
    Some(match name {
        "STR" | "LANG" | "DATATYPE" | "IRI" | "URI" | "ABS" | "CEIL" | "FLOOR" | "ROUND" | "STRLEN" | "UCASE" | "LCASE"
        | "ENCODE_FOR_URI" | "YEAR" | "MONTH" | "DAY" | "HOURS" | "MINUTES" | "SECONDS" | "TIMEZONE" | "TZ" | "MD5"
        | "SHA1" | "SHA256" | "SHA384" | "SHA512" | "ISIRI" | "ISURI" | "ISBLANK" | "ISLITERAL" | "ISNUMERIC"
        | "BOUND" => (1, 1),
        "LANGMATCHES" | "CONTAINS" | "STRSTARTS" | "STRENDS" | "STRBEFORE" | "STRAFTER" | "STRLANG" | "STRDT"
        | "SAMETERM" => (2, 2),
        "SUBSTR" | "REGEX" => (2, 3),
        "REPLACE" => (3, 4),
        "IF" => (3, 3),
        "NOW" | "UUID" | "STRUUID" | "RAND" => (0, 0),
        "BNODE" => (0, 1),
        "CONCAT" | "COALESCE" => (0, usize::MAX),
        _ => return None,
    })
}

fn is_aggregate(name: &str) -> bool {
    matches!(name, "COUNT" | "SUM" | "MIN" | "MAX" | "AVG" | "SAMPLE" | "GROUP_CONCAT")
}

struct Parser<'a> {
    src: &'a [char],
    t: Vec<Lexed>,
    i: usize,
    vars: Vec<String>,
    prefixes: HashMap<String, String>,
    base: String,
    fresh: usize,
    /// a blank node label and the basic graph pattern that uses it
    labels: HashMap<String, usize>,
    block: usize,
    agg_ok: bool,
    /// the time NOW() gives, fixed when it is first asked for
    now: Option<String>,
}

type R<T> = Result<T, String>;

impl Parser<'_> {
    // ------------------------------------------------------------ cursor

    fn peek(&self) -> &Tok {
        &self.t[self.i.min(self.t.len() - 1)].tok
    }

    fn peek_at(&self, k: usize) -> &Tok {
        &self.t[(self.i + k).min(self.t.len() - 1)].tok
    }

    fn next(&mut self) -> Tok {
        let t = self.peek().clone();
        self.i = (self.i + 1).min(self.t.len() - 1);
        t
    }

    fn err<T>(&self, message: impl AsRef<str>) -> R<T> {
        let pos = self.t[self.i.min(self.t.len() - 1)].pos;
        Err(format!("{} at {}", message.as_ref(), location(self.src, pos)))
    }

    fn found(&self) -> String {
        match self.peek() {
            Tok::Eof => "end of query".into(),
            Tok::Iri(i) => format!("<{i}>"),
            Tok::PName(p, l) => format!("{p}:{l}"),
            Tok::BNode(b) => format!("_:{b}"),
            Tok::Var(v) => format!("?{v}"),
            Tok::Lang(l) => format!("@{l}"),
            Tok::Int(n) | Tok::Dec(n) | Tok::Dbl(n) => n.clone(),
            Tok::Str(s) => format!("{s:?}"),
            Tok::Name(n) => n.clone(),
            Tok::Op(p) => format!("'{p}'"),
        }
    }

    fn kw_at(&self, k: usize, word: &str) -> bool {
        matches!(self.peek_at(k), Tok::Name(n) if n.eq_ignore_ascii_case(word))
    }

    fn kw(&self, word: &str) -> bool {
        self.kw_at(0, word)
    }

    fn accept_kw(&mut self, word: &str) -> bool {
        let yes = self.kw(word);
        if yes {
            self.i += 1;
        }
        yes
    }

    fn expect_kw(&mut self, word: &str) -> R<()> {
        if self.accept_kw(word) { Ok(()) } else { self.err(format!("expected {word}, found {}", self.found())) }
    }

    fn op_at(&self, k: usize, p: &str) -> bool {
        matches!(self.peek_at(k), Tok::Op(x) if *x == p)
    }

    fn op(&self, p: &str) -> bool {
        self.op_at(0, p)
    }

    fn accept_op(&mut self, p: &str) -> bool {
        let yes = self.op(p);
        if yes {
            self.i += 1;
        }
        yes
    }

    fn expect_op(&mut self, p: &str) -> R<()> {
        if self.accept_op(p) { Ok(()) } else { self.err(format!("expected '{p}', found {}", self.found())) }
    }

    fn var(&mut self, name: &str) -> usize {
        match self.vars.iter().position(|v| v == name) {
            Some(k) => k,
            None => {
                self.vars.push(name.to_string());
                self.vars.len() - 1
            }
        }
    }

    fn fresh_var(&mut self) -> PTerm {
        self.fresh += 1;
        let name = format!(".b{}", self.fresh);
        PTerm::Var(self.var(&name))
    }

    /// The upper-case word at the cursor, when it is a name.
    fn word(&self) -> Option<String> {
        match self.peek() {
            Tok::Name(n) => Some(n.to_ascii_uppercase()),
            _ => None,
        }
    }

    // ------------------------------------------------------------ prologue and IRIs

    fn prologue(&mut self) -> R<()> {
        loop {
            if self.accept_kw("BASE") {
                let Tok::Iri(i) = self.next() else { return self.err("BASE needs an IRI") };
                self.base = resolve(&self.base, &i);
            } else if self.accept_kw("PREFIX") {
                let prefix = match self.next() {
                    Tok::PName(p, l) if l.is_empty() => p,
                    _ => return self.err("PREFIX needs a name ending in a colon"),
                };
                let Tok::Iri(i) = self.next() else { return self.err("PREFIX needs an IRI") };
                let iri = resolve(&self.base, &i);
                self.prefixes.insert(prefix, iri);
            } else {
                return Ok(());
            }
        }
    }

    fn is_iri_at(&self, k: usize) -> bool {
        matches!(self.peek_at(k), Tok::Iri(_) | Tok::PName(..))
    }

    fn is_iri(&self) -> bool {
        self.is_iri_at(0)
    }

    fn iri(&mut self) -> R<String> {
        match self.peek().clone() {
            Tok::Iri(i) => {
                self.i += 1;
                Ok(resolve(&self.base, &i))
            }
            Tok::PName(p, l) => match self.prefixes.get(&p) {
                Some(ns) => {
                    let full = format!("{ns}{l}");
                    self.i += 1;
                    Ok(full)
                }
                None => self.err(format!("the prefix {p}: is not declared")),
            },
            _ => self.err(format!("expected an IRI, found {}", self.found())),
        }
    }

    // ------------------------------------------------------------ terms

    fn is_number_at(&self, k: usize) -> bool {
        matches!(self.peek_at(k), Tok::Int(_) | Tok::Dec(_) | Tok::Dbl(_))
    }

    /// A sign written right before a number: "-5", not "- 5".
    fn number_adjacent(&self) -> bool {
        let a = &self.t[self.i.min(self.t.len() - 1)];
        let b = &self.t[(self.i + 1).min(self.t.len() - 1)];
        matches!(a.tok, Tok::Op("+") | Tok::Op("-")) && self.is_number_at(1) && a.end == b.pos
    }

    fn numeric_literal(&mut self) -> R<Term> {
        let sign = match self.peek() {
            Tok::Op("-") => {
                self.i += 1;
                "-"
            }
            Tok::Op("+") => {
                self.i += 1;
                "+"
            }
            _ => "",
        };
        let (text, dt) = match self.next() {
            Tok::Int(n) => (n, "integer"),
            Tok::Dec(n) => (n, "decimal"),
            Tok::Dbl(n) => (n, "double"),
            _ => return self.err("expected a number"),
        };
        Ok(Term::Literal { value: format!("{sign}{text}"), datatype: format!("{XSD}{dt}") })
    }

    fn rdf_literal(&mut self) -> R<Term> {
        let Tok::Str(value) = self.next() else { return self.err("expected a string") };
        if let Tok::Lang(l) = self.peek().clone() {
            self.i += 1;
            return Ok(Term::Literal { value, datatype: format!("@{l}") });
        }
        if self.accept_op("^^") {
            return Ok(Term::Literal { value, datatype: self.iri()? });
        }
        Ok(Term::Literal { value, datatype: format!("{XSD}string") })
    }

    fn boolean(&mut self) -> Term {
        let Tok::Name(n) = self.next() else { unreachable!() };
        Term::Literal { value: n.to_ascii_lowercase(), datatype: format!("{XSD}boolean") }
    }

    fn bnode_var(&mut self, label: &str) -> R<PTerm> {
        let block = self.block;
        if *self.labels.entry(label.to_string()).or_insert(block) != block {
            return self.err(format!("blank node label _:{label} is used in more than one basic graph pattern"));
        }
        let name = format!(".l_{label}");
        Ok(PTerm::Var(self.var(&name)))
    }

    fn graph_term(&mut self) -> R<PTerm> {
        match self.peek().clone() {
            Tok::Iri(_) | Tok::PName(..) => Ok(PTerm::Term(Term::Iri(self.iri()?))),
            Tok::Str(_) => Ok(PTerm::Term(self.rdf_literal()?)),
            Tok::Int(_) | Tok::Dec(_) | Tok::Dbl(_) => Ok(PTerm::Term(self.numeric_literal()?)),
            Tok::Op(_) if self.number_adjacent() => Ok(PTerm::Term(self.numeric_literal()?)),
            Tok::Name(n) if n.eq_ignore_ascii_case("true") || n.eq_ignore_ascii_case("false") => Ok(PTerm::Term(self.boolean())),
            Tok::BNode(b) => {
                self.i += 1;
                self.bnode_var(&b)
            }
            Tok::Op("[") if self.op_at(1, "]") => {
                self.i += 2;
                Ok(self.fresh_var())
            }
            Tok::Op("(") if self.op_at(1, ")") => {
                self.i += 2;
                Ok(PTerm::Term(Term::Iri(format!("{RDF}nil"))))
            }
            _ => self.err(format!("expected a term, found {}", self.found())),
        }
    }

    fn var_or_term(&mut self) -> R<PTerm> {
        if let Tok::Var(v) = self.peek().clone() {
            self.i += 1;
            return Ok(PTerm::Var(self.var(&v)));
        }
        self.graph_term()
    }

    fn var_or_iri(&mut self) -> R<PTerm> {
        if let Tok::Var(v) = self.peek().clone() {
            self.i += 1;
            return Ok(PTerm::Var(self.var(&v)));
        }
        if self.is_iri() {
            return Ok(PTerm::Term(Term::Iri(self.iri()?)));
        }
        self.err(format!("expected a variable or IRI, found {}", self.found()))
    }

    fn var_name(&mut self) -> R<usize> {
        match self.next() {
            Tok::Var(v) => Ok(self.var(&v)),
            _ => {
                self.i -= 1;
                self.err(format!("expected a variable, found {}", self.found()))
            }
        }
    }

    // ------------------------------------------------------------ triples

    fn starts_triples(&self) -> bool {
        match self.peek() {
            Tok::Var(_) | Tok::Iri(_) | Tok::PName(..) | Tok::Str(_) | Tok::BNode(_) | Tok::Int(_) | Tok::Dec(_) | Tok::Dbl(_) => true,
            Tok::Op(p) => *p == "[" || *p == "(" || self.number_adjacent(),
            Tok::Name(n) => n.eq_ignore_ascii_case("true") || n.eq_ignore_ascii_case("false"),
            _ => false,
        }
    }

    fn starts_verb(&self, paths: bool) -> bool {
        match self.peek() {
            Tok::Var(_) | Tok::Iri(_) | Tok::PName(..) => true,
            Tok::Name(n) => n == "a",
            Tok::Op(p) => paths && (*p == "^" || *p == "!" || *p == "("),
            _ => false,
        }
    }

    fn triples_block(&mut self, items: &mut Vec<Item>, paths: bool) -> R<()> {
        loop {
            self.triples_same_subject(items, paths)?;
            if !(self.accept_op(".") && self.starts_triples()) {
                return Ok(());
            }
        }
    }

    fn triples_same_subject(&mut self, items: &mut Vec<Item>, paths: bool) -> R<()> {
        let subject = if self.op("[") && !self.op_at(1, "]") {
            self.blank_node_property_list(items, paths)?
        } else if self.op("(") && !self.op_at(1, ")") {
            self.collection(items, paths)?
        } else {
            let s = self.var_or_term()?;
            return self.property_list(s, items, paths);
        };
        if self.starts_verb(paths) {
            self.property_list(subject, items, paths)?;
        }
        Ok(())
    }

    fn blank_node_property_list(&mut self, items: &mut Vec<Item>, paths: bool) -> R<PTerm> {
        self.expect_op("[")?;
        let node = self.fresh_var();
        self.property_list(node.clone(), items, paths)?;
        self.expect_op("]")?;
        Ok(node)
    }

    fn collection(&mut self, items: &mut Vec<Item>, paths: bool) -> R<PTerm> {
        self.expect_op("(")?;
        let mut nodes = Vec::new();
        while !self.accept_op(")") {
            if *self.peek() == Tok::Eof {
                return self.err("missing )");
            }
            nodes.push(self.graph_node(items, paths)?);
        }
        let iri = |local: &str| PTerm::Term(Term::Iri(format!("{RDF}{local}")));
        let mut head = iri("nil");
        for node in nodes.into_iter().rev() {
            let cell = self.fresh_var();
            items.push(Item::T([cell.clone(), iri("first"), node]));
            items.push(Item::T([cell.clone(), iri("rest"), head]));
            head = cell;
        }
        Ok(head)
    }

    fn graph_node(&mut self, items: &mut Vec<Item>, paths: bool) -> R<PTerm> {
        if self.op("[") && !self.op_at(1, "]") {
            return self.blank_node_property_list(items, paths);
        }
        if self.op("(") && !self.op_at(1, ")") {
            return self.collection(items, paths);
        }
        self.var_or_term()
    }

    fn property_list(&mut self, subject: PTerm, items: &mut Vec<Item>, paths: bool) -> R<()> {
        loop {
            let verb = self.verb(paths)?;
            loop {
                let object = self.graph_node(items, paths)?;
                match &verb {
                    Ok(p) => items.push(Item::T([subject.clone(), p.clone(), object])),
                    Err(path) => self.expand_path(items, subject.clone(), path, object),
                }
                if !self.accept_op(",") {
                    break;
                }
            }
            if !self.accept_op(";") {
                return Ok(());
            }
            while self.accept_op(";") {}
            if !self.starts_verb(paths) {
                return Ok(());
            }
        }
    }

    /// A verb: a variable or IRI (Ok), or a property path that is more than one IRI (Err).
    fn verb(&mut self, paths: bool) -> R<Result<PTerm, Path>> {
        if let Tok::Var(v) = self.peek().clone() {
            self.i += 1;
            return Ok(Ok(PTerm::Var(self.var(&v))));
        }
        if paths {
            return Ok(match self.path()? {
                Path::Link(t) => Ok(PTerm::Term(t)),
                p => Err(p),
            });
        }
        if matches!(self.peek(), Tok::Name(n) if n == "a") {
            self.i += 1;
            return Ok(Ok(PTerm::Term(Term::Iri(format!("{RDF}type")))));
        }
        if self.is_iri() {
            return Ok(Ok(PTerm::Term(Term::Iri(self.iri()?))));
        }
        self.err(format!("expected a predicate, found {}", self.found()))
    }

    /// Simple paths become triple patterns, as in the recommendation (18.2.2.4). The rest stay path items.
    fn expand_path(&mut self, items: &mut Vec<Item>, s: PTerm, path: &Path, o: PTerm) {
        match path {
            Path::Link(t) => items.push(Item::T([s, PTerm::Term(t.clone()), o])),
            Path::Inv(inner) => self.expand_path(items, o, inner, s),
            Path::Seq(parts) => {
                let mut cur = s;
                for (n, part) in parts.iter().enumerate() {
                    let next = if n == parts.len() - 1 { o.clone() } else { self.fresh_var() };
                    self.expand_path(items, cur, part, next.clone());
                    cur = next;
                }
            }
            p => items.push(Item::P(s, p.clone(), o)),
        }
    }

    // ------------------------------------------------------------ property paths

    fn path(&mut self) -> R<Path> {
        let mut parts = vec![self.path_sequence()?];
        while self.accept_op("|") {
            parts.push(self.path_sequence()?);
        }
        Ok(if parts.len() == 1 { parts.pop().unwrap() } else { Path::Alt(parts) })
    }

    fn path_sequence(&mut self) -> R<Path> {
        let mut parts = vec![self.path_elt_or_inverse()?];
        while self.accept_op("/") {
            parts.push(self.path_elt_or_inverse()?);
        }
        Ok(if parts.len() == 1 { parts.pop().unwrap() } else { Path::Seq(parts) })
    }

    fn path_elt_or_inverse(&mut self) -> R<Path> {
        if self.accept_op("^") {
            return Ok(Path::Inv(Box::new(self.path_elt()?)));
        }
        self.path_elt()
    }

    fn path_elt(&mut self) -> R<Path> {
        let primary = self.path_primary()?;
        for m in ["?", "*", "+"] {
            if self.accept_op(m) {
                return Ok(Path::Mod(Box::new(primary), m.chars().next().unwrap()));
            }
        }
        Ok(primary)
    }

    fn path_primary(&mut self) -> R<Path> {
        if matches!(self.peek(), Tok::Name(n) if n == "a") {
            self.i += 1;
            return Ok(Path::Link(Term::Iri(format!("{RDF}type"))));
        }
        if self.is_iri() {
            return Ok(Path::Link(Term::Iri(self.iri()?)));
        }
        if self.accept_op("!") {
            return self.negated_set();
        }
        if self.accept_op("(") {
            let inner = self.path()?;
            self.expect_op(")")?;
            return Ok(inner);
        }
        self.err(format!("expected a property path, found {}", self.found()))
    }

    fn negated_set(&mut self) -> R<Path> {
        if !self.accept_op("(") {
            return Ok(Path::Neg(vec![self.one_in_set()?]));
        }
        let mut members = Vec::new();
        if !self.op(")") {
            members.push(self.one_in_set()?);
            while self.accept_op("|") {
                members.push(self.one_in_set()?);
            }
        }
        self.expect_op(")")?;
        Ok(Path::Neg(members))
    }

    fn one_in_set(&mut self) -> R<(Term, bool)> {
        let inverse = self.accept_op("^");
        if matches!(self.peek(), Tok::Name(n) if n == "a") {
            self.i += 1;
            return Ok((Term::Iri(format!("{RDF}type")), inverse));
        }
        if self.is_iri() {
            return Ok((Term::Iri(self.iri()?), inverse));
        }
        self.err(format!("expected an IRI in the negated property set, found {}", self.found()))
    }

    // ------------------------------------------------------------ group graph patterns

    fn group(&mut self) -> R<Node> {
        self.expect_op("{")?;
        if self.kw("SELECT") {
            let sub = self.select_query(true)?;
            self.expect_op("}")?;
            return Ok(Node::Sub(Box::new(sub)));
        }
        let mut elements = Vec::new();
        let mut filters = Vec::new();
        self.block += 1;
        if self.starts_triples() {
            let mut items = Vec::new();
            self.triples_block(&mut items, true)?;
            elements.push(Node::Bgp(items));
        }
        while !self.accept_op("}") {
            self.block += 1;
            self.not_triples(&mut elements, &mut filters)?;
            self.accept_op(".");
            if self.starts_triples() {
                let mut items = Vec::new();
                self.triples_block(&mut items, true)?;
                elements.push(Node::Bgp(items));
            }
        }
        self.block += 1;
        Ok(Node::Group(elements, filters))
    }

    fn not_triples(&mut self, elements: &mut Vec<Node>, filters: &mut Vec<Expr>) -> R<()> {
        if self.op("{") {
            let mut alts = vec![self.group()?];
            while self.accept_kw("UNION") {
                alts.push(self.group()?);
            }
            elements.push(if alts.len() == 1 { alts.pop().unwrap() } else { Node::Union(alts) });
        } else if self.accept_kw("OPTIONAL") {
            match self.group()? {
                Node::Group(inner, fs) if !fs.is_empty() => {
                    let mut cond: Option<Expr> = None;
                    for f in fs {
                        cond = Some(match cond {
                            None => f,
                            Some(c) => Expr::And(Box::new(c), Box::new(f)),
                        });
                    }
                    elements.push(Node::Optional(Box::new(Node::Group(inner, Vec::new())), cond));
                }
                inner => elements.push(Node::Optional(Box::new(inner), None)),
            }
        } else if self.accept_kw("MINUS") {
            elements.push(Node::Minus(Box::new(self.group()?)));
        } else if self.accept_kw("GRAPH") {
            let term = self.var_or_iri()?;
            elements.push(Node::Graph(term, Box::new(self.group()?)));
        } else if self.kw("SERVICE") {
            return self.err("SERVICE (federated query) is not supported");
        } else if self.accept_kw("FILTER") {
            filters.push(self.constraint()?);
        } else if self.accept_kw("BIND") {
            self.expect_op("(")?;
            let e = self.expression()?;
            self.expect_kw("AS")?;
            let v = self.var_name()?;
            self.expect_op(")")?;
            let mut used = Vec::new();
            for el in elements.iter() {
                node_vars(el, &mut used);
            }
            if used.contains(&v) {
                return self.err(format!("variable ?{} is already in use before BIND", self.vars[v]));
            }
            elements.push(Node::Bind(v, e));
        } else if self.accept_kw("VALUES") {
            elements.push(self.data_block()?);
        } else {
            return self.err(format!("unexpected {} in a graph pattern", self.found()));
        }
        Ok(())
    }

    // ------------------------------------------------------------ inline data

    fn data_block(&mut self) -> R<Node> {
        let mut rows = Vec::new();
        if matches!(self.peek(), Tok::Var(_)) {
            let names = vec![self.var_name()?];
            self.expect_op("{")?;
            while !self.accept_op("}") {
                rows.push(vec![self.data_value()?]);
            }
            return Ok(Node::Values(names, rows));
        }
        let mut names = Vec::new();
        self.expect_op("(")?;
        while !self.accept_op(")") {
            names.push(self.var_name()?);
        }
        self.expect_op("{")?;
        while !self.accept_op("}") {
            self.expect_op("(")?;
            let mut row = Vec::new();
            while !self.accept_op(")") {
                row.push(self.data_value()?);
            }
            if row.len() != names.len() {
                return self.err(format!("a VALUES row has {} values for {} variables", row.len(), names.len()));
            }
            rows.push(row);
        }
        Ok(Node::Values(names, rows))
    }

    fn data_value(&mut self) -> R<Option<Term>> {
        if self.accept_kw("UNDEF") {
            return Ok(None);
        }
        let ok = match self.peek() {
            Tok::Iri(_) | Tok::PName(..) | Tok::Str(_) | Tok::Int(_) | Tok::Dec(_) | Tok::Dbl(_) => true,
            Tok::Name(n) => n.eq_ignore_ascii_case("true") || n.eq_ignore_ascii_case("false"),
            Tok::Op(_) => self.number_adjacent(),
            _ => false,
        };
        if !ok {
            return self.err(format!("expected a value or UNDEF, found {}", self.found()));
        }
        match self.graph_term()? {
            PTerm::Term(t) => Ok(Some(t)),
            PTerm::Var(_) => self.err("expected a value or UNDEF"),
        }
    }

    // ------------------------------------------------------------ expressions

    fn is_call_word(&self) -> bool {
        self.word().is_some_and(|w| arity(&w).is_some() || w == "EXISTS" || w == "NOT")
    }

    /// FILTER and HAVING conditions: a bracketed expression, a built-in call or a function call.
    fn constraint(&mut self) -> R<Expr> {
        if self.op("(") {
            return self.bracketed();
        }
        if self.is_call_word() {
            return self.built_in();
        }
        if self.is_iri() {
            return self.iri_or_function();
        }
        if let (Some(w), true) = (self.word(), self.op_at(1, "(")) {
            return self.err(format!("unknown function {w}"));
        }
        self.err(format!("expected a condition, found {}", self.found()))
    }

    fn bracketed(&mut self) -> R<Expr> {
        self.expect_op("(")?;
        let e = self.expression()?;
        self.expect_op(")")?;
        Ok(e)
    }

    fn expression(&mut self) -> R<Expr> {
        let mut e = self.conditional_and()?;
        while self.accept_op("||") {
            e = Expr::Or(Box::new(e), Box::new(self.conditional_and()?));
        }
        Ok(e)
    }

    fn conditional_and(&mut self) -> R<Expr> {
        let mut e = self.relational()?;
        while self.accept_op("&&") {
            e = Expr::And(Box::new(e), Box::new(self.relational()?));
        }
        Ok(e)
    }

    fn relational(&mut self) -> R<Expr> {
        let e = self.additive()?;
        let op = match self.peek() {
            Tok::Op("=") => Some(Op::Eq),
            Tok::Op("!=") => Some(Op::Ne),
            Tok::Op("<") => Some(Op::Lt),
            Tok::Op("<=") => Some(Op::Le),
            Tok::Op(">") => Some(Op::Gt),
            Tok::Op(">=") => Some(Op::Ge),
            _ => None,
        };
        if let Some(op) = op {
            self.i += 1;
            return Ok(Expr::Cmp(Box::new(e), op, Box::new(self.additive()?)));
        }
        if self.accept_kw("IN") {
            return Ok(Expr::In(Box::new(e), self.expression_list()?, false));
        }
        if self.kw("NOT") && self.kw_at(1, "IN") {
            self.i += 2;
            return Ok(Expr::In(Box::new(e), self.expression_list()?, true));
        }
        Ok(e)
    }

    fn expression_list(&mut self) -> R<Vec<Expr>> {
        self.expect_op("(")?;
        let mut out = Vec::new();
        if !self.accept_op(")") {
            out.push(self.expression()?);
            while self.accept_op(",") {
                out.push(self.expression()?);
            }
            self.expect_op(")")?;
        }
        Ok(out)
    }

    fn additive(&mut self) -> R<Expr> {
        let mut e = self.multiplicative()?;
        loop {
            if self.op("+") || self.op("-") {
                let op = if self.op("+") { '+' } else { '-' };
                self.i += 1;
                e = Expr::Arith(op, Box::new(e), Box::new(self.multiplicative()?));
            } else {
                return Ok(e);
            }
        }
    }

    fn multiplicative(&mut self) -> R<Expr> {
        let mut e = self.unary()?;
        loop {
            if self.op("*") || self.op("/") {
                let op = if self.op("*") { '*' } else { '/' };
                self.i += 1;
                e = Expr::Arith(op, Box::new(e), Box::new(self.unary()?));
            } else {
                return Ok(e);
            }
        }
    }

    fn unary(&mut self) -> R<Expr> {
        if self.accept_op("!") {
            return Ok(Expr::Not(Box::new(self.primary()?)));
        }
        if self.accept_op("+") {
            return Ok(Expr::Plus(Box::new(self.primary()?)));
        }
        if self.accept_op("-") {
            return Ok(Expr::Neg(Box::new(self.primary()?)));
        }
        self.primary()
    }

    fn primary(&mut self) -> R<Expr> {
        if self.op("(") {
            return self.bracketed();
        }
        match self.peek().clone() {
            Tok::Var(v) => {
                self.i += 1;
                Ok(Expr::Var(self.var(&v)))
            }
            Tok::Str(_) => Ok(Expr::Term(self.rdf_literal()?)),
            Tok::Int(_) | Tok::Dec(_) | Tok::Dbl(_) => Ok(Expr::Term(self.numeric_literal()?)),
            Tok::Name(n) if n.eq_ignore_ascii_case("true") || n.eq_ignore_ascii_case("false") => Ok(Expr::Term(self.boolean())),
            Tok::Name(n) => {
                let w = n.to_ascii_uppercase();
                if arity(&w).is_some() || is_aggregate(&w) || w == "EXISTS" || w == "NOT" {
                    return self.built_in();
                }
                if self.op_at(1, "(") {
                    return self.err(format!("unknown function {w}"));
                }
                self.err(format!("expected an expression, found {}", self.found()))
            }
            Tok::Iri(_) | Tok::PName(..) => self.iri_or_function(),
            _ => self.err(format!("expected an expression, found {}", self.found())),
        }
    }

    fn iri_or_function(&mut self) -> R<Expr> {
        let iri = self.iri()?;
        if !self.accept_op("(") {
            return Ok(Expr::Term(Term::Iri(iri)));
        }
        if self.kw("DISTINCT") {
            return self.err("DISTINCT is only allowed in aggregate functions");
        }
        let mut args = Vec::new();
        if !self.accept_op(")") {
            args.push(self.expression()?);
            while self.accept_op(",") {
                args.push(self.expression()?);
            }
            self.expect_op(")")?;
        }
        // any IRI can name a function in the grammar; which ones there are is asked when the query is run
        Ok(Expr::Func(iri, args))
    }

    fn built_in(&mut self) -> R<Expr> {
        let at = self.i;
        let name = self.word().unwrap_or_default();
        self.i += 1;
        if name == "EXISTS" {
            return Ok(Expr::Exists(Box::new(self.group()?), false));
        }
        if name == "NOT" {
            self.expect_kw("EXISTS")?;
            return Ok(Expr::Exists(Box::new(self.group()?), true));
        }
        if is_aggregate(&name) {
            return self.aggregate(name, at);
        }
        let (low, high) = arity(&name).unwrap();
        self.expect_op("(")?;
        let mut args = Vec::new();
        if !self.accept_op(")") {
            if name == "BOUND" {
                args.push(Expr::Var(self.var_name()?));
            } else {
                args.push(self.expression()?);
                while self.accept_op(",") {
                    args.push(self.expression()?);
                }
            }
            self.expect_op(")")?;
        }
        if name == "NOW" && args.is_empty() {
            // one moment for the whole query, on every thread that works on it
            let now = self.now.get_or_insert_with(crate::expr::now_text).clone();
            return Ok(Expr::Term(Term::Literal { value: now, datatype: format!("{XSD}dateTime") }));
        }
        if args.len() < low || args.len() > high {
            self.i = at;
            let takes = if high == 0 {
                "no arguments".to_string()
            } else if low == high {
                format!("{low} argument{}", if low == 1 { "" } else { "s" })
            } else {
                format!("{low} to {high} arguments")
            };
            return self.err(format!("{name} takes {takes}"));
        }
        Ok(Expr::Call(name, args))
    }

    fn aggregate(&mut self, name: String, at: usize) -> R<Expr> {
        if !self.agg_ok {
            self.i = at;
            return self.err(format!("{name} is only allowed in SELECT, HAVING and ORDER BY"));
        }
        self.expect_op("(")?;
        let distinct = self.accept_kw("DISTINCT");
        let mut arg = None;
        let mut sep = " ".to_string();
        if !(name == "COUNT" && self.accept_op("*")) {
            self.agg_ok = false; // no aggregate inside an aggregate
            let e = self.expression();
            self.agg_ok = true;
            arg = Some(e?);
        }
        if name == "GROUP_CONCAT" && self.accept_op(";") {
            self.expect_kw("SEPARATOR")?;
            self.expect_op("=")?;
            match self.next() {
                Tok::Str(s) => sep = s,
                _ => return self.err("SEPARATOR needs a string"),
            }
        }
        self.expect_op(")")?;
        self.fresh += 1;
        let slot = self.var(&format!(".agg{}", self.fresh));
        Ok(Expr::Agg(Box::new(Agg { name, arg, distinct, sep, slot })))
    }

    // ------------------------------------------------------------ queries

    fn query(&mut self) -> R<Ast> {
        self.prologue()?;
        let mut q = if self.kw("SELECT") {
            self.select_query(false)?
        } else if self.kw("CONSTRUCT") {
            self.construct_query()?
        } else if self.kw("DESCRIBE") {
            self.describe_query()?
        } else if self.kw("ASK") {
            self.ask_query()?
        } else if ["INSERT", "DELETE", "LOAD", "CLEAR", "DROP", "CREATE", "ADD", "MOVE", "COPY", "WITH"].iter().any(|w| self.kw(w)) {
            return self.err("this is a SPARQL Update, not a query: send it as an update");
        } else {
            return self.err(format!("expected SELECT, CONSTRUCT, DESCRIBE or ASK, found {}", self.found()));
        };
        if self.accept_kw("VALUES") {
            q.values = Some(self.data_block()?);
        }
        if *self.peek() != Tok::Eof {
            return self.err(format!("unexpected {} after the query", self.found()));
        }
        q.vars = std::mem::take(&mut self.vars);
        q.base = self.base.clone();
        q.prefixes = self.prefixes.iter().map(|(name, ns)| (name.clone(), ns.clone())).collect();
        q.prefixes.sort();
        Ok(q)
    }

    // ------------------------------------------------------------ updates

    /// Update ::= Prologue ( Update1 ( ';' Update )? )?
    fn update(&mut self) -> R<Vec<Operation>> {
        let mut ops = Vec::new();
        loop {
            self.prologue()?;
            if *self.peek() == Tok::Eof {
                break;
            }
            let change = self.update1()?;
            ops.push(Operation { change, vars: std::mem::take(&mut self.vars), base: self.base.clone() });
            if !self.accept_op(";") {
                break;
            }
        }
        if *self.peek() != Tok::Eof {
            return self.err(format!("unexpected {} after the operation (operations are set apart by ';')", self.found()));
        }
        Ok(ops)
    }

    fn update1(&mut self) -> R<Change> {
        let Some(word) = self.word() else {
            return self.err(format!("expected an update operation (INSERT, DELETE, WITH, LOAD, CLEAR, DROP, CREATE, ADD, MOVE, COPY), found {}", self.found()));
        };
        match word.as_str() {
            "LOAD" => {
                self.i += 1;
                let silent = self.accept_kw("SILENT");
                let from = self.iri()?;
                let into = if self.accept_kw("INTO") {
                    self.expect_kw("GRAPH")?;
                    Some(self.iri()?)
                } else {
                    None
                };
                Ok(Change::Load { silent, from, into })
            }
            "CLEAR" | "DROP" => {
                self.i += 1;
                let silent = self.accept_kw("SILENT");
                let target = if self.accept_kw("GRAPH") {
                    Target::Graph(self.iri()?)
                } else if self.accept_kw("DEFAULT") {
                    Target::Default
                } else if self.accept_kw("NAMED") {
                    Target::Named
                } else if self.accept_kw("ALL") {
                    Target::All
                } else {
                    return self.err(format!("expected GRAPH and an IRI, DEFAULT, NAMED or ALL, found {}", self.found()));
                };
                Ok(Change::Clear { silent, target })
            }
            "CREATE" => {
                self.i += 1;
                let silent = self.accept_kw("SILENT");
                self.expect_kw("GRAPH")?;
                Ok(Change::Create { silent, graph: self.iri()? })
            }
            "ADD" | "MOVE" | "COPY" => {
                self.i += 1;
                let silent = self.accept_kw("SILENT");
                let from = self.graph_or_default()?;
                self.expect_kw("TO")?;
                let to = self.graph_or_default()?;
                Ok(Change::Transfer { kind: word.chars().next().unwrap(), silent, from, to })
            }
            "INSERT" if self.kw_at(1, "DATA") => {
                self.i += 2;
                Ok(Change::InsertData(self.quads(true, true, "INSERT DATA")?))
            }
            "DELETE" if self.kw_at(1, "DATA") => {
                self.i += 2;
                Ok(Change::DeleteData(self.quads(true, false, "DELETE DATA")?))
            }
            "DELETE" if self.kw_at(1, "WHERE") => {
                self.i += 2;
                let delete = self.quads(false, false, "DELETE WHERE")?;
                // the pattern is the template: each part matched in its graph
                let mut elements = Vec::new();
                for q in &delete {
                    let bgp = Node::Bgp(q.triples.iter().cloned().map(Item::T).collect());
                    elements.push(match &q.graph {
                        None => bgp,
                        Some(g) => Node::Graph(g.clone(), Box::new(Node::Group(vec![bgp], Vec::new()))),
                    });
                }
                Ok(Change::Modify { with: None, delete, insert: Vec::new(), using: Vec::new(), using_named: Vec::new(),
                                    pattern: Node::Group(elements, Vec::new()) })
            }
            "WITH" | "DELETE" | "INSERT" => {
                let with = if self.accept_kw("WITH") { Some(self.iri()?) } else { None };
                let (mut delete, mut insert) = (Vec::new(), Vec::new());
                let deletes = self.accept_kw("DELETE");
                if deletes {
                    delete = self.quads(false, false, "DELETE")?;
                }
                if self.accept_kw("INSERT") {
                    insert = self.quads(false, true, "INSERT")?;
                } else if !deletes {
                    return self.err(format!("expected DELETE or INSERT, found {}", self.found()));
                }
                let (mut using, mut using_named) = (Vec::new(), Vec::new());
                while self.accept_kw("USING") {
                    if self.accept_kw("NAMED") {
                        using_named.push(self.iri()?);
                    } else {
                        using.push(self.iri()?);
                    }
                }
                self.expect_kw("WHERE")?;
                if !self.op("{") {
                    return self.err(format!("expected '{{', found {}", self.found()));
                }
                let pattern = self.group()?;
                Ok(Change::Modify { with, delete, insert, using, using_named, pattern })
            }
            _ => self.err(format!("expected an update operation (INSERT, DELETE, WITH, LOAD, CLEAR, DROP, CREATE, ADD, MOVE, COPY), found {}", self.found())),
        }
    }

    /// GraphOrDefault ::= 'DEFAULT' | 'GRAPH'? iri
    fn graph_or_default(&mut self) -> R<Target> {
        if self.accept_kw("DEFAULT") {
            return Ok(Target::Default);
        }
        self.accept_kw("GRAPH");
        Ok(Target::Graph(self.iri()?))
    }

    /// '{' Quads '}': triples, and triples inside GRAPH. `data`: no variable may stand in it (QuadData).
    /// `blanks`: may blank nodes? One label names one node in the whole of it. A label of INSERT DATA may be used
    /// nowhere else in the request; a label of a template is the template's own (the W3C tests ask for both).
    fn quads(&mut self, data: bool, blanks: bool, what: &str) -> R<Vec<Quads>> {
        self.expect_op("{")?;
        self.block += 1;
        let labels_before: Vec<String> = if data { Vec::new() } else { self.labels.keys().cloned().collect() };
        let mut out: Vec<Quads> = Vec::new();
        let triples_of = |p: &mut Self| -> R<Vec<[PTerm; 3]>> {
            let mut items = Vec::new();
            if p.starts_triples() {
                p.triples_block(&mut items, false)?;
            }
            Ok(items.into_iter().filter_map(|x| match x { Item::T(t) => Some(t), Item::P(..) => None }).collect())
        };
        loop {
            let triples = triples_of(self)?;
            if !triples.is_empty() {
                out.push(Quads { graph: None, triples });
            }
            if !self.accept_kw("GRAPH") {
                break;
            }
            let graph = self.var_or_iri()?;
            self.expect_op("{")?;
            let triples = triples_of(self)?;
            self.expect_op("}")?;
            self.accept_op(".");
            out.push(Quads { graph: Some(graph), triples });
        }
        self.expect_op("}")?;
        self.block += 1;
        if !data {
            self.labels.retain(|label, _| labels_before.contains(label));
        }
        for q in &out {
            for t in q.graph.iter().chain(q.triples.iter().flatten()) {
                if let PTerm::Var(v) = t {
                    let hidden = self.vars[*v].starts_with('.');
                    if hidden && !blanks {
                        return self.err(format!("a blank node cannot stand in {what}"));
                    }
                    if !hidden && data {
                        return self.err(format!("a variable (?{}) cannot stand in {what}", self.vars[*v]));
                    }
                }
            }
        }
        Ok(out)
    }

    fn empty(form: Form) -> Ast {
        Ast {
            form, distinct: false, reduced: false, items: None, from: Vec::new(), from_named: Vec::new(),
            pattern: Node::Group(Vec::new(), Vec::new()), group: Vec::new(), having: Vec::new(), order: Vec::new(),
            limit: None, offset: 0, values: None, template: Vec::new(), describe: None, vars: Vec::new(), base: String::new(),
            prefixes: Vec::new(),
        }
    }

    fn dataset_clauses(&mut self, q: &mut Ast) -> R<()> {
        while self.accept_kw("FROM") {
            if self.accept_kw("NAMED") {
                q.from_named.push(self.iri()?);
            } else {
                q.from.push(self.iri()?);
            }
        }
        Ok(())
    }

    fn where_clause(&mut self) -> R<Node> {
        self.accept_kw("WHERE");
        if !self.op("{") {
            return self.err(format!("expected '{{', found {}", self.found()));
        }
        self.group()
    }

    fn select_query(&mut self, sub: bool) -> R<Ast> {
        self.expect_kw("SELECT")?;
        let mut q = Self::empty(Form::Select);
        q.distinct = self.accept_kw("DISTINCT");
        q.reduced = !q.distinct && self.accept_kw("REDUCED");
        let outer_agg = self.agg_ok;
        self.agg_ok = true;
        if !self.accept_op("*") {
            let mut items = Vec::new();
            loop {
                if matches!(self.peek(), Tok::Var(_)) {
                    items.push((self.var_name()?, None));
                } else if self.accept_op("(") {
                    let e = self.expression()?;
                    self.expect_kw("AS")?;
                    let v = self.var_name()?;
                    self.expect_op(")")?;
                    items.push((v, Some(e)));
                } else {
                    break;
                }
            }
            if items.is_empty() {
                return self.err(format!("SELECT needs variables or *, found {}", self.found()));
            }
            q.items = Some(items);
        }
        self.agg_ok = false;
        if !sub {
            self.dataset_clauses(&mut q)?;
        }
        q.pattern = self.where_clause()?;
        self.solution_modifier(&mut q)?;
        if sub && self.accept_kw("VALUES") {
            q.values = Some(self.data_block()?);
        }
        self.agg_ok = outer_agg;
        Ok(q)
    }

    fn construct_query(&mut self) -> R<Ast> {
        self.expect_kw("CONSTRUCT")?;
        let mut q = Self::empty(Form::Construct);
        let mut items = Vec::new();
        if self.accept_op("{") {
            if self.starts_triples() {
                self.triples_block(&mut items, false)?;
            }
            self.expect_op("}")?;
            self.dataset_clauses(&mut q)?;
            q.pattern = self.where_clause()?;
        } else {
            self.dataset_clauses(&mut q)?;
            self.expect_kw("WHERE")?;
            self.expect_op("{")?;
            if self.starts_triples() {
                self.triples_block(&mut items, false)?;
            }
            self.expect_op("}")?;
            q.pattern = Node::Group(vec![Node::Bgp(items.clone())], Vec::new());
        }
        q.template = items.into_iter().filter_map(|x| match x { Item::T(t) => Some(t), Item::P(..) => None }).collect();
        self.solution_modifier(&mut q)?;
        Ok(q)
    }

    fn describe_query(&mut self) -> R<Ast> {
        self.expect_kw("DESCRIBE")?;
        let mut q = Self::empty(Form::Describe);
        if !self.accept_op("*") {
            let mut targets = vec![self.var_or_iri()?];
            while matches!(self.peek(), Tok::Var(_)) || self.is_iri() {
                targets.push(self.var_or_iri()?);
            }
            q.describe = Some(targets);
        }
        self.dataset_clauses(&mut q)?;
        if self.op("{") || self.kw("WHERE") {
            q.pattern = self.where_clause()?;
        }
        self.solution_modifier(&mut q)?;
        Ok(q)
    }

    fn ask_query(&mut self) -> R<Ast> {
        self.expect_kw("ASK")?;
        let mut q = Self::empty(Form::Ask);
        self.dataset_clauses(&mut q)?;
        q.pattern = self.where_clause()?;
        self.solution_modifier(&mut q)?;
        Ok(q)
    }

    // ------------------------------------------------------------ solution modifiers

    fn solution_modifier(&mut self, q: &mut Ast) -> R<()> {
        let outer_agg = self.agg_ok;
        self.agg_ok = true;
        if self.accept_kw("GROUP") {
            self.expect_kw("BY")?;
            loop {
                if matches!(self.peek(), Tok::Var(_)) {
                    let v = self.var_name()?;
                    q.group.push((Expr::Var(v), None));
                } else if self.accept_op("(") {
                    let e = self.expression()?;
                    let alias = if self.accept_kw("AS") { Some(self.var_name()?) } else { None };
                    self.expect_op(")")?;
                    q.group.push((e, alias));
                } else if self.word().is_some_and(|w| arity(&w).is_some()) || self.is_iri() {
                    q.group.push((self.constraint()?, None));
                } else {
                    break;
                }
            }
            if q.group.is_empty() {
                return self.err("GROUP BY needs a variable or expression");
            }
        }
        if self.accept_kw("HAVING") {
            while self.op("(") || self.is_iri() || self.is_call_word() || self.word().is_some_and(|w| is_aggregate(&w)) {
                if self.word().is_some_and(|w| is_aggregate(&w)) {
                    q.having.push(self.built_in()?);
                } else {
                    q.having.push(self.constraint()?);
                }
            }
            if q.having.is_empty() {
                return self.err("HAVING needs a condition");
            }
        }
        if self.accept_kw("ORDER") {
            self.expect_kw("BY")?;
            loop {
                if self.kw("ASC") || self.kw("DESC") {
                    let desc = self.kw("DESC");
                    self.i += 1;
                    q.order.push((self.bracketed()?, desc));
                } else if matches!(self.peek(), Tok::Var(_)) {
                    let v = self.var_name()?;
                    q.order.push((Expr::Var(v), false));
                } else if self.word().is_some_and(|w| is_aggregate(&w)) {
                    q.order.push((self.built_in()?, false));
                } else if self.op("(") || self.is_iri() || self.is_call_word() {
                    q.order.push((self.constraint()?, false));
                } else {
                    break;
                }
            }
            if q.order.is_empty() {
                return self.err("ORDER BY needs a variable or expression");
            }
        }
        let (mut seen_limit, mut seen_offset) = (false, false);
        while self.kw("LIMIT") || self.kw("OFFSET") {
            let limit = self.kw("LIMIT");
            if (limit && seen_limit) || (!limit && seen_offset) {
                return self.err(format!("{} appears twice", if limit { "LIMIT" } else { "OFFSET" }));
            }
            self.i += 1;
            let n: usize = match self.next() {
                Tok::Int(n) => n.parse().map_err(|_| "the number is too large".to_string())?,
                _ => {
                    self.i -= 1;
                    return self.err(format!("{} needs a whole number", if limit { "LIMIT" } else { "OFFSET" }));
                }
            };
            if limit {
                q.limit = Some(n);
                seen_limit = true;
            } else {
                q.offset = n;
                seen_offset = true;
            }
        }
        self.agg_ok = outer_agg;
        Ok(())
    }
}

// ---------------------------------------------------------------- variables of a pattern

fn pterm_var(t: &PTerm, out: &mut Vec<usize>) {
    if let PTerm::Var(v) = t {
        if !out.contains(v) {
            out.push(*v);
        }
    }
}

/// The variables a pattern can bind, in the order they first appear (those of MINUS and FILTER do not count).
pub fn node_vars(n: &Node, out: &mut Vec<usize>) {
    match n {
        Node::Group(els, _) => els.iter().for_each(|e| node_vars(e, out)),
        Node::Bgp(items) => {
            for it in items {
                match it {
                    Item::T(t) => t.iter().for_each(|x| pterm_var(x, out)),
                    Item::P(s, _, o) => {
                        pterm_var(s, out);
                        pterm_var(o, out);
                    }
                }
            }
        }
        Node::Optional(inner, _) => node_vars(inner, out),
        Node::Minus(_) => {}
        Node::Graph(g, inner) => {
            pterm_var(g, out);
            node_vars(inner, out);
        }
        Node::Union(alts) => alts.iter().for_each(|a| node_vars(a, out)),
        Node::Bind(v, _) => {
            if !out.contains(v) {
                out.push(*v);
            }
        }
        Node::Values(vs, _) => {
            for v in vs {
                if !out.contains(v) {
                    out.push(*v);
                }
            }
        }
        Node::Sub(q) => {
            for v in projected(q) {
                if !out.contains(&v) {
                    out.push(v);
                }
            }
        }
    }
}

/// The variables a (sub)query gives: its SELECT list, or for SELECT * those of its pattern that a query can write.
pub fn projected(q: &Ast) -> Vec<usize> {
    match &q.items {
        Some(items) => items.iter().map(|(v, _)| *v).collect(),
        None => {
            let mut out = Vec::new();
            node_vars(&q.pattern, &mut out);
            if let Some(v) = &q.values {
                node_vars(v, &mut out);
            }
            out
        }
    }
}

// ---------------------------------------------------------------- every expression of a query

/// Calls `f` on every expression written in an expression, itself included, and in the patterns of its EXISTS.
pub fn walk_expr(e: &Expr, f: &mut dyn FnMut(&Expr) -> Result<(), String>) -> Result<(), String> {
    f(e)?;
    match e {
        Expr::Var(_) | Expr::Term(_) => Ok(()),
        Expr::Cmp(a, _, b) | Expr::And(a, b) | Expr::Or(a, b) | Expr::Arith(_, a, b) => {
            walk_expr(a, f)?;
            walk_expr(b, f)
        }
        Expr::Not(a) | Expr::Neg(a) | Expr::Plus(a) => walk_expr(a, f),
        Expr::In(a, list, _) => {
            walk_expr(a, f)?;
            list.iter().try_for_each(|x| walk_expr(x, f))
        }
        Expr::Call(_, args) | Expr::Func(_, args) => args.iter().try_for_each(|x| walk_expr(x, f)),
        Expr::Exists(n, _) => walk_node(n, f, &mut |_| Ok(())),
        Expr::Agg(a) => match &a.arg {
            Some(x) => walk_expr(x, f),
            None => Ok(()),
        },
    }
}

/// Calls `f` on every expression of a pattern and `sub` on every subquery in it (also those inside EXISTS are
/// reached for `f`; a subquery's own inside is left to `sub`).
pub fn walk_node(n: &Node, f: &mut dyn FnMut(&Expr) -> Result<(), String>, sub: &mut dyn FnMut(&Ast) -> Result<(), String>) -> Result<(), String> {
    match n {
        Node::Group(els, filters) => {
            els.iter().try_for_each(|e| walk_node(e, f, sub))?;
            filters.iter().try_for_each(|x| walk_expr(x, f))
        }
        Node::Bgp(_) | Node::Values(..) => Ok(()),
        Node::Optional(inner, cond) => {
            walk_node(inner, f, sub)?;
            match cond {
                Some(c) => walk_expr(c, f),
                None => Ok(()),
            }
        }
        Node::Minus(inner) | Node::Graph(_, inner) => walk_node(inner, f, sub),
        Node::Union(alts) => alts.iter().try_for_each(|a| walk_node(a, f, sub)),
        Node::Bind(_, e) => walk_expr(e, f),
        Node::Sub(q) => sub(q),
    }
}

/// Calls `f` on every expression of a query: its pattern, SELECT, GROUP BY, HAVING and ORDER BY, and the same in
/// its subqueries.
pub fn walk_query(q: &Ast, f: &mut dyn FnMut(&Expr) -> Result<(), String>) -> Result<(), String> {
    walk_node(&q.pattern, f, &mut |_| Ok(()))?;
    let mut subs: Vec<&Ast> = Vec::new();
    subqueries(&q.pattern, &mut subs);
    for (_, e) in q.items.iter().flatten() {
        if let Some(e) = e {
            walk_expr(e, f)?;
        }
    }
    q.group.iter().try_for_each(|(e, _)| walk_expr(e, f))?;
    q.having.iter().try_for_each(|e| walk_expr(e, f))?;
    q.order.iter().try_for_each(|(e, _)| walk_expr(e, f))?;
    subs.into_iter().try_for_each(|s| walk_query(s, f))
}

/// The subqueries written directly in a pattern (not those inside them).
pub fn subqueries<'q>(n: &'q Node, out: &mut Vec<&'q Ast>) {
    match n {
        Node::Group(els, _) => els.iter().for_each(|e| subqueries(e, out)),
        Node::Optional(inner, _) | Node::Minus(inner) | Node::Graph(_, inner) => subqueries(inner, out),
        Node::Union(alts) => alts.iter().for_each(|a| subqueries(a, out)),
        Node::Sub(q) => out.push(q),
        Node::Bgp(_) | Node::Values(..) | Node::Bind(..) => {}
    }
}

// ---------------------------------------------------------------- what a pattern mentions, and where rows may go in

/// The engines evaluate a group element by element for the rows so far. Handing rows into a nested pattern is the
/// same as joining with it afterwards (which is what the recommendation defines) only where every variable that
/// comes in is first met there in a place that binds it by itself. `safe` says whether that holds.
pub fn expr_mentions(e: &Expr, out: &mut Vec<bool>) {
    match e {
        Expr::Var(v) => out[*v] = true,
        Expr::Term(_) => {}
        Expr::Cmp(a, _, b) | Expr::And(a, b) | Expr::Or(a, b) | Expr::Arith(_, a, b) => {
            expr_mentions(a, out);
            expr_mentions(b, out);
        }
        Expr::Not(a) | Expr::Neg(a) | Expr::Plus(a) => expr_mentions(a, out),
        Expr::In(a, list, _) => {
            expr_mentions(a, out);
            list.iter().for_each(|x| expr_mentions(x, out));
        }
        Expr::Call(_, args) | Expr::Func(_, args) => args.iter().for_each(|a| expr_mentions(a, out)),
        Expr::Exists(n, _) => mentions(n, out),
        Expr::Agg(a) => {
            if let Some(x) = &a.arg {
                expr_mentions(x, out);
            }
        }
    }
}

pub fn pterm_mention(t: &PTerm, out: &mut Vec<bool>) {
    if let PTerm::Var(v) = t {
        out[*v] = true;
    }
}

/// Every variable written anywhere in a pattern, its FILTERs and nested patterns included. A subquery counts with
/// the variables it gives only: the others are its own.
pub fn mentions(n: &Node, out: &mut Vec<bool>) {
    match n {
        Node::Group(els, filters) => {
            els.iter().for_each(|e| mentions(e, out));
            filters.iter().for_each(|f| expr_mentions(f, out));
        }
        Node::Bgp(items) => {
            for it in items {
                match it {
                    Item::T(t) => t.iter().for_each(|x| pterm_mention(x, out)),
                    Item::P(s, _, o) => {
                        pterm_mention(s, out);
                        pterm_mention(o, out);
                    }
                }
            }
        }
        Node::Optional(inner, cond) => {
            mentions(inner, out);
            if let Some(c) = cond {
                expr_mentions(c, out);
            }
        }
        Node::Minus(inner) => mentions(inner, out),
        Node::Graph(g, inner) => {
            pterm_mention(g, out);
            mentions(inner, out);
        }
        Node::Union(alts) => alts.iter().for_each(|a| mentions(a, out)),
        Node::Bind(v, e) => {
            out[*v] = true;
            expr_mentions(e, out);
        }
        Node::Values(vs, _) => vs.iter().for_each(|v| out[*v] = true),
        Node::Sub(q) => projected(q).into_iter().for_each(|v| out[v] = true),
    }
}

pub fn mentions_var(n: &Node, v: usize, nv: usize) -> bool {
    let mut out = vec![false; nv];
    mentions(n, &mut out);
    out[v]
}

/// Is the first place a pattern meets the variable one that binds it by itself (a triple pattern, VALUES, a
/// subquery's result, the graph of GRAPH)? Then rows that already hold the variable can be handed in.
pub fn led(n: &Node, v: usize, nv: usize) -> bool {
    match n {
        Node::Bgp(_) | Node::Values(..) | Node::Sub(_) => mentions_var(n, v, nv),
        Node::Group(els, _) => match els.iter().find(|e| mentions_var(e, v, nv)) {
            Some(first) => led(first, v, nv),
            None => false, // only a FILTER reads it: inside this group it is unbound
        },
        Node::Union(alts) => alts.iter().all(|a| !mentions_var(a, v, nv) || led(a, v, nv)),
        Node::Graph(g, inner) => matches!(g, PTerm::Var(x) if *x == v) || led(inner, v, nv),
        Node::Bind(x, _) => *x == v,
        Node::Optional(..) | Node::Minus(_) => false,
    }
}

pub fn safe(n: &Node, bound: &[bool], nv: usize) -> bool {
    let mut m = vec![false; nv];
    mentions(n, &mut m);
    (0..nv).all(|v| !(bound[v] && m[v]) || led(n, v, nv))
}

/// A SPARQL 1.1 Update request: its operations in their order.
pub fn parse_update(text: &str) -> Result<Vec<Operation>, String> {
    let src: Vec<char> = text.chars().collect();
    let t = lex(&src)?;
    let mut p = Parser {
        src: &src, t, i: 0, vars: Vec::new(), prefixes: HashMap::new(), base: String::new(), fresh: 0,
        labels: HashMap::new(), block: 0, agg_ok: false, now: None,
    };
    p.update()
}

pub fn parse(text: &str) -> Result<Ast, String> {
    let src: Vec<char> = text.chars().collect();
    let t = lex(&src)?;
    let mut p = Parser {
        src: &src, t, i: 0, vars: Vec::new(), prefixes: HashMap::new(), base: String::new(), fresh: 0,
        labels: HashMap::new(), block: 0, agg_ok: false, now: None,
    };
    p.query()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resolves_references() {
        let b = "http://a/b/c/d;p?q";
        for (r, want) in [("g", "http://a/b/c/g"), ("./g", "http://a/b/c/g"), ("g/", "http://a/b/c/g/"), ("/g", "http://a/g"),
            ("//g", "http://g"), ("?y", "http://a/b/c/d;p?y"), ("#s", "http://a/b/c/d;p?q#s"), ("../g", "http://a/b/g"),
            ("../../g", "http://a/g"), ("", "http://a/b/c/d;p?q"), ("g?y#s", "http://a/b/c/g?y#s"), ("x:y", "x:y")] {
            assert_eq!(resolve(b, r), want, "{r}");
        }
    }

    #[test]
    fn parses_every_form() {
        for q in [
            "SELECT * WHERE { ?s ?p ?o }",
            "PREFIX : <http://a/> SELECT ?s (COUNT(*) AS ?n) WHERE { ?s :p ?o } GROUP BY ?s HAVING (COUNT(*) > 2) ORDER BY DESC(?n) LIMIT 3 OFFSET 1",
            "BASE <http://a/> SELECT ?s WHERE { ?s <p>/<q>* ?o . ?o ^<r>|!(<s>|^<t>) ?z }",
            "SELECT ?s WHERE { GRAPH ?g { ?s ?p ?o } MINUS { ?s a <http://a/C> } FILTER NOT EXISTS { ?s <http://a/p> 1 } }",
            "SELECT ?x WHERE { VALUES (?a ?b) { (1 UNDEF) (\"x\"@en <http://a/b>) } BIND(?a + 2 * -3 AS ?x) }",
            "SELECT ?s WHERE { { SELECT ?s (MAX(?o) AS ?m) WHERE { ?s ?p ?o } GROUP BY ?s } FILTER(?m IN (1, 2) && ?s NOT IN (<http://a/b>)) }",
            "SELECT ?s FROM <http://a/g> FROM NAMED <http://a/h> WHERE { ?s ?p [ <http://a/p> ( 1 2 ) ] ; <http://a/q> _:b }",
            "CONSTRUCT { ?s <http://a/p> ?o } WHERE { ?s ?p ?o } LIMIT 5",
            "CONSTRUCT WHERE { ?s <http://a/p> ?o }",
            "DESCRIBE <http://a/b> ?x WHERE { ?x ?p 1 }",
            "DESCRIBE *  { ?x ?p 1 }",
            "ASK { ?s ?p \"\"\"long \"string\" here\"\"\" , 'x', 1.5, -2, 3e0, true }",
            "SELECT (GROUP_CONCAT(DISTINCT ?o; SEPARATOR=', ') AS ?all) (IF(BOUND(?s), xsd:integer(?o), COALESCE(?a, 1)) AS ?y) WHERE { ?s ?p ?o }"
                .replace("xsd:", "<http://www.w3.org/2001/XMLSchema#integer>").replace("#integer>integer", "#integer>").as_str(),
            "SELECT ?s WHERE { ?s ?p ?o } VALUES ?s { <http://a/b> }",
        ] {
            parse(q).unwrap_or_else(|e| panic!("{q}: {e}"));
        }
        for q in ["SELECT ?s WHERE { ?s ?p ?o", "SELECT ?s WHERE { ?s ?p ?o } LIMIT x", "SELECT ?s WHERE { ?s x:p ?o }",
            "SELECT ?s WHERE { ?s ?p ?o FILTER(NOSUCH(?o)) }", "INSERT DATA { <a> <b> <c> }", "SELECT ?s WHERE { ?s ?p ?o FILTER(STRLEN()) }",
            "SELECT ?s WHERE { ?s ?p ?o FILTER(COUNT(?o) > 1) }"] {
            assert!(parse(q).is_err(), "{q}");
        }
    }
}
