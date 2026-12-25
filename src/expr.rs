// Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later
//! SPARQL expressions: the values of terms, the operators and the built-in functions (sections 17.2 to 17.4 of the
//! recommendation), following the rules of the first TriGraph engine, which was written in Python.
//!
//! A value keeps what is needed to work with it: a number is held as a number, a date as a date. Where its own
//! lexical form and datatype are asked for (STR, DATATYPE, sameTerm, writing it out), they are read from where the
//! term came from: the store, the query text, or the value itself for a term made by a function.

use std::borrow::Cow;
use std::cell::RefCell;
use std::cmp::Ordering;
use std::rc::Rc;

use crate::eval::Val;
use crate::hash;
use crate::regex::{self, Regex};
use crate::registry::{DT_BLANK, DT_IRI};
use crate::sparql::{Expr, Op};
use crate::store::Store;
use crate::term::{Term, XSD};

/// What an expression is evaluated in: the store, and for a query that goes beyond the join engine the terms it
/// made itself, EXISTS, and the BASE of the query.
pub trait Scope {
    fn store(&self) -> &Store;
    /// the term a row's cell stands for when it is not in the store
    fn term(&self, _x: u32) -> Option<Term> {
        None
    }
    /// does the pattern match with the row's values put in?
    fn exists(&self, _pattern: &crate::syntax::Node, _row: &[Val]) -> Option<bool> {
        None
    }
    fn base(&self) -> &str {
        ""
    }
    /// the label of a blank node for BNODE(): a new one, or with a text the one that text has in this row
    fn bnode(&self, _label: Option<&str>) -> Option<String> {
        None
    }
}

impl Scope for Store {
    fn store(&self) -> &Store {
        self
    }
}

pub const RDF_LANGSTRING: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#langString";

// ---------------------------------------------------------------- numbers

/// A decimal number: `m` divided by ten to the power `s`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Dec {
    m: i128,
    s: u32,
}

const TEN: i128 = 10;

impl Dec {
    fn parse(t: &str) -> Option<Dec> {
        let (neg, body) = match t.as_bytes().first()? {
            b'-' => (true, &t[1..]),
            b'+' => (false, &t[1..]),
            _ => (false, t),
        };
        let (mut m, mut s, mut digits, mut point) = (0i128, 0u32, 0, false);
        for c in body.bytes() {
            match c {
                b'0'..=b'9' => {
                    m = m.checked_mul(10)?.checked_add((c - b'0') as i128)?;
                    digits += 1;
                    if point {
                        s += 1;
                    }
                }
                b'.' if !point => point = true,
                _ => return None,
            }
        }
        (digits > 0).then_some(Dec { m: if neg { -m } else { m }, s })
    }

    fn norm(mut self) -> Dec {
        while self.s > 0 && self.m % 10 == 0 {
            self.m /= 10;
            self.s -= 1;
        }
        self
    }

    fn to_f64(self) -> f64 {
        self.m as f64 / 10f64.powi(self.s as i32)
    }

    /// Both numbers over one power of ten.
    fn align(a: Dec, b: Dec) -> Option<(i128, i128, u32)> {
        let s = a.s.max(b.s);
        Some((a.m.checked_mul(TEN.checked_pow(s - a.s)?)?, b.m.checked_mul(TEN.checked_pow(s - b.s)?)?, s))
    }

    fn cmp(a: Dec, b: Dec) -> Ordering {
        match Dec::align(a, b) {
            Some((x, y, _)) => x.cmp(&y),
            None => a.to_f64().partial_cmp(&b.to_f64()).unwrap_or(Ordering::Equal),
        }
    }

    fn text(self) -> String {
        let d = self.norm();
        let digits = d.m.unsigned_abs().to_string();
        let s = d.s as usize;
        let body = if s == 0 {
            format!("{digits}.0")
        } else if digits.len() > s {
            format!("{}.{}", &digits[..digits.len() - s], &digits[digits.len() - s..])
        } else {
            format!("0.{}{}", "0".repeat(s - digits.len()), digits)
        };
        if d.m < 0 { format!("-{body}") } else { body }
    }

    fn floor(self) -> Dec {
        let p = TEN.pow(self.s);
        Dec { m: self.m.div_euclid(p), s: 0 }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Num {
    Int(i128),
    Dec(Dec),
    Flt(f64),
    Dbl(f64),
}

impl Num {
    fn rank(&self) -> u8 {
        match self {
            Num::Int(_) => 0,
            Num::Dec(_) => 1,
            Num::Flt(_) => 2,
            Num::Dbl(_) => 3,
        }
    }

    pub fn f64(&self) -> f64 {
        match self {
            Num::Int(x) => *x as f64,
            Num::Dec(d) => d.to_f64(),
            Num::Flt(x) | Num::Dbl(x) => *x,
        }
    }

    fn dec(&self) -> Option<Dec> {
        match self {
            Num::Int(x) => Some(Dec { m: *x, s: 0 }),
            Num::Dec(d) => Some(*d),
            Num::Flt(x) | Num::Dbl(x) => x.is_finite().then(|| Dec::parse(&format!("{x}"))).flatten(),
        }
    }

    fn is_nan(&self) -> bool {
        matches!(self, Num::Flt(x) | Num::Dbl(x) if x.is_nan())
    }

    fn datatype(&self) -> &'static str {
        ["integer", "decimal", "float", "double"][self.rank() as usize]
    }

    /// The lexical form of a number made by a function.
    fn text(&self) -> String {
        match self {
            Num::Int(x) => x.to_string(),
            Num::Dec(d) => d.text(),
            Num::Flt(x) | Num::Dbl(x) => float_text(*x),
        }
    }

    fn with_rank(rank: u8, x: f64) -> Num {
        if rank == 2 { Num::Flt(x) } else { Num::Dbl(x) }
    }
}

fn float_text(x: f64) -> String {
    if x.is_nan() {
        return "NaN".into();
    }
    if x.is_infinite() {
        return if x > 0.0 { "INF".into() } else { "-INF".into() };
    }
    let s = format!("{x:?}");
    match s.split_once('e') {
        Some((m, e)) => {
            let e: i32 = e.parse().unwrap_or(0);
            format!("{m}e{}{:02}", if e < 0 { '-' } else { '+' }, e.abs())
        }
        None => s,
    }
}

/// None when the two cannot be put in order (one is NaN).
fn num_cmp(a: &Num, b: &Num) -> Option<Ordering> {
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => Some(x.cmp(y)),
        (Num::Int(_) | Num::Dec(_), Num::Int(_) | Num::Dec(_)) => Some(Dec::cmp(a.dec()?, b.dec()?)),
        _ => a.f64().partial_cmp(&b.f64()),
    }
}

fn arithmetic(op: char, a: &Num, b: &Num) -> Option<Num> {
    let mut rank = a.rank().max(b.rank());
    if op == '/' && rank == 0 {
        rank = 1;
    }
    match rank {
        0 => {
            let (Num::Int(x), Num::Int(y)) = (a, b) else { return None };
            Some(Num::Int(match op {
                '+' => x.checked_add(*y)?,
                '-' => x.checked_sub(*y)?,
                _ => x.checked_mul(*y)?,
            }))
        }
        1 => {
            let (x, y) = (a.dec()?, b.dec()?);
            Some(Num::Dec(match op {
                '+' | '-' => {
                    let (p, q, s) = Dec::align(x, y)?;
                    Dec { m: if op == '+' { p.checked_add(q)? } else { p.checked_sub(q)? }, s }
                }
                '*' => Dec { m: x.m.checked_mul(y.m)?, s: x.s + y.s },
                _ => {
                    if y.m == 0 {
                        return None;
                    }
                    // the dividend is scaled up as far as it goes
                    let (mut m, mut s) = (x.m, x.s as i64 - y.s as i64);
                    while s < 60 {
                        match m.checked_mul(10) {
                            Some(v) if v.unsigned_abs() < 10u128.pow(37) => {
                                m = v;
                                s += 1;
                            }
                            _ => break,
                        }
                    }
                    let mut q = m / y.m;
                    let mut rest = m % y.m != 0;
                    // 28 digits are kept, the last one rounded (to the even digit when the rest is exactly a half)
                    let digits = q.unsigned_abs().to_string().len() as u32;
                    if digits > 28 {
                        let drop = TEN.pow(digits - 28);
                        let (head, tail) = (q / drop, (q % drop).abs());
                        let half = drop / 2;
                        let up = tail > half || (tail == half && (rest || head % 2 != 0));
                        rest = rest || tail != 0;
                        q = if up { head + q.signum() } else { head };
                        s -= (digits - 28) as i64;
                    }
                    let _ = rest;
                    if s < 0 {
                        q = q.checked_mul(TEN.checked_pow((-s) as u32)?)?;
                        s = 0;
                    }
                    Dec { m: q, s: s as u32 }
                }
            }.norm()))
        }
        _ => {
            let (x, y) = (a.f64(), b.f64());
            Some(Num::with_rank(rank, match op {
                '+' => x + y,
                '-' => x - y,
                '*' => x * y,
                _ => x / y,
            }))
        }
    }
}

fn parse_int(t: &str) -> Option<i128> {
    let digits = t.strip_prefix(['+', '-']).unwrap_or(t);
    if digits.is_empty() || !digits.bytes().all(|c| c.is_ascii_digit()) {
        return None;
    }
    t.strip_prefix('+').unwrap_or(t).parse().ok()
}

fn parse_float(t: &str) -> Option<f64> {
    match t {
        "INF" | "+INF" => return Some(f64::INFINITY),
        "-INF" => return Some(f64::NEG_INFINITY),
        "NaN" => return Some(f64::NAN),
        _ => {}
    }
    let body = t.strip_prefix(['+', '-']).unwrap_or(t);
    let (mantissa, exponent) = match body.find(['e', 'E']) {
        Some(k) => (&body[..k], Some(&body[k + 1..])),
        None => (body, None),
    };
    let digits = mantissa.bytes().filter(|c| c.is_ascii_digit()).count();
    if digits == 0 || digits + mantissa.bytes().filter(|c| *c == b'.').count().min(1) != mantissa.len() {
        return None;
    }
    if let Some(e) = exponent {
        let e = e.strip_prefix(['+', '-']).unwrap_or(e);
        if e.is_empty() || !e.bytes().all(|c| c.is_ascii_digit()) {
            return None;
        }
    }
    t.strip_prefix('+').unwrap_or(t).parse().ok()
}

// ---------------------------------------------------------------- dates

#[derive(Clone, Copy, Debug)]
pub struct Date {
    y: i64,
    mo: u8,
    d: u8,
    h: u8,
    mi: u8,
    s: u8,
    micro: u32,
    /// minutes east of UTC
    tz: Option<i32>,
    date_only: bool,
}

fn days_from_civil(y: i64, m: u8, d: u8) -> i64 {
    let y = if m <= 2 { y - 1 } else { y };
    let era = y.div_euclid(400);
    let yoe = y.rem_euclid(400);
    let mp = (m as i64 + 9) % 12;
    let doy = (153 * mp + 2) / 5 + d as i64 - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146097 + doe - 719468
}

fn civil_from_days(z: i64) -> (i64, u8, u8) {
    let z = z + 719468;
    let era = z.div_euclid(146097);
    let doe = z.rem_euclid(146097);
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = (doy - (153 * mp + 2) / 5 + 1) as u8;
    let m = (if mp < 10 { mp + 3 } else { mp - 9 }) as u8;
    (yoe + era * 400 + if m <= 2 { 1 } else { 0 }, m, d)
}

fn two(b: &[u8]) -> Option<u8> {
    (b.len() == 2 && b[0].is_ascii_digit() && b[1].is_ascii_digit()).then(|| (b[0] - b'0') * 10 + b[1] - b'0')
}

impl Date {
    fn zone(t: &str) -> Option<Option<i32>> {
        if t.is_empty() {
            return Some(None);
        }
        if t == "Z" {
            return Some(Some(0));
        }
        let b = t.as_bytes();
        if b.len() != 6 || b[3] != b':' || !matches!(b[0], b'+' | b'-') {
            return None;
        }
        let minutes = two(&b[1..3])? as i32 * 60 + two(&b[4..6])? as i32;
        Some(Some(if b[0] == b'-' { -minutes } else { minutes }))
    }

    /// An xsd:dateTime (`date_only` false) or xsd:date.
    fn parse(t: &str, date_only: bool) -> Option<Date> {
        let t = t.trim();
        let (neg, body) = match t.strip_prefix('-') {
            Some(rest) => (true, rest),
            None => (false, t),
        };
        let dash = body.find('-')?;
        if dash < 4 || !body[..dash].bytes().all(|c| c.is_ascii_digit()) {
            return None;
        }
        let y: i64 = body[..dash].parse().ok()?;
        let rest = body[dash..].as_bytes();
        // -MM-DD
        if rest.len() < 6 || rest[3] != b'-' {
            return None;
        }
        let (mo, d) = (two(&rest[1..3])?, two(&rest[4..6])?);
        let y = if neg { -y } else { y };
        let leap = y % 4 == 0 && (y % 100 != 0 || y % 400 == 0);
        let days = [31, if leap { 29 } else { 28 }, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
        if !(1..=12).contains(&mo) || d < 1 || d > days[mo as usize - 1] {
            return None;
        }
        let tail = &body[dash + 6..];
        if date_only {
            return Some(Date { y, mo, d, h: 0, mi: 0, s: 0, micro: 0, tz: Date::zone(tail)?, date_only: true });
        }
        let tb = tail.as_bytes();
        if tb.len() < 9 || tb[0] != b'T' || tb[3] != b':' || tb[6] != b':' {
            return None;
        }
        let (h, mi, s) = (two(&tb[1..3])?, two(&tb[4..6])?, two(&tb[7..9])?);
        if h > 23 || mi > 59 || s > 59 {
            return None;
        }
        let mut k = 9;
        let mut micro = 0u32;
        if tb.get(9) == Some(&b'.') {
            k = 10;
            let mut scale = 100_000u32;
            while tb.get(k).is_some_and(|c| c.is_ascii_digit()) {
                micro += (tb[k] - b'0') as u32 * scale;
                scale /= 10;
                k += 1;
            }
            if k == 10 {
                return None;
            }
        }
        Some(Date { y, mo, d, h, mi, s, micro, tz: Date::zone(&tail[k..])?, date_only: false })
    }

    /// Millionths of a second since 1970; a value without a time zone counts as UTC.
    fn instant(&self) -> i128 {
        let secs = days_from_civil(self.y, self.mo, self.d) as i128 * 86400 + self.h as i128 * 3600 + self.mi as i128 * 60
            + self.s as i128 - self.tz.unwrap_or(0) as i128 * 60;
        secs * 1_000_000 + self.micro as i128
    }

    fn zone_text(&self) -> String {
        match self.tz {
            None => String::new(),
            Some(0) => "Z".into(),
            Some(m) => format!("{}{:02}:{:02}", if m < 0 { '-' } else { '+' }, m.abs() / 60, m.abs() % 60),
        }
    }

    fn text(&self) -> String {
        let date = format!("{:04}-{:02}-{:02}", self.y, self.mo, self.d);
        if self.date_only {
            return format!("{date}{}", self.zone_text());
        }
        let frac = if self.micro == 0 { String::new() } else { format!(".{:06}", self.micro).trim_end_matches('0').to_string() };
        format!("{date}T{:02}:{:02}:{:02}{frac}{}", self.h, self.mi, self.s, self.zone_text())
    }
}

/// The present moment as an xsd:dateTime in UTC.
pub fn now_text() -> String {
    let since = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap_or_default();
    let secs = since.as_secs() as i64;
    let (y, mo, d) = civil_from_days(secs.div_euclid(86400));
    let rest = secs.rem_euclid(86400);
    Date { y, mo, d, h: (rest / 3600) as u8, mi: (rest % 3600 / 60) as u8, s: (rest % 60) as u8, micro: since.subsec_micros(),
        tz: Some(0), date_only: false }.text()
}

// ---------------------------------------------------------------- values

/// Where a literal's own lexical form and datatype are found.
#[derive(Clone, Debug)]
pub enum Org<'a> {
    /// nowhere: the value was made by a function and is written in the usual form of its type
    Made,
    /// in the store: role and ID
    At(u8, u64),
    /// in the query text
    Term(&'a Term),
    /// made by a function with this lexical form and datatype
    Own(Box<(String, String)>),
}

#[derive(Clone, Debug)]
pub enum Ev<'a> {
    Err,
    Iri(Cow<'a, str>),
    Blank(Cow<'a, str>),
    Bool(bool, Org<'a>),
    Num(Num, Org<'a>),
    Date(Date, Org<'a>),
    /// a string: its text and its language tag ("" for none)
    Str(Cow<'a, str>, Cow<'a, str>),
    /// any other literal: lexical form and datatype
    Lit(Cow<'a, str>, Cow<'a, str>),
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Str,
    Bool,
    Int,
    Dec,
    Flt,
    Dbl,
    DateTime,
    Date,
    Other,
}

fn kind_of(datatype: &str) -> Kind {
    match datatype.strip_prefix(XSD) {
        Some("string") => Kind::Str,
        Some("boolean") => Kind::Bool,
        Some("integer" | "nonPositiveInteger" | "negativeInteger" | "long" | "int" | "short" | "byte" | "nonNegativeInteger"
            | "unsignedLong" | "unsignedInt" | "unsignedShort" | "unsignedByte" | "positiveInteger") => Kind::Int,
        Some("decimal") => Kind::Dec,
        Some("float") => Kind::Flt,
        Some("double") => Kind::Dbl,
        Some("dateTime") => Kind::DateTime,
        Some("date") => Kind::Date,
        _ => Kind::Other,
    }
}

enum Read {
    Bool(bool),
    Num(Num),
    Date(Date),
    No,
}

/// What a lexical form says in a datatype; No when it does not fit it (the literal is then only a term).
fn read(kind: Kind, lex: &str) -> Read {
    let t = lex.trim();
    match kind {
        Kind::Bool => match lex {
            "true" | "1" => Read::Bool(true),
            "false" | "0" => Read::Bool(false),
            _ => Read::No,
        },
        Kind::Int => parse_int(t).map(|x| Read::Num(Num::Int(x))).unwrap_or(Read::No),
        Kind::Dec => Dec::parse(t).map(|x| Read::Num(Num::Dec(x))).unwrap_or(Read::No),
        Kind::Flt => parse_float(t).map(|x| Read::Num(Num::Flt(x))).unwrap_or(Read::No),
        Kind::Dbl => parse_float(t).map(|x| Read::Num(Num::Dbl(x))).unwrap_or(Read::No),
        Kind::DateTime => Date::parse(t, false).map(Read::Date).unwrap_or(Read::No),
        Kind::Date => Date::parse(t, true).map(Read::Date).unwrap_or(Read::No),
        Kind::Str | Kind::Other => Read::No,
    }
}

pub fn is_numeric_term(t: &Term) -> bool {
    match t {
        Term::Literal { value, datatype } => matches!(read(kind_of(datatype), value), Read::Num(_)),
        _ => false,
    }
}

/// The value of a term written in the query.
pub fn constant(t: &Term) -> Ev<'_> {
    match t {
        Term::Iri(i) => Ev::Iri(Cow::Borrowed(i)),
        Term::Blank(b) => Ev::Blank(Cow::Borrowed(b)),
        Term::Literal { value, datatype } => {
            if let Some(tag) = datatype.strip_prefix('@') {
                return Ev::Str(Cow::Borrowed(value), Cow::Borrowed(tag));
            }
            let kind = kind_of(datatype);
            if kind == Kind::Str {
                return Ev::Str(Cow::Borrowed(value), Cow::Borrowed(""));
            }
            match read(kind, value) {
                Read::Bool(b) => Ev::Bool(b, Org::Term(t)),
                Read::Num(n) => Ev::Num(n, Org::Term(t)),
                Read::Date(d) => Ev::Date(d, Org::Term(t)),
                Read::No => Ev::Lit(Cow::Borrowed(value), Cow::Borrowed(datatype)),
            }
        }
    }
}

/// The value of a term the query made itself.
pub fn owned<'a>(t: Term) -> Ev<'a> {
    match t {
        Term::Iri(i) => Ev::Iri(Cow::Owned(i)),
        Term::Blank(b) => Ev::Blank(Cow::Owned(b)),
        Term::Literal { value, datatype } => match datatype.strip_prefix('@') {
            Some(tag) => Ev::Str(Cow::Owned(value), Cow::Owned(tag.to_string())),
            None => made_literal(value, datatype),
        },
    }
}

/// A literal made by a function from a lexical form and a datatype.
fn made_literal<'a>(lex: String, datatype: String) -> Ev<'a> {
    let kind = kind_of(&datatype);
    if kind == Kind::Str {
        return Ev::Str(Cow::Owned(lex), Cow::Borrowed(""));
    }
    match read(kind, &lex) {
        Read::Bool(b) => Ev::Bool(b, Org::Own(Box::new((lex, datatype)))),
        Read::Num(n) => Ev::Num(n, Org::Own(Box::new((lex, datatype)))),
        Read::Date(d) => Ev::Date(d, Org::Own(Box::new((lex, datatype)))),
        Read::No => Ev::Lit(Cow::Owned(lex), Cow::Owned(datatype)),
    }
}

/// The value of a row's cell.
pub fn value<'a>(st: &Store, v: Val) -> Ev<'a> {
    match v {
        Val::None | Val::X(_) => Ev::Err,
        Val::I(n) => Ev::Num(Num::Int(n as i128), Org::Made),
        Val::T(role, id) => {
            let r = role as usize;
            match st.id_dt(id) {
                DT_IRI => Ev::Iri(Cow::Owned(st.lexical(r, id))),
                DT_BLANK => Ev::Blank(Cow::Owned(st.lexical(r, id))),
                dt => {
                    let name = st.datatypes.names[dt as usize].as_str();
                    if let Some(tag) = name.strip_prefix('@') {
                        return Ev::Str(Cow::Owned(st.lexical(r, id)), Cow::Owned(tag.to_string()));
                    }
                    if let Some(real) = name.strip_prefix("invalid:") {
                        return Ev::Lit(Cow::Owned(st.lexical(r, id)), Cow::Owned(real.to_string()));
                    }
                    let kind = kind_of(name);
                    match kind {
                        Kind::Str => Ev::Str(Cow::Owned(st.lexical(r, id)), Cow::Borrowed("")),
                        Kind::Other => Ev::Lit(Cow::Owned(st.lexical(r, id)), Cow::Owned(name.to_string())),
                        // read from where the text lies: no string is made
                        _ => match st.with_lexical(r, id, |_, d| read(kind, d)) {
                            Read::Bool(b) => Ev::Bool(b, Org::At(role, id)),
                            Read::Num(n) => Ev::Num(n, Org::At(role, id)),
                            Read::Date(d) => Ev::Date(d, Org::At(role, id)),
                            Read::No => Ev::Lit(Cow::Owned(st.lexical(r, id)), Cow::Owned(name.to_string())),
                        },
                    }
                }
            }
        }
    }
}

fn org_parts(st: &Store, org: &Org, made: impl FnOnce() -> (String, String)) -> (String, String) {
    match org {
        Org::Made => made(),
        Org::At(role, id) => {
            let name = &st.datatypes.names[st.id_dt(*id) as usize];
            (st.lexical(*role as usize, *id), name.strip_prefix("invalid:").unwrap_or(name).to_string())
        }
        Org::Term(Term::Literal { value, datatype }) => (value.clone(), datatype.clone()),
        Org::Term(_) => made(),
        Org::Own(b) => (b.0.clone(), b.1.clone()),
    }
}

/// The term a value stands for; None for an error.
pub fn term_of(st: &Store, v: &Ev) -> Option<Term> {
    Some(match v {
        Ev::Err => return None,
        Ev::Iri(i) => Term::Iri(i.to_string()),
        Ev::Blank(b) => Term::Blank(b.to_string()),
        Ev::Str(s, lang) => Term::Literal {
            value: s.to_string(),
            datatype: if lang.is_empty() { format!("{XSD}string") } else { format!("@{lang}") },
        },
        Ev::Lit(s, dt) => Term::Literal { value: s.to_string(), datatype: dt.to_string() },
        Ev::Bool(b, org) => {
            let (value, datatype) = org_parts(st, org, || (b.to_string(), format!("{XSD}boolean")));
            Term::Literal { value, datatype }
        }
        Ev::Num(n, org) => {
            let (value, datatype) = org_parts(st, org, || (n.text(), format!("{XSD}{}", n.datatype())));
            Term::Literal { value, datatype }
        }
        Ev::Date(d, org) => {
            let (value, datatype) = org_parts(st, org, || (d.text(), format!("{XSD}{}", if d.date_only { "date" } else { "dateTime" })));
            Term::Literal { value, datatype }
        }
    })
}

fn made_bool<'a>(b: bool) -> Ev<'a> {
    Ev::Bool(b, Org::Made)
}

fn made_str<'a>(s: String) -> Ev<'a> {
    Ev::Str(Cow::Owned(s), Cow::Borrowed(""))
}

fn made_int<'a>(n: i128) -> Ev<'a> {
    Ev::Num(Num::Int(n), Org::Made)
}

// ---------------------------------------------------------------- truth, equality, order

/// Effective boolean value (17.2.2); None when the value has none.
pub fn ebv(v: &Ev) -> Option<bool> {
    match v {
        Ev::Bool(b, _) => Some(*b),
        Ev::Num(n, _) => Some(n.f64() != 0.0 && !n.is_nan()),
        Ev::Str(s, _) => Some(!s.is_empty()),
        _ => None,
    }
}

/// The order of two values for "<", ">", "<=", ">="; None when they cannot be compared.
fn compare(a: &Ev, b: &Ev) -> Option<Ordering> {
    match (a, b) {
        (Ev::Num(x, _), Ev::Num(y, _)) => num_cmp(x, y),
        (Ev::Str(x, lx), Ev::Str(y, ly)) if lx.is_empty() && ly.is_empty() => Some(x.cmp(y)),
        (Ev::Bool(x, _), Ev::Bool(y, _)) => Some(x.cmp(y)),
        (Ev::Date(x, _), Ev::Date(y, _)) => Some(x.instant().cmp(&y.instant())),
        _ => None,
    }
}

/// The "=" operator: the same term, or equal values (17.4.1.7). None for literals of types not known here.
fn same_value(a: &Ev, b: &Ev) -> Option<bool> {
    Some(match (a, b) {
        (Ev::Err, _) | (_, Ev::Err) => return None,
        (Ev::Iri(x), Ev::Iri(y)) | (Ev::Blank(x), Ev::Blank(y)) => x == y,
        // NaN is equal to nothing, itself included (op:numeric-equal)
        (Ev::Num(x, _), Ev::Num(y, _)) => num_cmp(x, y) == Some(Ordering::Equal),
        (Ev::Str(x, lx), Ev::Str(y, ly)) => x == y && lx == ly,
        (Ev::Bool(x, _), Ev::Bool(y, _)) => x == y,
        (Ev::Date(x, _), Ev::Date(y, _)) => x.instant() == y.instant(),
        (Ev::Lit(x, dx), Ev::Lit(y, dy)) => {
            if x == y && dx == dy {
                true
            } else {
                return None;
            }
        }
        (Ev::Lit(..), Ev::Num(..) | Ev::Str(..) | Ev::Bool(..) | Ev::Date(..))
        | (Ev::Num(..) | Ev::Str(..) | Ev::Bool(..) | Ev::Date(..), Ev::Lit(..)) => return None,
        _ => false,
    })
}

fn same_term(st: &Store, a: &Ev, b: &Ev) -> bool {
    match (a, b) {
        (Ev::Err, _) | (_, Ev::Err) => false,
        (Ev::Iri(x), Ev::Iri(y)) | (Ev::Blank(x), Ev::Blank(y)) => x == y,
        (Ev::Str(x, lx), Ev::Str(y, ly)) | (Ev::Lit(x, lx), Ev::Lit(y, ly)) => x == y && lx == ly,
        (Ev::Iri(_) | Ev::Blank(_) | Ev::Str(..), _) | (_, Ev::Iri(_) | Ev::Blank(_) | Ev::Str(..)) => false,
        _ => term_of(st, a) == term_of(st, b),
    }
}

/// ORDER BY (15.1): unbound, blank nodes, IRIs, then literals: strings, numbers, dates, booleans, the rest.
pub fn order(a: &Ev, b: &Ev) -> Ordering {
    fn class(e: &Ev) -> (u8, u8) {
        match e {
            Ev::Err => (0, 0),
            Ev::Blank(_) => (1, 0),
            Ev::Iri(_) => (2, 0),
            Ev::Str(..) => (3, 0),
            Ev::Num(..) => (3, 1),
            Ev::Date(..) => (3, 2),
            Ev::Bool(..) => (3, 3),
            Ev::Lit(..) => (3, 4),
        }
    }
    class(a).cmp(&class(b)).then_with(|| match (a, b) {
        (Ev::Blank(x), Ev::Blank(y)) | (Ev::Iri(x), Ev::Iri(y)) => x.cmp(y),
        (Ev::Str(x, lx), Ev::Str(y, ly)) => x.cmp(y).then_with(|| lx.cmp(ly)),
        (Ev::Num(x, _), Ev::Num(y, _)) => {
            // NaN sorts as zero
            let zero = Num::Dbl(0.0);
            let (x, y) = (if x.is_nan() { &zero } else { x }, if y.is_nan() { &zero } else { y });
            num_cmp(x, y).unwrap_or(Ordering::Equal)
        }
        (Ev::Date(x, _), Ev::Date(y, _)) => x.instant().cmp(&y.instant()),
        (Ev::Bool(x, _), Ev::Bool(y, _)) => x.cmp(y),
        (Ev::Lit(x, dx), Ev::Lit(y, dy)) => dx.cmp(dy).then_with(|| x.cmp(y)),
        _ => Ordering::Equal,
    })
}

/// A key that is the same for any two values "=" finds equal, for joining on FILTER(?a = ?b). None for a value "="
/// gives an error on.
pub fn eq_key(v: &Ev) -> Option<String> {
    Some(match v {
        Ev::Err => return None,
        Ev::Num(n, _) => {
            if n.is_nan() {
                return None;
            }
            let x = n.f64();
            format!("n{}", if x == 0.0 { 0.0 } else { x })
        }
        Ev::Bool(b, _) => format!("t{b}"),
        Ev::Date(d, _) => format!("d{}", d.instant()),
        Ev::Str(s, lang) => format!("s{lang}\u{1}{s}"),
        Ev::Lit(s, dt) => format!("l{dt}\u{1}{s}"),
        Ev::Iri(s) => format!("i{s}"),
        Ev::Blank(s) => format!("b{s}"),
    })
}

// ---------------------------------------------------------------- functions

fn string<'v, 'a>(v: &'v Ev<'a>) -> Option<(&'v str, &'v str)> {
    match v {
        Ev::Str(s, lang) => Some((s, lang)),
        _ => None,
    }
}

fn simple<'v>(v: &'v Ev) -> Option<&'v str> {
    match v {
        Ev::Str(s, lang) if lang.is_empty() => Some(s),
        _ => None,
    }
}

fn lang_str<'a>(text: String, lang: &str) -> Ev<'a> {
    Ev::Str(Cow::Owned(text), Cow::Owned(lang.to_string()))
}

/// The two strings of CONTAINS, STRSTARTS and the like, when their language tags go together (17.4.3.1.1).
fn pair<'v>(a: &'v Ev, b: &'v Ev) -> Option<(&'v str, &'v str, &'v str)> {
    let ((x, lx), (y, ly)) = (string(a)?, string(b)?);
    (ly.is_empty() || lx == ly).then_some((x, lx, y))
}

thread_local! {
    /// the pattern compiled last on this thread: a REGEX is asked row after row with the same pattern
    static LAST: RefCell<Option<(String, String, Rc<Regex>)>> = const { RefCell::new(None) };
}

fn compiled(pattern: &str, flags: &str) -> Option<Rc<Regex>> {
    LAST.with(|last| {
        let mut last = last.borrow_mut();
        if let Some((p, f, r)) = last.as_ref() {
            if p == pattern && f == flags {
                return Some(Rc::clone(r));
            }
        }
        let r = Rc::new(regex::compile(pattern, flags).ok()?);
        *last = Some((pattern.to_string(), flags.to_string(), Rc::clone(&r)));
        Some(r)
    })
}

fn xp_round(x: f64) -> f64 {
    (x + 0.5).floor()
}

fn rounded<'a>(v: &Ev<'a>, how: u8) -> Ev<'a> {
    let Ev::Num(n, _) = v else { return Ev::Err };
    Ev::Num(match n {
        Num::Int(x) => Num::Int(*x),
        Num::Dec(d) => Num::Dec(match how {
            0 => {
                let f = d.floor();
                if Dec::cmp(f, *d) == Ordering::Equal { f } else { Dec { m: f.m + 1, s: 0 } }
            }
            1 => d.floor(),
            _ => match arithmetic('+', n, &Num::Dec(Dec { m: 5, s: 1 })) {
                Some(Num::Dec(x)) => x.floor(),
                _ => return Ev::Err,
            },
        }),
        Num::Flt(x) | Num::Dbl(x) => {
            let r = if !x.is_finite() { *x } else { match how { 0 => x.ceil(), 1 => x.floor(), _ => xp_round(*x) } };
            Num::with_rank(n.rank(), r)
        }
    }, Org::Made)
}

fn substr<'a>(s: &Ev, start: &Ev, length: Option<&Ev>) -> Ev<'a> {
    let (Some((text, lang)), Ev::Num(st, _)) = (string(s), start) else { return Ev::Err };
    let first = xp_round(st.f64());
    let last = match length {
        None => f64::INFINITY,
        Some(Ev::Num(l, _)) => first + xp_round(l.f64()),
        Some(_) => return Ev::Err,
    };
    if first.is_nan() || last.is_nan() {
        return lang_str(String::new(), lang);
    }
    let chars: Vec<char> = text.chars().collect();
    let (lo, hi) = (first.max(1.0), last.min(chars.len() as f64 + 1.0));
    let out: String = if hi > lo { chars[lo as usize - 1..hi as usize - 1].iter().collect() } else { String::new() };
    lang_str(out, lang)
}

fn replace<'a>(args: &[Ev]) -> Ev<'a> {
    let (Some((text, lang)), Some(pattern), Some(replacement)) = (string(&args[0]), simple(&args[1]), simple(&args[2])) else { return Ev::Err };
    let flags = match args.get(3) {
        None => "",
        Some(f) => match simple(f) {
            Some(f) => f,
            None => return Ev::Err,
        },
    };
    let Some(rx) = compiled(pattern, flags) else { return Ev::Err };
    if rx.matches_empty() {
        return Ev::Err;
    }
    // the replacement: text, or a group for $n; \$ and \\ stand for themselves
    let mut parts: Vec<Result<char, usize>> = Vec::new();
    let r: Vec<char> = replacement.chars().collect();
    let mut i = 0;
    while i < r.len() {
        let c = r[i];
        if c == '\\' && matches!(r.get(i + 1), Some('$' | '\\')) {
            parts.push(Ok(r[i + 1]));
            i += 2;
        } else if c == '$' && r.get(i + 1).is_some_and(|d| d.is_ascii_digit()) {
            let mut n = r[i + 1].to_digit(10).unwrap() as usize;
            let mut j = i + 2;
            while r.get(j).is_some_and(|d| d.is_ascii_digit()) && n * 10 + r[j].to_digit(10).unwrap() as usize <= rx.groups {
                n = n * 10 + r[j].to_digit(10).unwrap() as usize;
                j += 1;
            }
            parts.push(Err(n));
            i = j;
        } else if c == '$' || c == '\\' {
            return Ev::Err;
        } else {
            parts.push(Ok(c));
            i += 1;
        }
    }
    let t: Vec<char> = text.chars().collect();
    let mut out = String::new();
    let mut at = 0;
    while let Some(caps) = rx.find(&t, at) {
        let (a, b) = caps[0].unwrap();
        out.extend(&t[at..a]);
        for p in &parts {
            match p {
                Ok(c) => out.push(*c),
                Err(n) => {
                    if let Some(Some((x, y))) = caps.get(*n) {
                        out.extend(&t[*x..*y]);
                    }
                }
            }
        }
        at = b;
        if at >= t.len() {
            break;
        }
    }
    out.extend(&t[at.min(t.len())..]);
    lang_str(out, lang)
}

fn random() -> u64 {
    use std::hash::{BuildHasher, Hasher};
    static COUNT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let mut h = std::collections::hash_map::RandomState::new().build_hasher();
    h.write_u64(COUNT.fetch_add(1, std::sync::atomic::Ordering::Relaxed));
    h.finish()
}

fn uuid() -> String {
    let (a, b) = (random(), random());
    format!("{:08x}-{:04x}-4{:03x}-{:04x}-{:012x}", a >> 32, (a >> 16) & 0xffff, a & 0xfff, 0x8000 | (b >> 48) & 0x3fff, b & 0xffff_ffff_ffff)
}

fn cast<'a>(st: &Store, iri: &str, v: Ev<'a>) -> Ev<'a> {
    let local = iri.strip_prefix(XSD).unwrap_or("");
    match local {
        "string" => match &v {
            Ev::Err | Ev::Blank(_) => Ev::Err,
            Ev::Iri(i) => made_str(i.to_string()),
            Ev::Str(s, _) | Ev::Lit(s, _) => made_str(s.to_string()),
            _ => match term_of(st, &v) {
                Some(Term::Literal { value, .. }) => made_str(value),
                _ => Ev::Err,
            },
        },
        "boolean" => match &v {
            Ev::Bool(b, _) => made_bool(*b),
            Ev::Num(n, _) => made_bool(n.f64() != 0.0),
            Ev::Str(s, lang) if lang.is_empty() => match s.trim() {
                "true" | "1" => made_bool(true),
                "false" | "0" => made_bool(false),
                _ => Ev::Err,
            },
            _ => Ev::Err,
        },
        "integer" | "decimal" | "float" | "double" => {
            let kind = kind_of(iri);
            let n = match &v {
                Ev::Num(n, _) => *n,
                Ev::Bool(b, _) => Num::Int(*b as i128),
                Ev::Str(s, lang) if lang.is_empty() => match read(kind, s) {
                    Read::Num(n) => n,
                    _ => return Ev::Err,
                },
                _ => return Ev::Err,
            };
            let out = match kind {
                Kind::Int => match n {
                    Num::Int(x) => Num::Int(x),
                    Num::Dec(d) => Num::Int(d.m / TEN.pow(d.s)),
                    Num::Flt(x) | Num::Dbl(x) => {
                        if !x.is_finite() || x.abs() > 1e38 {
                            return Ev::Err;
                        }
                        Num::Int(x.trunc() as i128)
                    }
                },
                Kind::Dec => match n.dec() {
                    Some(d) => Num::Dec(d),
                    None => return Ev::Err,
                },
                Kind::Flt => Num::Flt(n.f64()),
                _ => Num::Dbl(n.f64()),
            };
            Ev::Num(out, Org::Made)
        }
        "dateTime" => {
            let lex = match &v {
                Ev::Str(s, _) | Ev::Lit(s, _) => s.to_string(),
                Ev::Date(..) | Ev::Num(..) | Ev::Bool(..) => match term_of(st, &v) {
                    Some(Term::Literal { value, .. }) => value,
                    _ => return Ev::Err,
                },
                _ => return Ev::Err,
            };
            match Date::parse(&lex, false) {
                Some(d) => Ev::Date(d, Org::Own(Box::new((lex.trim().to_string(), format!("{XSD}dateTime"))))),
                None => Ev::Err,
            }
        }
        _ => Ev::Err,
    }
}

fn call<'a>(sc: &dyn Scope, name: &str, args: &'a [Expr], row: &[Val]) -> Ev<'a> {
    let st = sc.store();
    // the functions that do not take all their arguments as values
    match name {
        "BOUND" => {
            return match &args[0] {
                Expr::Var(x) => made_bool(row[*x] != Val::None),
                _ => Ev::Err,
            };
        }
        "IF" => {
            return match ebv(&eval(sc, &args[0], row)) {
                Some(true) => eval(sc, &args[1], row),
                Some(false) => eval(sc, &args[2], row),
                None => Ev::Err,
            };
        }
        "COALESCE" => {
            for a in args {
                let v = eval(sc, a, row);
                if !matches!(v, Ev::Err) {
                    return v;
                }
            }
            return Ev::Err;
        }
        "BNODE" => {
            let label = match args.first() {
                None => sc.bnode(None),
                Some(a) => match simple(&eval(sc, a, row)) {
                    Some(text) => sc.bnode(Some(text)),
                    None => None,
                },
            };
            return label.map(|l| Ev::Blank(Cow::Owned(l))).unwrap_or(Ev::Err);
        }
        "RAND" => return Ev::Num(Num::Dbl((random() >> 11) as f64 / (1u64 << 53) as f64), Org::Made),
        "UUID" => return Ev::Iri(Cow::Owned(format!("urn:uuid:{}", uuid()))),
        "STRUUID" => return made_str(uuid()),
        _ => {}
    }
    let v: Vec<Ev> = args.iter().map(|a| eval(sc, a, row)).collect();
    if v.iter().any(|x| matches!(x, Ev::Err)) {
        return Ev::Err;
    }
    let date_part = |f: &dyn Fn(&Date) -> Ev<'a>| match &v[0] {
        Ev::Date(d, _) => f(d),
        _ => Ev::Err,
    };
    match name {
        "STR" => match &v[0] {
            Ev::Blank(_) => Ev::Err,
            Ev::Iri(i) => made_str(i.to_string()),
            Ev::Str(s, _) | Ev::Lit(s, _) => made_str(s.to_string()),
            other => match term_of(st, other) {
                Some(Term::Literal { value, .. }) => made_str(value),
                _ => Ev::Err,
            },
        },
        "LANG" => match &v[0] {
            Ev::Str(_, lang) => made_str(lang.to_string()),
            Ev::Iri(_) | Ev::Blank(_) => Ev::Err,
            _ => made_str(String::new()),
        },
        "DATATYPE" => match &v[0] {
            Ev::Iri(_) | Ev::Blank(_) => Ev::Err,
            Ev::Str(_, lang) => Ev::Iri(Cow::Owned(if lang.is_empty() { format!("{XSD}string") } else { RDF_LANGSTRING.to_string() })),
            Ev::Lit(_, dt) => Ev::Iri(Cow::Owned(dt.to_string())),
            other => match term_of(st, other) {
                Some(Term::Literal { datatype, .. }) => Ev::Iri(Cow::Owned(datatype)),
                _ => Ev::Err,
            },
        },
        "LANGMATCHES" => match (simple(&v[0]), simple(&v[1])) {
            (Some(tag), Some(range)) => {
                let (t, r) = (tag.to_lowercase(), range.to_lowercase());
                made_bool(if r == "*" { !t.is_empty() } else { t == r || t.starts_with(&format!("{r}-")) })
            }
            _ => Ev::Err,
        },
        "IRI" | "URI" => match &v[0] {
            Ev::Iri(i) => Ev::Iri(Cow::Owned(i.to_string())),
            other => match simple(other) {
                Some(s) => Ev::Iri(Cow::Owned(crate::syntax::resolve(sc.base(), s))),
                None => Ev::Err,
            },
        },
        "ABS" => match &v[0] {
            Ev::Num(n, _) => Ev::Num(match n {
                Num::Int(x) => Num::Int(x.abs()),
                Num::Dec(d) => Num::Dec(Dec { m: d.m.abs(), s: d.s }),
                Num::Flt(x) => Num::Flt(x.abs()),
                Num::Dbl(x) => Num::Dbl(x.abs()),
            }, Org::Made),
            _ => Ev::Err,
        },
        "CEIL" => rounded(&v[0], 0),
        "FLOOR" => rounded(&v[0], 1),
        "ROUND" => rounded(&v[0], 2),
        "CONCAT" => {
            let mut out = String::new();
            let mut lang: Option<&str> = None;
            let mut mixed = false;
            for x in &v {
                let Some((s, l)) = string(x) else { return Ev::Err };
                out.push_str(s);
                match lang {
                    None => lang = Some(l),
                    Some(known) if known != l => mixed = true,
                    _ => {}
                }
            }
            lang_str(out, if mixed { "" } else { lang.unwrap_or("") })
        }
        "SUBSTR" => substr(&v[0], &v[1], v.get(2)),
        "STRLEN" => match string(&v[0]) {
            Some((s, _)) => made_int(s.chars().count() as i128),
            None => Ev::Err,
        },
        "REPLACE" => replace(&v),
        "UCASE" | "LCASE" => match string(&v[0]) {
            Some((s, lang)) => lang_str(if name == "UCASE" { s.to_uppercase() } else { s.to_lowercase() }, lang),
            None => Ev::Err,
        },
        "ENCODE_FOR_URI" => match string(&v[0]) {
            Some((s, _)) => {
                let mut out = String::new();
                for b in s.bytes() {
                    if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'.' | b'_' | b'~') {
                        out.push(b as char);
                    } else {
                        out.push_str(&format!("%{b:02X}"));
                    }
                }
                made_str(out)
            }
            None => Ev::Err,
        },
        "CONTAINS" => pair(&v[0], &v[1]).map(|(a, _, b)| made_bool(a.contains(b))).unwrap_or(Ev::Err),
        "STRSTARTS" => pair(&v[0], &v[1]).map(|(a, _, b)| made_bool(a.starts_with(b))).unwrap_or(Ev::Err),
        "STRENDS" => pair(&v[0], &v[1]).map(|(a, _, b)| made_bool(a.ends_with(b))).unwrap_or(Ev::Err),
        "STRBEFORE" | "STRAFTER" => match pair(&v[0], &v[1]) {
            Some((a, lang, b)) => match a.find(b) {
                None => made_str(String::new()),
                Some(k) => lang_str(if name == "STRBEFORE" { a[..k].to_string() } else { a[k + b.len()..].to_string() }, lang),
            },
            None => Ev::Err,
        },
        "YEAR" => date_part(&|d| made_int(d.y as i128)),
        "MONTH" => date_part(&|d| made_int(d.mo as i128)),
        "DAY" => date_part(&|d| made_int(d.d as i128)),
        "HOURS" => date_part(&|d| made_int(d.h as i128)),
        "MINUTES" => date_part(&|d| made_int(d.mi as i128)),
        "SECONDS" => date_part(&|d| Ev::Num(Num::Dec(Dec { m: d.s as i128 * 1_000_000 + d.micro as i128, s: 6 }.norm()), Org::Made)),
        "TIMEZONE" => date_part(&|d| match d.tz {
            None => Ev::Err,
            Some(m) => {
                let (h, mi) = (m.abs() / 60, m.abs() % 60);
                let body = format!("{}{}", if h > 0 { format!("{h}H") } else { String::new() }, if mi > 0 { format!("{mi}M") } else { String::new() });
                Ev::Lit(Cow::Owned(format!("{}PT{}", if m < 0 { "-" } else { "" }, if body.is_empty() { "0S".to_string() } else { body })),
                    Cow::Owned(format!("{XSD}dayTimeDuration")))
            }
        }),
        "TZ" => date_part(&|d| made_str(d.zone_text())),
        "MD5" | "SHA1" | "SHA256" | "SHA384" | "SHA512" => match simple(&v[0]) {
            Some(s) => made_str(match name {
                "MD5" => hash::md5(s.as_bytes()),
                "SHA1" => hash::sha1(s.as_bytes()),
                "SHA256" => hash::sha256(s.as_bytes()),
                "SHA384" => hash::sha384(s.as_bytes()),
                _ => hash::sha512(s.as_bytes()),
            }),
            None => Ev::Err,
        },
        "STRLANG" => match (simple(&v[0]), simple(&v[1])) {
            (Some(s), Some(tag)) => {
                let ok = !tag.is_empty() && tag.split('-').enumerate().all(|(k, part)| {
                    !part.is_empty() && part.chars().all(|c| if k == 0 { c.is_ascii_alphabetic() } else { c.is_ascii_alphanumeric() })
                });
                if ok { lang_str(s.to_string(), &tag.to_lowercase()) } else { Ev::Err }
            }
            _ => Ev::Err,
        },
        "STRDT" => match (simple(&v[0]), &v[1]) {
            (Some(s), Ev::Iri(dt)) => made_literal(s.to_string(), dt.to_string()),
            _ => Ev::Err,
        },
        "SAMETERM" => made_bool(same_term(st, &v[0], &v[1])),
        "ISIRI" | "ISURI" => made_bool(matches!(v[0], Ev::Iri(_))),
        "ISBLANK" => made_bool(matches!(v[0], Ev::Blank(_))),
        "ISLITERAL" => made_bool(!matches!(v[0], Ev::Iri(_) | Ev::Blank(_))),
        "ISNUMERIC" => made_bool(matches!(v[0], Ev::Num(..))),
        "REGEX" => {
            let flags = match v.get(2) {
                None => "",
                Some(f) => match simple(f) {
                    Some(f) => f,
                    None => return Ev::Err,
                },
            };
            match (string(&v[0]), simple(&v[1])) {
                (Some((text, _)), Some(pattern)) => match compiled(pattern, flags) {
                    Some(rx) => made_bool(rx.is_match(text)),
                    None => Ev::Err,
                },
                _ => Ev::Err,
            }
        }
        _ => Ev::Err,
    }
}

pub fn eval<'a>(sc: &dyn Scope, e: &'a Expr, row: &[Val]) -> Ev<'a> {
    let st = sc.store();
    match e {
        Expr::Var(v) => match row[*v] {
            Val::X(x) => sc.term(x).map(owned).unwrap_or(Ev::Err),
            other => value(st, other),
        },
        Expr::Term(t) => constant(t),
        Expr::Not(a) => match ebv(&eval(sc, a, row)) {
            Some(b) => made_bool(!b),
            None => Ev::Err,
        },
        Expr::And(a, b) => match (ebv(&eval(sc, a, row)), ebv(&eval(sc, b, row))) {
            (Some(false), _) | (_, Some(false)) => made_bool(false),
            (Some(true), Some(true)) => made_bool(true),
            _ => Ev::Err,
        },
        Expr::Or(a, b) => match (ebv(&eval(sc, a, row)), ebv(&eval(sc, b, row))) {
            (Some(true), _) | (_, Some(true)) => made_bool(true),
            (Some(false), Some(false)) => made_bool(false),
            _ => Ev::Err,
        },
        Expr::Cmp(a, op, b) => {
            // two terms of one role: equal IDs are the same term, and strings of one datatype or language are in
            // rank order (Store::quick_order), so their text need not be built
            if let (Expr::Var(x), Expr::Var(y)) = (a.as_ref(), b.as_ref()) {
                if let (Val::T(r1, i1), Val::T(r2, i2)) = (row[*x], row[*y]) {
                    // "<" and the like are not defined for strings with a language tag
                    let ordered = !matches!(op, Op::Eq | Op::Ne);
                    if r1 == r2 && !(ordered && st.datatypes.names[st.id_dt(i1) as usize].starts_with('@')) {
                        if let Some(o) = st.quick_order(r1 as usize, i1, i2, ordered) {
                            return made_bool(holds(*op, o));
                        }
                    }
                }
            }
            let (x, y) = (eval(sc, a, row), eval(sc, b, row));
            match op {
                Op::Eq => same_value(&x, &y).map(made_bool).unwrap_or(Ev::Err),
                Op::Ne => same_value(&x, &y).map(|b| made_bool(!b)).unwrap_or(Ev::Err),
                _ => compare(&x, &y).map(|o| made_bool(holds(*op, o))).unwrap_or(Ev::Err),
            }
        }
        Expr::Arith(op, a, b) => match (eval(sc, a, row), eval(sc, b, row)) {
            (Ev::Num(x, _), Ev::Num(y, _)) => arithmetic(*op, &x, &y).map(|n| Ev::Num(n, Org::Made)).unwrap_or(Ev::Err),
            _ => Ev::Err,
        },
        Expr::Neg(a) => match eval(sc, a, row) {
            Ev::Num(n, _) => Ev::Num(match n {
                Num::Int(x) => Num::Int(-x),
                Num::Dec(d) => Num::Dec(Dec { m: -d.m, s: d.s }),
                Num::Flt(x) => Num::Flt(-x),
                Num::Dbl(x) => Num::Dbl(-x),
            }, Org::Made),
            _ => Ev::Err,
        },
        Expr::Plus(a) => match eval(sc, a, row) {
            v @ Ev::Num(..) => v,
            _ => Ev::Err,
        },
        Expr::In(x, list, not) => {
            let x = eval(sc, x, row);
            if matches!(x, Ev::Err) {
                return Ev::Err;
            }
            let mut error = false;
            for item in list {
                match same_value(&x, &eval(sc, item, row)) {
                    Some(true) => return made_bool(!*not),
                    Some(false) => {}
                    None => error = true,
                }
            }
            if error { Ev::Err } else { made_bool(*not) }
        }
        Expr::Call(name, args) => call(sc, name, args, row),
        Expr::Func(iri, args) => match args.first() {
            Some(a) => cast(st, iri, eval(sc, a, row)),
            None => Ev::Err,
        },
        Expr::Exists(pattern, not) => match sc.exists(pattern, row) {
            Some(found) => made_bool(found != *not),
            None => Ev::Err,
        },
        // an aggregate is worked out over its group and put in its own variable before the expression is read
        Expr::Agg(a) => match row.get(a.slot) {
            Some(Val::X(x)) => sc.term(*x).map(owned).unwrap_or(Ev::Err),
            Some(other) => value(st, *other),
            None => Ev::Err,
        },
    }
}

/// The sum or the quotient of two numbers, for SUM and AVG; an error when one of them is not a number.
pub fn arith<'a>(op: char, a: &Ev, b: &Ev) -> Ev<'a> {
    match (a, b) {
        (Ev::Num(x, _), Ev::Num(y, _)) => arithmetic(op, x, y).map(|n| Ev::Num(n, Org::Made)).unwrap_or(Ev::Err),
        _ => Ev::Err,
    }
}

pub fn integer<'a>(n: i128) -> Ev<'a> {
    made_int(n)
}

pub fn text<'a>(s: String) -> Ev<'a> {
    made_str(s)
}

fn holds(op: Op, o: Ordering) -> bool {
    match op {
        Op::Eq => o == Ordering::Equal,
        Op::Ne => o != Ordering::Equal,
        Op::Lt => o == Ordering::Less,
        Op::Le => o != Ordering::Greater,
        Op::Gt => o == Ordering::Greater,
        Op::Ge => o != Ordering::Less,
    }
}

/// Does a FILTER keep the row? An error keeps it out.
pub fn truth(sc: &dyn Scope, e: &Expr, row: &[Val]) -> bool {
    ebv(&eval(sc, e, row)) == Some(true)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numbers() {
        let d = |t: &str| Dec::parse(t).unwrap();
        assert_eq!(d("3.50").text(), "3.5");
        assert_eq!(d("-0.050").text(), "-0.05");
        assert_eq!(d("7").text(), "7.0");
        let n = |op, a: Num, b: Num| arithmetic(op, &a, &b).unwrap().text();
        assert_eq!(n('+', Num::Int(1), Num::Int(2)), "3");
        assert_eq!(n('/', Num::Int(7), Num::Int(2)), "3.5");
        assert_eq!(n('/', Num::Int(1), Num::Int(3)), "0.3333333333333333333333333333");
        assert_eq!(n('*', Num::Dec(d("1.5")), Num::Int(2)), "3.0");
        assert_eq!(n('+', Num::Int(1), Num::Dbl(0.5)), "1.5");
        assert_eq!(n('*', Num::Dbl(1e10), Num::Dbl(1e10)), "1e+20");
        assert!(arithmetic('/', &Num::Int(1), &Num::Int(0)).is_none());
        assert_eq!(float_text(1e-5), "1e-05");
        assert_eq!(float_text(100.0), "100.0");
        assert!(parse_float("inf").is_none() && parse_float("1e").is_none() && parse_float(".5").is_some() && parse_float("5.").is_some());
        assert!(parse_int("+12").is_some() && parse_int("1.0").is_none() && parse_int("").is_none());
    }

    #[test]
    fn dates() {
        let a = Date::parse("2020-02-29T12:30:05.25+09:00", false).unwrap();
        assert_eq!((a.y, a.mo, a.d, a.h, a.mi, a.s, a.micro, a.tz), (2020, 2, 29, 12, 30, 5, 250000, Some(540)));
        assert_eq!(a.text(), "2020-02-29T12:30:05.25+09:00");
        assert!(Date::parse("2021-02-29", true).is_none() && Date::parse("2021-13-01", true).is_none());
        let b = Date::parse("2020-02-29T03:30:05.25Z", false).unwrap();
        assert_eq!(a.instant(), b.instant());
        assert_eq!(civil_from_days(days_from_civil(1999, 12, 31)), (1999, 12, 31));
        assert_eq!(days_from_civil(1970, 1, 1), 0);
    }
}
