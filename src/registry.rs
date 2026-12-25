// Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later
//! Datatype registry, prefix registry and the four role registries (design note sections 2, 3 and 3b).
//!
//! An ID is datatype.number.prefix, packed into one u64: datatype in the top 8 bits, the number in the next 40, the
//! prefix in the low 16. Each (role, datatype) sub-registry numbers its terms from 1 in the order they are read.

use std::collections::HashMap;

use crate::term::{Term, XSD};

pub const ROLES: [&str; 4] = ["graph", "subject", "predicate", "object"];
pub const GRAPH: usize = 0;
pub const SUBJECT: usize = 1;
pub const PREDICATE: usize = 2;
pub const OBJECT: usize = 3;
pub const ROLE_LETTER: [char; 4] = ['g', 's', 'p', 'o'];

pub const DT_IRI: u8 = 1;
pub const DT_BLANK: u8 = 6;
const NUMBER_BITS: u32 = 40;

pub fn pack(dt: u8, number: u64, prefix: u16) -> u64 {
    debug_assert!(number < (1u64 << NUMBER_BITS));
    ((dt as u64) << 56) | (number << 16) | prefix as u64
}

pub fn unpack(id: u64) -> (u8, u64, u16) {
    ((id >> 56) as u8, (id >> 16) & ((1u64 << NUMBER_BITS) - 1), (id & 0xffff) as u16)
}

/// How a datatype's values are ordered in the sorted sub-registry.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum SortKind {
    Text,
    Int,
    Float,
}

/// Datatype registry: 1 IRI, 2 xsd:integer, 3 xsd:float, 4 xsd:string, 5 xsd:date, 6 blank node, then every other
/// datatype and language tag ("@en") in the order first seen. A literal whose text does not fit its datatype is put
/// under "invalid:" + the datatype, sorted as text.
pub struct Datatypes {
    pub names: Vec<String>, // index = id; 0 unused
    map: HashMap<String, u8>,
}

impl Datatypes {
    pub fn new() -> Self {
        let mut d = Datatypes { names: vec![String::new()], map: HashMap::new() };
        for name in ["IRI".to_string(), format!("{XSD}integer"), format!("{XSD}float"), format!("{XSD}string"),
                     format!("{XSD}date"), "blank node".to_string()] {
            d.add(&name).unwrap();
        }
        d
    }

    fn add(&mut self, name: &str) -> Result<u8, String> {
        if let Some(id) = self.map.get(name) {
            return Ok(*id);
        }
        if self.names.len() > 255 {
            return Err("more than 255 datatypes and language tags".into());
        }
        let id = self.names.len() as u8;
        self.names.push(name.to_string());
        self.map.insert(name.to_string(), id);
        Ok(id)
    }

    /// The datatype ID of a literal, after checking that its text fits the datatype.
    pub fn of_literal(&mut self, value: &str, datatype: &str) -> Result<u8, String> {
        if datatype.starts_with('@') || valid(value, datatype) {
            self.add(datatype)
        } else {
            self.add(&format!("invalid:{datatype}"))
        }
    }

    /// A datatype registry read back from a database (names in ID order, without the unused 0).
    pub fn from_names(names: &[String]) -> Self {
        let mut d = Datatypes { names: vec![String::new()], map: HashMap::new() };
        for n in names {
            d.names.push(n.clone());
            d.map.insert(n.clone(), (d.names.len() - 1) as u8);
        }
        d
    }

    /// The datatype ID of a literal, without adding anything; None when the database has no such datatype.
    pub fn literal_id(&self, value: &str, datatype: &str) -> Option<u8> {
        if datatype.starts_with('@') || valid(value, datatype) {
            self.map.get(datatype).copied()
        } else {
            self.map.get(&format!("invalid:{datatype}")).copied()
        }
    }

    pub fn kind(&self, id: u8) -> SortKind {
        let name = match self.names.get(id as usize) {
            Some(n) => n,
            None => return SortKind::Text,
        };
        let local = match name.strip_prefix(XSD) {
            Some(l) => l,
            None => return SortKind::Text,
        };
        match local {
            "integer" | "int" | "long" | "short" | "byte" | "nonNegativeInteger" | "positiveInteger"
            | "nonPositiveInteger" | "negativeInteger" | "unsignedLong" | "unsignedInt" | "unsignedShort"
            | "unsignedByte" => SortKind::Int,
            "decimal" | "float" | "double" => SortKind::Float,
            _ => SortKind::Text,
        }
    }
}

/// A small check of a literal's text against its datatype (the state machine of solution 11, as code).
pub fn valid(value: &str, datatype: &str) -> bool {
    let local = match datatype.strip_prefix(XSD) {
        Some(l) => l,
        None => return true, // unknown datatypes are kept as written
    };
    let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    let signed = |s: &str| digits(s.strip_prefix(['+', '-']).unwrap_or(s));
    match local {
        "integer" | "int" | "long" | "short" | "byte" | "nonNegativeInteger" | "positiveInteger"
        | "nonPositiveInteger" | "negativeInteger" | "unsignedLong" | "unsignedInt" | "unsignedShort"
        | "unsignedByte" => signed(value),
        "decimal" => {
            let v = value.strip_prefix(['+', '-']).unwrap_or(value);
            let (a, b) = v.split_once('.').unwrap_or((v, ""));
            (digits(a) || a.is_empty()) && (b.is_empty() || digits(b)) && !(a.is_empty() && b.is_empty())
        }
        "float" | "double" => matches!(value, "INF" | "-INF" | "+INF" | "NaN") || value.parse::<f64>().is_ok(),
        "boolean" => matches!(value, "true" | "false" | "1" | "0"),
        "date" => {
            let b = value.as_bytes();
            b.len() >= 10 && digits(&value[0..4]) && b[4] == b'-' && digits(&value[5..7]) && b[7] == b'-'
                && digits(&value[8..10])
        }
        _ => true,
    }
}

/// Prefix registry: prefixes numbered from 1 (0 means none), found by a byte trie for the longest match.
pub struct Prefixes {
    pub list: Vec<String>, // index + 1 = id
    nodes: Vec<(Vec<(u8, u32)>, u16)>,
}

impl Prefixes {
    pub fn new(list: Vec<String>) -> Result<Self, String> {
        if list.len() > 65535 {
            return Err(format!("{} prefixes; at most 65,535 fit in 16 bits", list.len()));
        }
        let mut p = Prefixes { list, nodes: vec![(Vec::new(), 0)] };
        for (k, prefix) in p.list.clone().iter().enumerate() {
            let mut at = 0usize;
            for b in prefix.bytes() {
                at = match p.nodes[at].0.iter().find(|(c, _)| *c == b) {
                    Some((_, next)) => *next as usize,
                    None => {
                        p.nodes.push((Vec::new(), 0));
                        let next = p.nodes.len() - 1;
                        p.nodes[at].0.push((b, next as u32));
                        next
                    }
                };
            }
            if p.nodes[at].1 == 0 {
                p.nodes[at].1 = (k + 1) as u16;
            }
        }
        Ok(p)
    }

    /// (prefix ID, length of the prefix) of the longest known prefix of an IRI; (0, 0) when none.
    pub fn find(&self, iri: &str) -> (u16, usize) {
        let mut at = 0usize;
        let mut best = (0u16, 0usize);
        for (i, b) in iri.bytes().enumerate() {
            match self.nodes[at].0.iter().find(|(c, _)| *c == b) {
                Some((_, next)) => {
                    at = *next as usize;
                    if self.nodes[at].1 != 0 {
                        best = (self.nodes[at].1, i + 1);
                    }
                }
                None => break,
            }
        }
        best
    }
}

/// One registry entry: ID parts, Data (the text the ID does not already say) and the List [(graph, count)].

/// The order of a sorted sub-registry: text by Data then prefix, numbers by value then text.
pub fn compare_data(kind: SortKind, a: (&str, u16), b: (&str, u16)) -> std::cmp::Ordering {
    let by_text = || a.0.cmp(b.0).then(a.1.cmp(&b.1));
    match kind {
        SortKind::Text => by_text(),
        SortKind::Int => match (a.0.parse::<i128>(), b.0.parse::<i128>()) {
            (Ok(x), Ok(y)) => x.cmp(&y).then_with(by_text),
            _ => by_text(),
        },
        SortKind::Float => float_of(a.0).total_cmp(&float_of(b.0)).then_with(by_text),
    }
}

/// The most entries one block of a registry's front-coded Data can have.
pub const FRONT: usize = 16;

/// Entries in one block of a role's front-coded Data. Subjects, predicates and graphs are IRIs and blank nodes, which
/// begin alike: blocks of 4. Objects are mostly literals (names, titles, numbers), which share little and are what
/// queries write and compare most: blocks of 1, which is each Data whole and read in one step. Measured on SP2Bench
/// 10M: subjects in blocks of 16 take 15 MB, of 4 take 29 MB, whole 83 MB; reading a
/// subject is then 23, 8 and 0 percent slower. The sizes are written into meta.json, so a database says how it was
/// built.
pub fn front_block(role: usize) -> usize {
    if role == OBJECT { 1 } else { 4 }
}

/// Compares two texts that are each given in two pieces (an IRI as its prefix and its Data), as the whole texts
/// compare, without putting the pieces together.
pub fn compare_split(a: (&str, &str), b: (&str, &str)) -> std::cmp::Ordering {
    a.0.bytes().chain(a.1.bytes()).cmp(b.0.bytes().chain(b.1.bytes()))
}

pub fn float_of(s: &str) -> f64 {
    match s {
        "INF" | "+INF" => f64::INFINITY,
        "-INF" => f64::NEG_INFINITY,
        _ => s.parse::<f64>().unwrap_or(f64::NAN),
    }
}

/// Text folded for the text index: each character lower-cased on its own, so a piece of a text folds to a piece of
/// the folded text (lower-casing a whole string can depend on context, as for a final sigma).
pub fn fold(s: &str) -> Vec<char> {
    s.chars().flat_map(|c| c.to_lowercase()).collect()
}

/// A trigram as one number: three characters of 21 bits each.
pub fn gram(w: &[char]) -> u64 {
    ((w[0] as u64) << 42) | ((w[1] as u64) << 21) | w[2] as u64
}

/// The distinct trigrams of a folded text, sorted.
pub fn grams(chars: &[char]) -> Vec<u64> {
    let mut g: Vec<u64> = chars.windows(3).map(gram).collect();
    g.sort_unstable();
    g.dedup();
    g
}

/// Datatypes whose literals are strings for CONTAINS and REGEX: plain, xsd:string and language-tagged.
pub fn is_text_datatype(name: &str) -> bool {
    name.starts_with('@') || name == format!("{XSD}string")
}

/// FNV-1a over the datatype and the full text of a term, given as the prefix text and the Data, so the full text is
/// never put together just to look a term up.
pub fn term_hash(dt: u8, prefix: &str, data: &str) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for b in std::iter::once(dt).chain(prefix.bytes()).chain(data.bytes()) {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

/// A role registry. Each term's text is stored once, in its entry (prefix number and Data). The lookup goes through a
/// 64-bit hash of the full term; the entry it points to is checked, and the rare different term with the same hash is
/// kept in `overflow`.
/// A second, independent hash of a term (64 bits). A term is told apart from every other by its two hashes together,
/// 128 bits: the registry keeps no term text in memory to compare with.
pub fn term_check(dt: u8, prefix: &str, data: &str) -> u64 {
    let mut h: u64 = 0x9e3779b97f4a7c15 ^ dt as u64;
    for b in prefix.bytes().chain(data.bytes()) {
        h = (h ^ b as u64).wrapping_mul(0xff51afd7ed558ccd);
        h ^= h >> 29;
    }
    h ^= (prefix.len() + data.len()) as u64;
    h = (h ^ (h >> 33)).wrapping_mul(0xc4ceb9fe1a85ec53);
    h ^ (h >> 31)
}

/// How many entries a role keeps the text of in memory when the text also goes to a file: enough for the summary
/// that is written for tiny data.
const KEEP_TEXT: usize = 4096;

/// One role's registry while a database is built. For each entry (in the order the terms were first seen): its
/// datatype, number, prefix and role mask. The text of the terms is not kept here: it is written to a file as each
/// term is registered (`spill`), and a term is recognised by its two hashes. Without a file (tests), and for the
/// first entries, the text is in `texts`.
pub struct Role {
    map: HashMap<u64, (u32, u64)>, // first hash -> (entry, second hash)
    overflow: HashMap<(u8, String), u32>, // terms whose first hash another term has: by full text
    pub dt: Vec<u8>,
    pub number: Vec<u32>,
    pub prefix: Vec<u16>,
    pub roles: Vec<u8>, // 4-bit role mask (solution 9), bit r for role r
    pub texts: Vec<String>,
    /// bytes of Data registered so far
    pub text_bytes: u64,
    spill: Option<std::io::BufWriter<std::fs::File>>,
    counters: Vec<u64>,           // next number for each datatype
    pub by_number: Vec<Vec<u32>>, // [datatype][number - 1] -> entry index
}

impl Role {
    pub fn new() -> Self {
        Role {
            map: HashMap::new(), overflow: HashMap::new(), dt: Vec::new(), number: Vec::new(), prefix: Vec::new(),
            roles: Vec::new(), texts: Vec::new(), text_bytes: 0, spill: None, counters: vec![0; 256],
            by_number: vec![Vec::new(); 256],
        }
    }

    /// The entry index of a term given as (datatype, prefix text, Data), if it is registered.
    pub fn find(&self, dt: u8, prefix: &str, data: &str) -> Option<u32> {
        let (k, check) = *self.map.get(&term_hash(dt, prefix, data))?;
        if check == term_check(dt, prefix, data) {
            return Some(k);
        }
        let mut full = String::with_capacity(prefix.len() + data.len());
        full.push_str(prefix);
        full.push_str(data);
        self.overflow.get(&(dt, full)).copied()
    }

    /// The entry with these two hashes, if any (the same term in another role has the same hashes).
    pub fn find_hashes(&self, hash: u64, check: u64) -> Option<u32> {
        self.map.get(&hash).filter(|(_, c)| *c == check).map(|(k, _)| *k)
    }

    /// Every entry reached through the hash map, as (first hash, second hash, entry).
    pub fn hashes(&self) -> impl Iterator<Item = (u64, u64, u32)> + '_ {
        self.map.iter().map(|(h, (k, c))| (*h, *c, *k))
    }

    /// The entries registered by their full text because another term has their first hash: (datatype, text, entry).
    pub fn by_text(&self) -> impl Iterator<Item = (u8, &str, u32)> + '_ {
        self.overflow.iter().map(|((dt, text), k)| (*dt, text.as_str(), *k))
    }

    pub fn find_text(&self, dt: u8, full: &str) -> Option<u32> {
        self.overflow.get(&(dt, full.to_string())).copied()
    }

    pub fn len(&self) -> usize {
        self.dt.len()
    }

    pub fn is_empty(&self) -> bool {
        self.dt.is_empty()
    }

    /// The ID of the entry at index k.
    pub fn id_at(&self, k: usize) -> u64 {
        pack(self.dt[k], self.number[k] as u64, self.prefix[k])
    }

    /// The entry index of an ID.
    pub fn entry_of(&self, id: u64) -> usize {
        let (dt, number, _) = unpack(id);
        self.by_number[dt as usize][number as usize - 1] as usize
    }

    /// Closes the file of term text and gives its writer back, so the file can be read.
    pub fn finish_spill(&mut self) -> std::io::Result<()> {
        use std::io::Write;
        match self.spill.take() {
            Some(mut w) => w.flush(),
            None => Ok(()),
        }
    }
}

/// The datatype and prefix registries and the four role registries, filled as statements are read.
pub struct Registries {
    pub datatypes: Datatypes,
    pub prefixes: Prefixes,
    pub roles: [Role; 4],
    pub load: u32, // load number, kept in the Data of blank nodes (solution 7)
}

impl Registries {
    pub fn new(prefixes: Vec<String>, load: u32) -> Result<Self, String> {
        Ok(Registries {
            datatypes: Datatypes::new(),
            prefixes: Prefixes::new(prefixes)?,
            roles: [Role::new(), Role::new(), Role::new(), Role::new()],
            load,
        })
    }

    /// From now on the Data of every new term is written to a file in `dir` (one for each role: for each entry, the
    /// length as 4 bytes, then the bytes), and only the first entries stay in memory.
    pub fn spill_to(&mut self, dir: &std::path::Path) -> std::io::Result<()> {
        for (role, r) in self.roles.iter_mut().enumerate() {
            let f = std::fs::File::create(Self::spill_path(dir, role))?;
            r.spill = Some(std::io::BufWriter::with_capacity(1 << 20, f));
        }
        Ok(())
    }

    pub fn spill_path(dir: &std::path::Path, role: usize) -> std::path::PathBuf {
        dir.join(format!("{}.terms", ROLES[role]))
    }

    /// The ID of a term in a role, registering it when it is new.
    pub fn id(&mut self, role: usize, term: &Term) -> Result<u64, String> {
        let (dt, key) = match term {
            Term::Iri(i) => (DT_IRI, i.clone()),
            Term::Blank(b) => (DT_BLANK, format!("{}:{}", self.load, b)),
            Term::Literal { value, datatype } => (self.datatypes.of_literal(value, datatype)?, value.clone()),
        };
        let (prefix, cut) = if dt == DT_IRI { self.prefixes.find(&key) } else { (0, 0) };
        let (ptext, data) = key.split_at(cut);
        let r = &mut self.roles[role];
        if let Some(k) = r.find(dt, ptext, data) {
            return Ok(r.id_at(k as usize));
        }
        r.counters[dt as usize] += 1;
        let number = r.counters[dt as usize];
        if number >= (1u64 << NUMBER_BITS) || r.dt.len() >= u32::MAX as usize {
            return Err("more terms in one registry than its numbers hold".into());
        }
        let k = r.dt.len() as u32;
        let h = term_hash(dt, ptext, data);
        if r.map.contains_key(&h) {
            r.overflow.insert((dt, key.clone()), k); // another term already has this hash
        } else {
            r.map.insert(h, (k, term_check(dt, ptext, data)));
        }
        r.dt.push(dt);
        r.number.push(number as u32);
        r.prefix.push(prefix);
        r.roles.push(0);
        r.text_bytes += data.len() as u64;
        match &mut r.spill {
            Some(w) => {
                use std::io::Write;
                w.write_all(&(data.len() as u32).to_le_bytes()).and_then(|_| w.write_all(data.as_bytes()))
                    .map_err(|e| format!("writing the term file: {e}"))?;
                if r.texts.len() < KEEP_TEXT {
                    r.texts.push(data.to_string());
                }
            }
            None => r.texts.push(data.to_string()),
        }
        r.by_number[dt as usize].push(k);
        Ok(pack(dt, number, prefix))
    }

    /// The prefix text of a prefix ID ("" for 0).
    pub fn prefix_text(&self, id: u16) -> &str {
        if id == 0 { "" } else { &self.prefixes.list[id as usize - 1] }
    }

    /// The ID written for people: datatype.letter+number.prefix (1.s1.1), graphs as datatype.number.prefix.
    pub fn show(&self, role: usize, id: u64) -> String {
        if id == 0 {
            return "default".into();
        }
        let (dt, number, prefix) = unpack(id);
        if role == GRAPH {
            format!("{dt}.{number}.{prefix}")
        } else {
            format!("{dt}.{}{number}.{prefix}", ROLE_LETTER[role])
        }
    }


    /// Full text of a term from its entry (only while the text of that entry is in memory): the prefix and the Data,
    /// or the literal with its datatype.
    pub fn full(&self, role: usize, k: usize) -> String {
        let r = &self.roles[role];
        let data = &r.texts[k];
        match r.dt[k] {
            DT_IRI => format!("<{}{}>", self.prefix_text(r.prefix[k]), data),
            DT_BLANK => format!("_:{data}"),
            dt => {
                let name = &self.datatypes.names[dt as usize];
                if let Some(tag) = name.strip_prefix('@') {
                    format!("\"{data}\"@{tag}")
                } else {
                    format!("\"{data}\"^^<{}>", name.strip_prefix("invalid:").unwrap_or(name))
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ids_and_prefixes() {
        let mut r = Registries::new(vec!["http://example.org/city/".into(), "http://example.org/country/".into()], 1).unwrap();
        let tokyo = r.id(SUBJECT, &Term::Iri("http://example.org/city/Tokyo".into())).unwrap();
        assert_eq!(r.show(SUBJECT, tokyo), "1.s1.1");
        let japan = r.id(SUBJECT, &Term::Iri("http://example.org/country/Japan".into())).unwrap();
        assert_eq!(r.show(SUBJECT, japan), "1.s2.2");
        assert_eq!(r.id(SUBJECT, &Term::Iri("http://example.org/city/Tokyo".into())).unwrap(), tokyo);
        let n = r.id(OBJECT, &Term::Literal { value: "13960000".into(), datatype: format!("{XSD}integer") }).unwrap();
        assert_eq!(r.show(OBJECT, n), "2.o1.0");
        let bad = r.id(OBJECT, &Term::Literal { value: "abc".into(), datatype: format!("{XSD}integer") }).unwrap();
        assert_eq!(r.datatypes.names[unpack(bad).0 as usize], format!("invalid:{XSD}integer"));
        let k = r.roles[SUBJECT].entry_of(tokyo);
        assert_eq!(r.roles[SUBJECT].texts[k], "Tokyo");
    }
}
