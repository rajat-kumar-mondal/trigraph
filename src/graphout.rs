// Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later
//! A graph written as text: Turtle, RDF/XML and JSON-LD beside N-Triples, and TriG and N-Quads for statements with
//! their graphs. For the triples of CONSTRUCT and DESCRIBE, for a graph fetched over HTTP, and for a dump.
//!
//! The writer is given statements one after the other and writes as it goes, so a graph of any size passes through
//! it without being held. Statements that follow each other with the same subject (and predicate) are written
//! together; a caller that holds its triples in memory puts them in that order first (`grouped`).
//!
//! Nothing is changed on the way: a literal keeps its text as it is stored (a number is written in its short
//! Turtle form only when the text is that form already), and a blank node keeps its label. What a format cannot
//! say is an error, never a silent change: RDF/XML cannot name a predicate whose IRI does not end in a name, and
//! XML cannot hold most control characters.

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};

use crate::registry::{GRAPH, OBJECT, PREDICATE, SUBJECT};
use crate::store::Store;
use crate::term::{Term, XSD};
use crate::turtle::{pn_chars, pn_u};

pub const RDF: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#";

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum GraphFormat {
    #[default]
    NTriples,
    Turtle,
    RdfXml,
    JsonLd,
    /// statements with their graphs
    NQuads,
    Trig,
}

impl GraphFormat {
    pub fn named(name: &str) -> Option<GraphFormat> {
        Some(match name.trim().to_ascii_lowercase().as_str() {
            "nt" | "ntriples" | "n-triples" | "application/n-triples" => GraphFormat::NTriples,
            "ttl" | "turtle" | "text/turtle" | "application/x-turtle" => GraphFormat::Turtle,
            "rdfxml" | "rdf/xml" | "rdf+xml" | "rdf" | "application/rdf+xml" => GraphFormat::RdfXml,
            "jsonld" | "json-ld" | "application/ld+json" => GraphFormat::JsonLd,
            "nq" | "nquads" | "n-quads" | "application/n-quads" => GraphFormat::NQuads,
            "trig" | "application/trig" => GraphFormat::Trig,
            _ => return None,
        })
    }

    /// The format for one graph that an Accept header asks for first; None when it names none of them.
    pub fn accepted(header: &str) -> Option<GraphFormat> {
        header.split(',').filter_map(|part| GraphFormat::named(part.split(';').next().unwrap_or("")))
            .find(|f| !f.with_graphs())
    }

    pub fn media_type(self) -> &'static str {
        match self {
            GraphFormat::NTriples => "application/n-triples",
            GraphFormat::Turtle => "text/turtle; charset=utf-8",
            GraphFormat::RdfXml => "application/rdf+xml",
            GraphFormat::JsonLd => "application/ld+json",
            GraphFormat::NQuads => "application/n-quads",
            GraphFormat::Trig => "application/trig",
        }
    }

    /// Does the format say which graph a statement is in?
    pub fn with_graphs(self) -> bool {
        matches!(self, GraphFormat::NQuads | GraphFormat::Trig)
    }
}

/// Prefixes most data uses, offered to every writer after the ones its caller gives.
const KNOWN: [(&str, &str); 14] = [
    ("rdf", RDF),
    ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
    ("xsd", XSD),
    ("owl", "http://www.w3.org/2002/07/owl#"),
    ("skos", "http://www.w3.org/2004/02/skos/core#"),
    ("dc", "http://purl.org/dc/elements/1.1/"),
    ("dcterms", "http://purl.org/dc/terms/"),
    ("foaf", "http://xmlns.com/foaf/0.1/"),
    ("schema", "http://schema.org/"),
    ("prov", "http://www.w3.org/ns/prov#"),
    ("dcat", "http://www.w3.org/ns/dcat#"),
    ("void", "http://rdfs.org/ns/void#"),
    ("sh", "http://www.w3.org/ns/shacl#"),
    ("obo", "http://purl.obolibrary.org/obo/"),
];
/// No more prefixes than this are made up for one text; IRIs of further namespaces are written whole.
const MOST_PREFIXES: usize = 2000;
/// A subject's statements are written out when they have grown to this, and begun again.
const BLOCK: usize = 1 << 20;

/// An IRI as namespace and local name, when the local name can stand after a prefix in Turtle as it is: the part
/// after the last '#' or '/'.
fn split_turtle(iri: &str) -> Option<(&str, &str)> {
    let at = iri.rfind(['#', '/'])? + 1;
    let (ns, local) = iri.split_at(at);
    let mut chars = local.chars();
    let first = chars.next()?;
    if !(pn_u(first) || first.is_ascii_digit()) || !local.chars().all(|c| pn_chars(c) || c == '.') || local.ends_with('.') {
        return None;
    }
    Some((ns, local))
}

/// An IRI as namespace and local name for an XML element: the longest end of it that is an XML name.
fn split_xml(iri: &str) -> Option<(&str, &str)> {
    let mut at = iri.len();
    for (i, c) in iri.char_indices().rev() {
        if pn_chars(c) || c == '.' {
            at = i;
        } else {
            break;
        }
    }
    // a name begins with a letter or '_'
    while let Some(c) = iri[at..].chars().next() {
        if pn_u(c) {
            break;
        }
        at += c.len_utf8();
    }
    if at == 0 || at >= iri.len() {
        return None;
    }
    Some(iri.split_at(at))
}

/// A blank node label that can stand where the format wants one. A label that fits is written as it is; any other
/// is written as its bytes in hexadecimal after "tg_enc_" (and so is a fitting label that begins with that, so
/// two labels never become one). `digit_first`: may the label begin with a digit (Turtle, JSON-LD), or not (XML)?
fn label(l: &str, digit_first: bool) -> Cow<'_, str> {
    let mut chars = l.chars();
    let fits = match chars.next() {
        Some(c) => (pn_u(c) || (digit_first && c.is_ascii_digit())) && chars.all(|c| pn_chars(c) || c == '.') && !l.ends_with('.')
            && !l.starts_with("tg_enc_"),
        None => false,
    };
    if fits {
        Cow::Borrowed(l)
    } else {
        Cow::Owned(format!("tg_enc_{}", l.bytes().map(|b| format!("{b:02x}")).collect::<String>()))
    }
}

fn iri_ref(iri: &str, out: &mut String) {
    out.push('<');
    for c in iri.chars() {
        if c <= ' ' || matches!(c, '<' | '>' | '"' | '{' | '}' | '|' | '^' | '`' | '\\') {
            out.push_str(&format!("\\u{:04X}", c as u32));
        } else {
            out.push(c);
        }
    }
    out.push('>');
}

fn quoted(text: &str, out: &mut String) {
    out.push('"');
    for c in text.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 || c as u32 == 0x7f => out.push_str(&format!("\\u{:04X}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

fn json_text(text: &str, out: &mut String) {
    out.push('"');
    for c in text.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

/// XML cannot hold these characters at all, not even as a reference (XML 1.0, production 2).
fn not_in_xml(c: char) -> bool {
    ((c as u32) < 0x20 && !matches!(c, '\t' | '\n' | '\r')) || matches!(c, '\u{FFFE}' | '\u{FFFF}')
}

fn xml_text(text: &str, attribute: bool, out: &mut String) -> Result<(), String> {
    for c in text.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' if attribute => out.push_str("&quot;"),
            // a reader makes one line end of these, and a blank of them in an attribute: written as references
            '\r' => out.push_str("&#13;"),
            '\n' | '\t' if attribute => out.push_str(&format!("&#{};", c as u32)),
            c if not_in_xml(c) => {
                return Err(format!("RDF/XML cannot hold the character U+{:04X} that a term has. Ask for Turtle, N-Triples or JSON-LD", c as u32));
            }
            c => out.push(c),
        }
    }
    Ok(())
}

/// The numbers and booleans Turtle writes without quotes. Only a text that is the plainest form of its number:
/// some readers work out the number and write it anew ("01" comes back as "1", "1.0E3" as "1000.0"), and the
/// text of a literal must come back as it went. So an integer with a plus sign or zeros in front, a decimal
/// without digits on both sides, and every double are written in quotes with their datatype.
fn bare(value: &str, datatype: &str) -> bool {
    let Some(kind) = datatype.strip_prefix(XSD) else { return false };
    let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    let whole = |s: &str| digits(s) && (s == "0" || !s.starts_with('0'));
    let unsigned = value.strip_prefix('-').unwrap_or(value);
    match kind {
        "boolean" => value == "true" || value == "false",
        "integer" => whole(unsigned) && value != "-0",
        "decimal" => unsigned.split_once('.').is_some_and(|(a, b)| whole(a) && digits(b)),
        _ => false,
    }
}

/// The order to write triples in so that those of one subject, and in it those of one predicate, stand together;
/// subjects and predicates in the order they first come.
pub fn grouped(triples: &[[Term; 3]]) -> Vec<usize> {
    let mut subjects: HashMap<&Term, usize> = HashMap::new();
    let mut pairs: HashMap<(&Term, &Term), usize> = HashMap::new();
    let mut keys = Vec::with_capacity(triples.len());
    for (i, t) in triples.iter().enumerate() {
        let n = subjects.len();
        let s = *subjects.entry(&t[0]).or_insert(n);
        let n = pairs.len();
        let p = *pairs.entry((&t[0], &t[1])).or_insert(n);
        keys.push((s, p, i));
    }
    keys.sort_unstable();
    keys.into_iter().map(|k| k.2).collect()
}

pub struct Writer {
    format: GraphFormat,
    /// namespace -> the prefix it has in this text
    names: HashMap<String, String>,
    used: HashSet<String>,
    /// namespaces with a name that may be used (the caller's, then the well-known ones)
    offered: HashMap<String, String>,
    /// namespaces that may get a made-up name wherever they are met (the frequent ones of the data)
    frequent: HashSet<String>,
    made: usize,
    /// Turtle: prefix lines that the text written so far does not have yet
    pending: String,
    /// Turtle: the statements of the subject being written
    block: String,
    /// TriG: the graph being written, its name as text, and whether its '{' is open
    graph: Option<Term>,
    graph_text: String,
    open: bool,
    subject: Option<Term>,
    predicate: Option<Term>,
    /// JSON-LD: the objects of the subject and predicate being written, and the keys the node has
    objects: Vec<Term>,
    keys: HashSet<String>,
    nodes: usize,
    /// RDF/XML: predicate IRI -> element name
    elements: HashMap<String, String>,
    began: bool,
}

impl Writer {
    /// `prefixes`: (name, namespace) to use where they fit, such as those of the query. `frequent`: namespaces
    /// much of the data has, which get a name of their own (ns1, ns2, ...) when they are met.
    pub fn new(format: GraphFormat, prefixes: &[(String, String)], frequent: &[String]) -> Writer {
        let mut offered = HashMap::new();
        for (name, ns) in prefixes.iter().map(|(a, b)| (a.as_str(), b.as_str())).chain(KNOWN) {
            let good = name.chars().next().is_none_or(|c| pn_u(c) && c != '_') && name.chars().all(|c| pn_chars(c) || c == '.') && !name.ends_with('.');
            if good && !ns.is_empty() {
                offered.entry(ns.to_string()).or_insert_with(|| name.to_string());
            }
        }
        Writer {
            format, names: HashMap::new(), used: HashSet::new(), offered, frequent: frequent.iter().cloned().collect(), made: 0,
            pending: String::new(), block: String::new(), graph: None, graph_text: String::new(), open: false, subject: None,
            predicate: None, objects: Vec::new(), keys: HashSet::new(), nodes: 0, elements: HashMap::new(), began: false,
        }
    }

    /// The name of a namespace in this text; None when it gets none. `always`: make one up if none is offered.
    fn prefix(&mut self, ns: &str, always: bool) -> Option<String> {
        if let Some(name) = self.names.get(ns) {
            return Some(name.clone());
        }
        let name = match self.offered.get(ns) {
            Some(name) if !self.used.contains(name) && !(self.format == GraphFormat::RdfXml && (name.is_empty() || name.starts_with("xml"))) => name.clone(),
            _ if (always || self.frequent.contains(ns)) && self.made < MOST_PREFIXES => loop {
                self.made += 1;
                let name = format!("ns{}", self.made);
                if !self.used.contains(&name) && !self.offered.values().any(|n| *n == name) {
                    break name;
                }
            },
            _ => return None,
        };
        self.used.insert(name.clone());
        self.names.insert(ns.to_string(), name.clone());
        if matches!(self.format, GraphFormat::Turtle | GraphFormat::Trig) {
            self.pending.push_str(&format!("@prefix {name}: "));
            iri_ref(ns, &mut self.pending);
            self.pending.push_str(" .\n");
        }
        Some(name)
    }

    // ---------------------------------------------------------------- Turtle and TriG

    fn turtle_iri(&mut self, iri: &str, always: bool, out: &mut String) {
        if let Some((ns, local)) = split_turtle(iri) {
            if let Some(name) = self.prefix(ns, always) {
                out.push_str(&name);
                out.push(':');
                out.push_str(local);
                return;
            }
        }
        iri_ref(iri, out);
    }

    fn turtle_term(&mut self, t: &Term, predicate: bool, out: &mut String) {
        match t {
            Term::Iri(i) if predicate && i.strip_prefix(RDF) == Some("type") => out.push('a'),
            Term::Iri(i) => self.turtle_iri(i, predicate, out),
            Term::Blank(b) => {
                out.push_str("_:");
                out.push_str(&label(b, true));
            }
            Term::Literal { value, datatype } => {
                if bare(value, datatype) {
                    out.push_str(value);
                    return;
                }
                quoted(value, out);
                if let Some(tag) = datatype.strip_prefix('@') {
                    out.push('@');
                    out.push_str(tag);
                } else if datatype.strip_prefix(XSD) != Some("string") {
                    out.push_str("^^");
                    self.turtle_iri(datatype, true, out);
                }
            }
        }
    }

    /// Writes out the prefix lines that are new and the statements gathered so far.
    fn turtle_flush(&mut self, out: &mut String) {
        if self.block.is_empty() {
            return;
        }
        if self.graph.is_some() {
            if !self.pending.is_empty() && self.open {
                out.push_str("}\n"); // a prefix line cannot stand inside a graph: it is closed and opened again
                self.open = false;
            }
            out.push_str(&self.pending);
            if !self.open {
                out.push_str(&self.graph_text);
                out.push_str(" {\n");
                self.open = true;
            }
        } else {
            out.push_str(&self.pending);
        }
        self.pending.clear();
        out.push_str(&self.block);
        self.block.clear();
    }

    fn turtle(&mut self, out: &mut String, g: Option<&Term>, s: &Term, p: &Term, o: &Term) {
        let same_graph = self.graph.as_ref() == g;
        if self.subject.is_some() && (!same_graph || self.subject.as_ref() != Some(s) || self.block.len() > BLOCK) {
            self.block.push_str(" .\n");
            self.turtle_flush(out);
            self.subject = None;
        }
        if !same_graph {
            if self.open {
                out.push_str("}\n");
                self.open = false;
            }
            self.graph = g.cloned();
            let mut text = String::new();
            if let Some(g) = g {
                self.turtle_term(g, false, &mut text);
            }
            self.graph_text = text;
        }
        let mut block = std::mem::take(&mut self.block);
        let indent = if self.graph.is_some() { "    " } else { "" };
        if self.subject.is_none() {
            block.push_str(indent);
            self.turtle_term(s, false, &mut block);
            block.push(' ');
            self.turtle_term(p, true, &mut block);
            block.push(' ');
            self.subject = Some(s.clone());
            self.predicate = Some(p.clone());
        } else if self.predicate.as_ref() == Some(p) {
            block.push_str(" ,\n");
            block.push_str(indent);
            block.push_str("        ");
        } else {
            block.push_str(" ;\n");
            block.push_str(indent);
            block.push_str("    ");
            self.turtle_term(p, true, &mut block);
            block.push(' ');
            self.predicate = Some(p.clone());
        }
        self.turtle_term(o, false, &mut block);
        self.block = block;
    }

    // ---------------------------------------------------------------- RDF/XML

    /// The element name of a predicate. `root`: Some while the first line is being written: the namespace is
    /// then declared there; later a namespace that is new is declared on the element itself.
    fn element(&mut self, iri: &str, root: Option<&mut String>) -> Result<String, String> {
        if let Some(e) = self.elements.get(iri) {
            return Ok(e.clone());
        }
        let Some((ns, local)) = split_xml(iri) else {
            return Err(format!("RDF/XML cannot write the predicate <{iri}>: an element needs a name, and this IRI does not end in one. Ask for Turtle, N-Triples or JSON-LD"));
        };
        let known = self.names.contains_key(ns);
        let name = self.prefix(ns, true).unwrap_or_default();
        let mut declared = String::new();
        if name.is_empty() {
            // no more names are made up: the element declares its namespace as its own default
            declared.push_str(" xmlns=\"");
            xml_text(ns, true, &mut declared)?;
            declared.push('"');
        } else if !known {
            declared.push_str(&format!(" xmlns:{name}=\""));
            xml_text(ns, true, &mut declared)?;
            declared.push('"');
        }
        let element = if name.is_empty() { local.to_string() } else { format!("{name}:{local}") };
        match root {
            Some(root) if !name.is_empty() => {
                root.push_str(&declared.replace(" xmlns", "\n         xmlns"));
                self.elements.insert(iri.to_string(), element.clone());
                Ok(element)
            }
            // (declared here and now: the name with what declares it, for this one use)
            _ if !declared.is_empty() => {
                if !name.is_empty() {
                    // the name is not declared at the root, so every element that uses it declares it
                    self.names.remove(ns);
                    self.used.remove(&name);
                }
                Ok(format!("{element}{declared}"))
            }
            _ => {
                self.elements.insert(iri.to_string(), element.clone());
                Ok(element)
            }
        }
    }

    fn xml_node(&mut self, t: &Term, about: &str, out: &mut String) -> Result<(), String> {
        match t {
            Term::Iri(i) => {
                out.push_str(&format!(" rdf:{about}=\""));
                xml_text(i, true, out)?;
                out.push('"');
            }
            Term::Blank(b) => {
                out.push_str(" rdf:nodeID=\"");
                out.push_str(&label(b, false));
                out.push('"');
            }
            Term::Literal { .. } => return Err("RDF/XML cannot write a literal as a subject".to_string()),
        }
        Ok(())
    }

    fn xml(&mut self, out: &mut String, s: &Term, p: &Term, o: &Term) -> Result<(), String> {
        let Term::Iri(p) = p else { return Err("a predicate is an IRI".to_string()) };
        if self.subject.as_ref() != Some(s) {
            if self.subject.is_some() {
                out.push_str("  </rdf:Description>\n");
            }
            out.push_str("  <rdf:Description");
            self.xml_node(s, "about", out)?;
            out.push_str(">\n");
            self.subject = Some(s.clone());
        }
        let element = self.element(p, None)?;
        let name = element.split(' ').next().unwrap_or(&element).to_string();
        out.push_str("    <");
        out.push_str(&element);
        match o {
            Term::Literal { value, datatype } => {
                if let Some(tag) = datatype.strip_prefix('@') {
                    out.push_str(" xml:lang=\"");
                    xml_text(tag, true, out)?;
                    out.push('"');
                } else if datatype.strip_prefix(XSD) != Some("string") {
                    out.push_str(" rdf:datatype=\"");
                    xml_text(datatype, true, out)?;
                    out.push('"');
                }
                out.push('>');
                xml_text(value, false, out)?;
                out.push_str(&format!("</{name}>\n"));
            }
            node => {
                self.xml_node(node, "resource", out)?;
                out.push_str("/>\n");
            }
        }
        Ok(())
    }

    // ---------------------------------------------------------------- JSON-LD

    fn json_id(t: &Term, out: &mut String) {
        match t {
            Term::Blank(b) => json_text(&format!("_:{}", label(b, true)), out),
            Term::Iri(i) => json_text(i, out),
            Term::Literal { value, .. } => json_text(value, out),
        }
    }

    /// Writes the objects gathered for the subject and predicate at hand as one entry of the node.
    fn json_entry(&mut self, out: &mut String) {
        let Some(Term::Iri(p)) = self.predicate.take() else { return };
        let objects = std::mem::take(&mut self.objects);
        // rdf:type is "@type", which holds IRIs and blank nodes; a type that is a literal stays under the IRI
        let (types, rest): (Vec<&Term>, Vec<&Term>) = if p.strip_prefix(RDF) == Some("type") {
            objects.iter().partition(|o| !matches!(o, Term::Literal { .. }))
        } else {
            (Vec::new(), objects.iter().collect())
        };
        if !types.is_empty() {
            out.push_str(",\n  \"@type\": [");
            for (i, t) in types.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                Self::json_id(t, out);
            }
            out.push(']');
        }
        if rest.is_empty() {
            return;
        }
        out.push_str(",\n  ");
        json_text(&p, out);
        out.push_str(": [");
        for (i, o) in rest.iter().enumerate() {
            out.push_str(if i > 0 { ",\n    " } else { "" });
            match o {
                Term::Literal { value, datatype } => {
                    out.push_str("{\"@value\": ");
                    json_text(value, out);
                    if let Some(tag) = datatype.strip_prefix('@') {
                        out.push_str(", \"@language\": ");
                        json_text(tag, out);
                    } else if datatype.strip_prefix(XSD) != Some("string") {
                        out.push_str(", \"@type\": ");
                        json_text(datatype, out);
                    }
                    out.push('}');
                }
                node => {
                    out.push_str("{\"@id\": ");
                    Self::json_id(node, out);
                    out.push('}');
                }
            }
        }
        out.push(']');
    }

    fn json(&mut self, out: &mut String, s: &Term, p: &Term, o: &Term) {
        let same_subject = self.subject.as_ref() == Some(s);
        let same_predicate = same_subject && self.predicate.as_ref() == Some(p);
        if !same_predicate || self.objects.len() >= 10_000 {
            self.json_entry(out);
        }
        // a node holds a predicate once: when one comes again, the node is closed and written again with the same @id
        let key = match p {
            Term::Iri(i) => i.as_str(),
            _ => "",
        };
        let again = same_subject && self.predicate.is_none() && self.keys.contains(key);
        if !same_subject || again {
            if self.subject.is_some() {
                out.push_str("\n}");
            }
            out.push_str(if self.nodes > 0 { ",\n{\n  \"@id\": " } else { "\n{\n  \"@id\": " });
            Self::json_id(s, out);
            self.nodes += 1;
            self.subject = Some(s.clone());
            self.keys.clear();
        }
        if self.predicate.is_none() {
            self.predicate = Some(p.clone());
            self.keys.insert(key.to_string());
        }
        self.objects.push(o.clone());
    }

    // ---------------------------------------------------------------- all formats

    /// The beginning of the text. `predicates`: the predicates that will come, as far as known: RDF/XML declares
    /// their namespaces in its first line, and says before anything is written when it cannot name one of them.
    pub fn begin<'a>(&mut self, out: &mut String, predicates: impl Iterator<Item = &'a str>) -> Result<(), String> {
        self.began = true;
        match self.format {
            GraphFormat::RdfXml => {
                self.names.insert(RDF.to_string(), "rdf".to_string());
                self.used.insert("rdf".to_string());
                let mut root = String::new();
                for p in predicates {
                    self.element(p, Some(&mut root))?;
                }
                out.push_str("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<rdf:RDF xmlns:rdf=\"");
                out.push_str(RDF);
                out.push('"');
                out.push_str(&root);
                out.push_str(">\n");
            }
            GraphFormat::JsonLd => out.push('['),
            _ => {}
        }
        Ok(())
    }

    /// One statement. `g`: its graph, for the formats that say it (None: the default graph); others pass over it.
    pub fn statement(&mut self, out: &mut String, g: Option<&Term>, s: &Term, p: &Term, o: &Term) -> Result<(), String> {
        debug_assert!(self.began);
        match self.format {
            GraphFormat::NTriples | GraphFormat::NQuads => {
                s.write(out);
                out.push(' ');
                p.write(out);
                out.push(' ');
                o.write(out);
                if let (GraphFormat::NQuads, Some(g)) = (self.format, g) {
                    out.push(' ');
                    g.write(out);
                }
                out.push_str(" .\n");
            }
            GraphFormat::Turtle => self.turtle(out, None, s, p, o),
            GraphFormat::Trig => self.turtle(out, g, s, p, o),
            GraphFormat::RdfXml => self.xml(out, s, p, o)?,
            GraphFormat::JsonLd => self.json(out, s, p, o),
        }
        Ok(())
    }

    pub fn end(&mut self, out: &mut String) {
        match self.format {
            GraphFormat::Turtle | GraphFormat::Trig => {
                if self.subject.take().is_some() {
                    self.block.push_str(" .\n");
                    self.turtle_flush(out);
                }
                if self.open {
                    out.push_str("}\n");
                    self.open = false;
                }
            }
            GraphFormat::RdfXml => {
                if self.subject.take().is_some() {
                    out.push_str("  </rdf:Description>\n");
                }
                out.push_str("</rdf:RDF>\n");
            }
            GraphFormat::JsonLd => {
                self.json_entry(out);
                if self.subject.take().is_some() {
                    out.push_str("\n}");
                }
                out.push_str("\n]\n");
            }
            _ => {}
        }
    }
}

/// Triples held in memory as one text. `prefixes` and `frequent`: see Writer::new.
pub fn text_of(triples: &[[Term; 3]], format: GraphFormat, prefixes: &[(String, String)], frequent: &[String]) -> Result<String, String> {
    let mut out = String::new();
    let mut w = Writer::new(format, prefixes, frequent);
    if matches!(format, GraphFormat::NTriples | GraphFormat::NQuads) {
        w.begin(&mut out, std::iter::empty())?;
        for t in triples {
            w.statement(&mut out, None, &t[0], &t[1], &t[2])?;
        }
        return Ok(out);
    }
    let mut predicates: Vec<&str> = Vec::new();
    let mut seen: HashSet<&str> = HashSet::new();
    for t in triples {
        if let Term::Iri(p) = &t[1] {
            if seen.insert(p) {
                predicates.push(p);
            }
        }
    }
    w.begin(&mut out, predicates.into_iter())?;
    for i in grouped(triples) {
        let t = &triples[i];
        w.statement(&mut out, None, &t[0], &t[1], &t[2])?;
    }
    w.end(&mut out);
    Ok(out)
}

/// The predicates that the graphs `graphs` of a database have (None: all graphs), as IRIs: a predicate's List
/// says which graphs hold it.
fn predicates_of(st: &Store, graphs: Option<&[u64]>) -> Vec<String> {
    let numbers: Option<HashSet<u32>> = graphs.filter(|_| st.has_graphs()).map(|ids| {
        st.graph_numbers.iter().filter(|(_, id)| ids.contains(id)).map(|(n, _)| *n).chain(ids.contains(&0).then_some(0)).collect()
    });
    let mut out = Vec::new();
    for k in 0..st.count(PREDICATE) {
        let id = st.id_at(PREDICATE, k);
        if numbers.as_ref().is_none_or(|ns| st.list(PREDICATE, id).iter().any(|(n, _)| ns.contains(n))) {
            if let Term::Iri(p) = st.term(PREDICATE, id) {
                out.push(p);
            }
        }
    }
    out
}

/// Writes statements of a database as text. `graphs`: the graphs by ID (0: the default graph); None: all of them,
/// and for a format that names no graphs each triple once, however many graphs have it. `sink` is given the text
/// piece by piece and empties it; it answers false when no more is wanted. Returns the statements written.
///
/// Err before `sink` was called for the first time: nothing could be written in this format (see the top of this
/// file). Err after that: the text given so far is not whole.
pub fn write_store(st: &Store, graphs: Option<&[u64]>, format: GraphFormat, prefixes: &[(String, String)],
                   sink: &mut dyn FnMut(&mut String) -> bool) -> Result<u64, String> {
    let mut out = String::new();
    let mut n = 0u64;
    let wanted = |g: u64| graphs.is_none_or(|ids| ids.contains(&g));
    let lines = matches!(format, GraphFormat::NTriples | GraphFormat::NQuads);
    let mut w = Writer::new(format, prefixes, &st.prefixes.list);
    if !lines {
        let predicates = predicates_of(st, graphs);
        w.begin(&mut out, predicates.iter().map(|p| p.as_str()))?;
    } else {
        w.began = true;
    }
    // a subject and its predicate come many times in a row: their text, or their term, is made once
    let (mut last_s, mut last_p, mut last_g) = (u64::MAX, u64::MAX, u64::MAX);
    let (mut s_text, mut p_text, mut g_text) = (String::new(), String::new(), String::new());
    let (mut s_term, mut p_term, mut g_term): (Option<Term>, Option<Term>, Option<Term>) = (None, None, None);
    let mut failed: Option<String> = None;
    let mut stopped = false;
    let mut row = |g: u64, s: u64, p: u64, o: u64| -> bool {
        if lines {
            if s != last_s {
                s_text = st.text(SUBJECT, s);
                last_s = s;
            }
            if p != last_p {
                p_text = st.text(PREDICATE, p);
                last_p = p;
            }
            out.push_str(&s_text);
            out.push(' ');
            out.push_str(&p_text);
            out.push(' ');
            out.push_str(&st.text(OBJECT, o));
            if format == GraphFormat::NQuads && g != 0 {
                if g != last_g {
                    g_text = st.text(GRAPH, g);
                    last_g = g;
                }
                out.push(' ');
                out.push_str(&g_text);
            }
            out.push_str(" .\n");
        } else {
            if s != last_s || s_term.is_none() {
                s_term = Some(st.term(SUBJECT, s));
                last_s = s;
            }
            if p != last_p || p_term.is_none() {
                p_term = Some(st.term(PREDICATE, p));
                last_p = p;
            }
            if g != last_g {
                g_term = (g != 0).then(|| st.term(GRAPH, g));
                last_g = g;
            }
            if let Err(e) = w.statement(&mut out, g_term.as_ref(), s_term.as_ref().unwrap(), p_term.as_ref().unwrap(), &st.term(OBJECT, o)) {
                failed = Some(e);
                return false;
            }
        }
        n += 1;
        if out.len() >= 64 << 10 && !sink(&mut out) {
            stopped = true;
            return false;
        }
        true
    };
    if !st.has_graphs() || (graphs.is_none() && !format.with_graphs()) {
        // every triple once, in the order of the subjects
        if wanted(0) || st.has_graphs() {
            st.each(None, None, None, &mut |s, p, o, _| row(0, s, p, o));
        }
    } else {
        let mut ids: Vec<u64> = match graphs {
            Some(ids) => ids.to_vec(),
            None => std::iter::once(0).chain(st.graph_ids()).collect(),
        };
        ids.sort_unstable();
        ids.dedup();
        'graphs: for g in ids {
            let (lo, hi) = st.graph_keys(g);
            for k in lo..hi {
                let (s, p) = st.graph_key(k);
                let (a, b) = st.graph_values(k);
                for j in a..b {
                    if !row(g, s, p, st.graph_value(j)) {
                        break 'graphs;
                    }
                }
            }
        }
    }
    if let Some(e) = failed {
        return Err(e);
    }
    if !stopped {
        w.end(&mut out);
        sink(&mut out);
    }
    Ok(n)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn iri(x: &str) -> Term {
        Term::Iri(x.to_string())
    }

    fn lit(v: &str, dt: &str) -> Term {
        Term::Literal { value: v.to_string(), datatype: if dt.starts_with('@') { dt.to_string() } else { format!("{XSD}{dt}") } }
    }

    #[test]
    fn splits() {
        assert_eq!(split_turtle("http://e/a#b"), Some(("http://e/a#", "b")));
        assert_eq!(split_turtle("http://e/a/9x.y"), Some(("http://e/a/", "9x.y")));
        for whole in ["http://e/a/", "http://e/a/b.", "http://e/a/b c", "http://e/a/b%20c", "urn:x:y", "http://e/a/b:c"] {
            assert_eq!(split_turtle(whole), None, "{whole}");
        }
        assert_eq!(split_xml("http://e/a#b"), Some(("http://e/a#", "b")));
        assert_eq!(split_xml("http://e/a/9x"), Some(("http://e/a/9", "x")));
        assert_eq!(split_xml("http://e/v1.0/name"), Some(("http://e/v1.0/", "name")));
        for none in ["http://e/a/", "http://e/a/123", "http://e/a#-"] {
            assert_eq!(split_xml(none), None, "{none}");
        }
    }

    #[test]
    fn numbers_stay_as_written() {
        for (v, dt, yes) in [("5", "integer", true), ("-5", "integer", true), ("0", "integer", true), ("-05", "integer", false), ("+5", "integer", false),
                             ("-0", "integer", false), ("5.0", "integer", false), ("", "integer", false), ("1.50", "decimal", true), ("-0.5", "decimal", true),
                             (".5", "decimal", false), ("01.5", "decimal", false), ("1.", "decimal", false), ("1", "decimal", false), ("+1.5", "decimal", false),
                             ("1e0", "double", false), ("1.5E-3", "double", false), ("NaN", "double", false), ("true", "boolean", true),
                             ("1", "boolean", false), ("5", "int", false)] {
            assert_eq!(bare(v, &format!("{XSD}{dt}")), yes, "{v} {dt}");
        }
    }

    #[test]
    fn labels_never_meet() {
        assert_eq!(label("b1", true), "b1");
        assert_eq!(label("f2.q1", false), "f2.q1");
        assert_eq!(label("1a", true), "1a");
        assert_eq!(label("1a", false), "tg_enc_3161");
        assert_eq!(label("a b", true), "tg_enc_612062");
        assert_eq!(label("tg_enc_61", true), "tg_enc_74675f656e635f3631");
        assert_eq!(label("x.", true), "tg_enc_782e");
    }

    #[test]
    fn turtle_groups_and_names() {
        let t = vec![
            [iri("http://e/a"), iri("http://e/p"), lit("5", "integer")],
            [iri("http://e/b"), iri(&format!("{RDF}type")), iri("http://e/C")],
            [iri("http://e/a"), iri("http://e/p"), lit("x\"y\n", "string")],
            [iri("http://e/a"), iri("http://other/q"), lit("hej", "@sv")],
            [Term::Blank("n1".into()), iri("http://e/p"), lit("05x", "integer")],
        ];
        let text = text_of(&t, GraphFormat::Turtle, &[("e".to_string(), "http://e/".to_string())], &[]).unwrap();
        assert_eq!(text, "@prefix e: <http://e/> .\n@prefix ns1: <http://other/> .\ne:a e:p 5 ,\n        \"x\\\"y\\n\" ;\n    ns1:q \"hej\"@sv .\n\
                          e:b a e:C .\n@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .\n_:n1 e:p \"05x\"^^xsd:integer .\n");
    }

    #[test]
    fn xml_and_json() {
        let t = vec![
            [iri("http://e/a"), iri("http://e/p"), lit("a<b & c\r", "string")],
            [iri("http://e/a"), iri(&format!("{RDF}type")), iri("http://e/C")],
            [iri("http://e/a"), iri("http://e/p"), Term::Blank("1x".into())],
        ];
        let xml = text_of(&t, GraphFormat::RdfXml, &[], &[]).unwrap();
        assert!(xml.contains("xmlns:ns1=\"http://e/\"") && xml.contains("<ns1:p>a&lt;b &amp; c&#13;</ns1:p>") && xml.contains("<ns1:p rdf:nodeID=\"tg_enc_3178\"/>")
            && xml.contains("<rdf:type rdf:resource=\"http://e/C\"/>"), "{xml}");
        assert!(text_of(&[[iri("http://e/a"), iri("http://e/123"), iri("http://e/b")]], GraphFormat::RdfXml, &[], &[]).unwrap_err().contains("cannot write the predicate"));
        assert!(text_of(&[[iri("http://e/a"), iri("http://e/p"), lit("\u{1}", "string")]], GraphFormat::RdfXml, &[], &[]).unwrap_err().contains("U+0001"));
        let json = text_of(&t, GraphFormat::JsonLd, &[], &[]).unwrap();
        assert_eq!(json, "[\n{\n  \"@id\": \"http://e/a\",\n  \"http://e/p\": [{\"@value\": \"a<b & c\\r\"},\n    {\"@id\": \"_:1x\"}],\n  \"@type\": [\"http://e/C\"]\n}\n]\n");
    }

    #[test]
    fn trig_closes_a_graph_for_a_prefix_line() {
        let mut w = Writer::new(GraphFormat::Trig, &[], &[]);
        let mut out = String::new();
        w.begin(&mut out, std::iter::empty()).unwrap();
        let g = iri("http://e/g");
        w.statement(&mut out, None, &iri("http://e/a"), &iri("http://e/p"), &lit("1", "integer")).unwrap();
        w.statement(&mut out, Some(&g), &iri("http://e/a"), &iri("http://e/p"), &lit("2", "integer")).unwrap();
        w.statement(&mut out, Some(&g), &iri("http://e/b"), &iri("http://f/q"), &lit("3", "integer")).unwrap();
        w.end(&mut out);
        // (a namespace gets its name when a predicate first needs one; from then on every IRI of it is written short)
        assert_eq!(out, "@prefix ns1: <http://e/> .\n<http://e/a> ns1:p 1 .\nns1:g {\n    ns1:a ns1:p 2 .\n}\n@prefix ns2: <http://f/> .\n\
                         ns1:g {\n    ns1:b ns2:q 3 .\n}\n");
    }
}
