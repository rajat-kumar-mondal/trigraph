// Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later
//! RDF terms and a reader for N-Triples and N-Quads lines.

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Term {
    Iri(String),
    Blank(String),
    /// datatype is a full IRI, or "@tag" for a language-tagged string (tag in lower case)
    Literal { value: String, datatype: String },
}

pub const XSD: &str = "http://www.w3.org/2001/XMLSchema#";

impl Term {
    /// The term as it is written in N-Triples.
    pub fn write(&self, out: &mut String) {
        match self {
            Term::Iri(i) => {
                out.push('<');
                out.push_str(i);
                out.push('>');
            }
            Term::Blank(b) => {
                out.push_str("_:");
                out.push_str(b);
            }
            Term::Literal { value, datatype } => {
                out.push('"');
                for c in value.chars() {
                    match c {
                        '\\' => out.push_str("\\\\"),
                        '"' => out.push_str("\\\""),
                        '\n' => out.push_str("\\n"),
                        '\r' => out.push_str("\\r"),
                        '\t' => out.push_str("\\t"),
                        c => out.push(c),
                    }
                }
                out.push('"');
                if let Some(tag) = datatype.strip_prefix('@') {
                    out.push('@');
                    out.push_str(tag);
                } else if datatype.strip_prefix(XSD) != Some("string") {
                    out.push_str("^^<");
                    out.push_str(datatype);
                    out.push('>');
                }
            }
        }
    }
}

/// One parsed statement: subject, predicate, object and the graph (None for the default graph).
pub type Quad = (Term, Term, Term, Option<Term>);

struct Cursor<'a> {
    s: &'a [u8],
    i: usize,
}

impl<'a> Cursor<'a> {
    fn ws(&mut self) {
        while self.i < self.s.len() && (self.s[self.i] == b' ' || self.s[self.i] == b'\t') {
            self.i += 1;
        }
    }
    fn peek(&self) -> Option<u8> {
        self.s.get(self.i).copied()
    }
    fn err<T>(&self, what: &str) -> Result<T, String> {
        Err(format!("{} at column {}", what, self.i + 1))
    }

    fn escape(&mut self, out: &mut String) -> Result<(), String> {
        // the backslash has been read
        let c = match self.peek() {
            Some(c) => c,
            None => return self.err("unfinished escape"),
        };
        self.i += 1;
        match c {
            b't' => out.push('\t'),
            b'b' => out.push('\u{8}'),
            b'n' => out.push('\n'),
            b'r' => out.push('\r'),
            b'f' => out.push('\u{c}'),
            b'"' => out.push('"'),
            b'\'' => out.push('\''),
            b'\\' => out.push('\\'),
            b'u' | b'U' => {
                let n = if c == b'u' { 4 } else { 8 };
                if self.i + n > self.s.len() {
                    return self.err("short unicode escape");
                }
                let hex = std::str::from_utf8(&self.s[self.i..self.i + n]).map_err(|e| e.to_string())?;
                let v = u32::from_str_radix(hex, 16).map_err(|_| format!("bad unicode escape {}", hex))?;
                out.push(char::from_u32(v).ok_or_else(|| format!("not a character: {}", hex))?);
                self.i += n;
            }
            _ => return self.err("unknown escape"),
        }
        Ok(())
    }

    fn iri(&mut self) -> Result<String, String> {
        if self.peek() != Some(b'<') {
            return self.err("expected <");
        }
        self.i += 1;
        let mut out = String::new();
        let start = self.i;
        let mut plain = true;
        while let Some(c) = self.peek() {
            match c {
                b'>' => {
                    if plain {
                        out.push_str(std::str::from_utf8(&self.s[start..self.i]).map_err(|e| e.to_string())?);
                    }
                    self.i += 1;
                    return Ok(out);
                }
                b'\\' => {
                    if plain {
                        out.push_str(std::str::from_utf8(&self.s[start..self.i]).map_err(|e| e.to_string())?);
                        plain = false;
                    }
                    self.i += 1;
                    self.escape(&mut out)?;
                }
                _ => {
                    if !plain {
                        let len = utf8_len(c);
                        out.push_str(std::str::from_utf8(&self.s[self.i..self.i + len]).map_err(|e| e.to_string())?);
                        self.i += len;
                    } else {
                        self.i += 1;
                    }
                }
            }
        }
        self.err("unfinished IRI")
    }

    fn blank(&mut self) -> Result<String, String> {
        // "_:" has been checked
        self.i += 2;
        let start = self.i;
        while let Some(c) = self.peek() {
            if c == b' ' || c == b'\t' {
                break;
            }
            self.i += 1;
        }
        let mut end = self.i;
        if end > start && self.s[end - 1] == b'.' && self.rest_is_end(end) {
            end -= 1; // "_:b1." at the end of a line
            self.i = end;
        }
        if end == start {
            return self.err("empty blank node label");
        }
        Ok(std::str::from_utf8(&self.s[start..end]).map_err(|e| e.to_string())?.to_string())
    }

    fn rest_is_end(&self, from: usize) -> bool {
        self.s[from..].iter().all(|c| *c == b' ' || *c == b'\t' || *c == b'\r')
    }

    fn literal(&mut self) -> Result<Term, String> {
        self.i += 1; // opening quote
        let mut value = String::new();
        loop {
            let c = match self.peek() {
                Some(c) => c,
                None => return self.err("unfinished literal"),
            };
            if c == b'"' {
                self.i += 1;
                break;
            }
            if c == b'\\' {
                self.i += 1;
                self.escape(&mut value)?;
                continue;
            }
            let len = utf8_len(c);
            value.push_str(std::str::from_utf8(&self.s[self.i..self.i + len]).map_err(|e| e.to_string())?);
            self.i += len;
        }
        let datatype = match self.peek() {
            Some(b'@') => {
                self.i += 1;
                let start = self.i;
                while let Some(c) = self.peek() {
                    if c.is_ascii_alphanumeric() || c == b'-' {
                        self.i += 1;
                    } else {
                        break;
                    }
                }
                format!("@{}", std::str::from_utf8(&self.s[start..self.i]).unwrap().to_ascii_lowercase())
            }
            Some(b'^') => {
                if self.s.get(self.i + 1) != Some(&b'^') {
                    return self.err("expected ^^");
                }
                self.i += 2;
                self.iri()?
            }
            _ => format!("{}string", XSD),
        };
        Ok(Term::Literal { value, datatype })
    }

    fn term(&mut self, literal_ok: bool) -> Result<Term, String> {
        match self.peek() {
            Some(b'<') => Ok(Term::Iri(self.iri()?)),
            Some(b'_') if self.s.get(self.i + 1) == Some(&b':') => Ok(Term::Blank(self.blank()?)),
            Some(b'"') if literal_ok => self.literal(),
            _ => self.err("expected a term"),
        }
    }
}

fn utf8_len(first: u8) -> usize {
    match first {
        0x00..=0x7f => 1,
        0xc0..=0xdf => 2,
        0xe0..=0xef => 3,
        _ => 4,
    }
}

/// Read one term written as in N-Triples: <iri>, _:label or a literal.
pub fn parse_term(text: &str) -> Result<Term, String> {
    let mut c = Cursor { s: text.trim().as_bytes(), i: 0 };
    let t = c.term(true)?;
    if c.i != c.s.len() {
        return c.err("text after the term");
    }
    Ok(t)
}

/// Read one N-Triples or N-Quads line. Ok(None) for an empty line or a comment.
pub fn parse_line(line: &str) -> Result<Option<Quad>, String> {
    let mut c = Cursor { s: line.as_bytes(), i: 0 };
    c.ws();
    match c.peek() {
        None | Some(b'#') | Some(b'\r') => return Ok(None),
        _ => {}
    }
    let s = c.term(false)?;
    c.ws();
    let p = match c.term(false)? {
        Term::Iri(i) => Term::Iri(i),
        _ => return Err("a predicate is an IRI".into()),
    };
    c.ws();
    let o = c.term(true)?;
    c.ws();
    let g = if c.peek() == Some(b'.') { None } else { Some(c.term(false)?) };
    c.ws();
    if c.peek() != Some(b'.') {
        return c.err("expected .");
    }
    Ok(Some((s, p, o, g)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_quads() {
        let q = parse_line(r#"<http://a/s> <http://a/p> "x\"y"@EN <http://a/g> ."#).unwrap().unwrap();
        assert_eq!(q.0, Term::Iri("http://a/s".into()));
        assert_eq!(q.2, Term::Literal { value: "x\"y".into(), datatype: "@en".into() });
        assert_eq!(q.3, Some(Term::Iri("http://a/g".into())));
        let t = parse_line(r#"_:b1 <http://a/p> "5"^^<http://www.w3.org/2001/XMLSchema#integer> ."#).unwrap().unwrap();
        assert_eq!(t.0, Term::Blank("b1".into()));
        assert!(t.3.is_none());
        assert!(parse_line("# comment").unwrap().is_none());
        assert!(parse_line("<a> <b> .").is_err());
    }
}
