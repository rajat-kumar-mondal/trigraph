// Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later
//! Regular expressions for REGEX and REPLACE: the XPath/XQuery syntax SPARQL asks for (alternatives, groups,
//! character classes with ranges, negation and subtraction, the escapes \d \w \s \i \c and their negations, \p{..},
//! quantifiers with a lazy form, back-references, "^" and "$"), with the flags i, s, m, x and q.
//!
//! A pattern is turned into a small tree and matched by trying the alternatives in order and going back on failure.
//! A pattern without any special character is searched as plain text.

type Caps = Vec<Option<(usize, usize)>>;

#[derive(Debug, Clone)]
struct Class {
    neg: bool,
    ranges: Vec<(char, char)>,
    /// named sets: the letter of the escape (d, w, s, i, c, or a Unicode category's first letter), "is negated", and
    /// for a category its second letter
    named: Vec<(char, bool, Option<char>)>,
    minus: Option<Box<Class>>,
}

fn category(c: char, first: char, second: Option<char>) -> bool {
    match (first, second) {
        ('L', None) => c.is_alphabetic(),
        ('L', Some('u')) => c.is_uppercase(),
        ('L', Some('l')) => c.is_lowercase(),
        ('L', Some(_)) => c.is_alphabetic() && !c.is_uppercase() && !c.is_lowercase(),
        ('N', None) => c.is_numeric(),
        ('N', Some('d')) => c.is_ascii_digit() || (c.is_numeric() && c.to_digit(10).is_some()) || (!c.is_ascii() && c.is_numeric()),
        ('N', Some(_)) => c.is_numeric() && !c.is_ascii_digit(),
        ('Z', _) => c.is_whitespace() && !matches!(c, '\t' | '\n' | '\r'),
        ('C', _) => c.is_control(),
        ('P', _) => c.is_ascii_punctuation() && !matches!(c, '$' | '+' | '<' | '=' | '>' | '^' | '`' | '|' | '~')
            || (!c.is_ascii() && !c.is_alphanumeric() && !c.is_whitespace() && !c.is_control()),
        ('S', _) => matches!(c, '$' | '+' | '<' | '=' | '>' | '^' | '`' | '|' | '~'),
        ('M', _) => ('\u{300}'..='\u{36f}').contains(&c),
        _ => false,
    }
}

fn name_start(c: char) -> bool {
    c.is_alphabetic() || c == '_' || c == ':'
}

fn named(c: char, letter: char, second: Option<char>) -> bool {
    match letter {
        'd' => c.is_ascii_digit() || (!c.is_ascii() && c.is_numeric()),
        's' => matches!(c, ' ' | '\t' | '\n' | '\r'),
        'w' => c.is_alphanumeric() || c == '_' || (!c.is_ascii() && !c.is_whitespace() && !c.is_control() && !category(c, 'P', None)),
        'i' => name_start(c),
        'c' => name_start(c) || c.is_ascii_digit() || c == '-' || c == '.' || c == '\u{b7}' || c.is_alphanumeric(),
        other => category(c, other, second),
    }
}

impl Class {
    fn new() -> Class {
        Class { neg: false, ranges: Vec::new(), named: Vec::new(), minus: None }
    }

    fn one(&self, c: char) -> bool {
        self.ranges.iter().any(|(a, b)| *a <= c && c <= *b) || self.named.iter().any(|(l, neg, second)| named(c, *l, *second) != *neg)
    }

    fn has(&self, c: char, fold: bool) -> bool {
        let mut yes = self.one(c);
        if !yes && fold {
            yes = c.to_lowercase().any(|x| self.one(x)) || c.to_uppercase().any(|x| self.one(x));
        }
        let yes = yes != self.neg;
        yes && !self.minus.as_ref().is_some_and(|m| m.has(c, fold))
    }
}

#[derive(Debug, Clone)]
enum Node {
    Char(char),
    Any,
    Set(Class),
    Start,
    End,
    /// the group's number when it captures
    Group(Option<usize>, Box<Node>),
    Cat(Vec<Node>),
    Alt(Vec<Node>),
    /// fewest, most, greedy
    Rep(Box<Node>, usize, usize, bool),
    Back(usize),
}

pub struct Regex {
    node: Node,
    pub groups: usize,
    fold: bool,
    dotall: bool,
    multi: bool,
    /// the pattern is plain text (already folded when `fold`)
    plain: Option<Vec<char>>,
}

struct Reader<'a> {
    p: &'a [char],
    i: usize,
    groups: usize,
    free: bool,
}

impl Reader<'_> {
    fn peek(&self) -> Option<char> {
        self.p.get(self.i).copied()
    }

    fn skip(&mut self) {
        if self.free {
            while self.peek().is_some_and(|c| matches!(c, ' ' | '\t' | '\n' | '\r')) {
                self.i += 1;
            }
        }
    }

    fn alt(&mut self) -> Result<Node, String> {
        let mut alts = vec![self.cat()?];
        while self.peek() == Some('|') {
            self.i += 1;
            alts.push(self.cat()?);
        }
        Ok(if alts.len() == 1 { alts.pop().unwrap() } else { Node::Alt(alts) })
    }

    fn cat(&mut self) -> Result<Node, String> {
        let mut parts = Vec::new();
        loop {
            self.skip();
            match self.peek() {
                None | Some('|') | Some(')') => break,
                _ => {}
            }
            let atom = self.atom()?;
            parts.push(self.quantified(atom)?);
        }
        Ok(if parts.len() == 1 { parts.pop().unwrap() } else { Node::Cat(parts) })
    }

    fn number(&mut self) -> Option<usize> {
        let from = self.i;
        while self.peek().is_some_and(|c| c.is_ascii_digit()) {
            self.i += 1;
        }
        self.p[from..self.i].iter().collect::<String>().parse().ok()
    }

    fn quantified(&mut self, atom: Node) -> Result<Node, String> {
        self.skip();
        let (min, max) = match self.peek() {
            Some('*') => (0, usize::MAX),
            Some('+') => (1, usize::MAX),
            Some('?') => (0, 1),
            Some('{') => {
                let at = self.i;
                self.i += 1;
                let min = self.number();
                let max = if self.peek() == Some(',') {
                    self.i += 1;
                    if self.peek() == Some('}') { Some(usize::MAX) } else { self.number() }
                } else {
                    min
                };
                match (min, max, self.peek()) {
                    (Some(a), Some(b), Some('}')) if a <= b => {
                        self.i += 1;
                        let greedy = if self.peek() == Some('?') { self.i += 1; false } else { true };
                        return self.quantified(Node::Rep(Box::new(atom), a, b, greedy));
                    }
                    _ => {
                        self.i = at;
                        return Err("bad {n,m} in the pattern".into());
                    }
                }
            }
            _ => return Ok(atom),
        };
        self.i += 1;
        let greedy = if self.peek() == Some('?') { self.i += 1; false } else { true };
        if matches!(atom, Node::Start | Node::End) {
            return Err("a quantifier follows ^ or $".into());
        }
        self.quantified(Node::Rep(Box::new(atom), min, max, greedy))
    }

    fn atom(&mut self) -> Result<Node, String> {
        let c = self.peek().ok_or("the pattern ends early")?;
        self.i += 1;
        match c {
            '.' => Ok(Node::Any),
            '^' => Ok(Node::Start),
            '$' => Ok(Node::End),
            '(' => {
                let capture = if self.peek() == Some('?') {
                    if self.p.get(self.i + 1) != Some(&':') {
                        return Err("unknown (? group in the pattern".into());
                    }
                    self.i += 2;
                    None
                } else {
                    self.groups += 1;
                    Some(self.groups)
                };
                let inner = self.alt()?;
                if self.peek() != Some(')') {
                    return Err("missing ) in the pattern".into());
                }
                self.i += 1;
                Ok(Node::Group(capture, Box::new(inner)))
            }
            '[' => Ok(Node::Set(self.class()?)),
            '\\' => self.escape(false).map(|e| match e {
                Esc::Char(c) => Node::Char(c),
                Esc::Named(l, neg, second) => Node::Set(Class { neg: false, ranges: Vec::new(), named: vec![(l, neg, second)], minus: None }),
                Esc::Back(n) => Node::Back(n),
            }),
            '*' | '+' | '?' | '{' => Err(format!("nothing to repeat before {c:?} in the pattern")),
            ')' => Err("unmatched ) in the pattern".into()),
            c => Ok(Node::Char(c)),
        }
    }

    fn escape(&mut self, in_class: bool) -> Result<Esc, String> {
        let c = self.peek().ok_or("the pattern ends with a backslash")?;
        self.i += 1;
        Ok(match c {
            'n' => Esc::Char('\n'),
            'r' => Esc::Char('\r'),
            't' => Esc::Char('\t'),
            'd' | 's' | 'w' | 'i' | 'c' => Esc::Named(c, false, None),
            'D' | 'S' | 'W' | 'I' | 'C' => Esc::Named(c.to_ascii_lowercase(), true, None),
            'p' | 'P' => {
                if self.peek() != Some('{') {
                    return Err("\\p needs {..} in the pattern".into());
                }
                self.i += 1;
                let from = self.i;
                while self.peek().is_some_and(|x| x != '}') {
                    self.i += 1;
                }
                let name: Vec<char> = self.p[from..self.i].to_vec();
                if self.peek() != Some('}') || name.is_empty() || name.len() > 2 || !"LNZCPSM".contains(name[0]) {
                    return Err("unknown \\p{..} in the pattern".into());
                }
                self.i += 1;
                Esc::Named(name[0], c == 'P', name.get(1).copied())
            }
            '1'..='9' if !in_class => {
                let n = c.to_digit(10).unwrap() as usize;
                if n > self.groups {
                    return Err(format!("\\{n} names a group that is not there yet"));
                }
                Esc::Back(n)
            }
            c if c.is_ascii_alphanumeric() => return Err(format!("unknown escape \\{c} in the pattern")),
            c => Esc::Char(c),
        })
    }

    fn class(&mut self) -> Result<Class, String> {
        let mut cl = Class::new();
        if self.peek() == Some('^') {
            cl.neg = true;
            self.i += 1;
        }
        let mut first = true;
        loop {
            let c = self.peek().ok_or("missing ] in the pattern")?;
            if c == ']' && !first {
                self.i += 1;
                return Ok(cl);
            }
            first = false;
            if c == '-' && self.p.get(self.i + 1) == Some(&'[') {
                self.i += 2;
                cl.minus = Some(Box::new(self.class()?));
                if self.peek() != Some(']') {
                    return Err("missing ] in the pattern".into());
                }
                self.i += 1;
                return Ok(cl);
            }
            self.i += 1;
            let low = if c == '\\' {
                match self.escape(true)? {
                    Esc::Char(x) => x,
                    Esc::Named(l, neg, second) => {
                        cl.named.push((l, neg, second));
                        continue;
                    }
                    Esc::Back(_) => unreachable!(),
                }
            } else {
                c
            };
            if self.peek() == Some('-') && !matches!(self.p.get(self.i + 1), Some(']') | Some('[') | None) {
                self.i += 1;
                let mut high = self.peek().ok_or("missing ] in the pattern")?;
                self.i += 1;
                if high == '\\' {
                    match self.escape(true)? {
                        Esc::Char(x) => high = x,
                        _ => return Err("a range in the pattern ends in a class".into()),
                    }
                }
                if high < low {
                    return Err("a range in the pattern runs backwards".into());
                }
                cl.ranges.push((low, high));
            } else {
                cl.ranges.push((low, low));
            }
        }
    }
}

enum Esc {
    Char(char),
    Named(char, bool, Option<char>),
    Back(usize),
}

/// Steps one search may take before it is given up as too costly (it then counts as no match).
const STEPS: usize = 50_000_000;

struct Run<'a> {
    t: &'a [char],
    fold: bool,
    dotall: bool,
    multi: bool,
    steps: usize,
}

type Next<'k> = &'k mut dyn FnMut(&mut Run, usize, &mut Caps) -> bool;

fn lower(c: char) -> char {
    c.to_lowercase().next().unwrap_or(c)
}

impl Run<'_> {
    fn eq(&self, a: char, b: char) -> bool {
        a == b || (self.fold && lower(a) == lower(b))
    }

    /// One character's worth of pattern: does it match the character at `i`?
    fn single(&self, n: &Node, i: usize) -> Option<bool> {
        let c = self.t.get(i).copied();
        Some(match n {
            Node::Char(x) => c.is_some_and(|c| self.eq(c, *x)),
            Node::Any => c.is_some_and(|c| self.dotall || (c != '\n' && c != '\r')),
            Node::Set(cl) => c.is_some_and(|c| cl.has(c, self.fold)),
            _ => return None,
        })
    }

    fn go(&mut self, n: &Node, i: usize, caps: &mut Caps, k: Next) -> bool {
        self.steps += 1;
        if self.steps > STEPS {
            return false;
        }
        match n {
            Node::Char(_) | Node::Any | Node::Set(_) => self.single(n, i) == Some(true) && k(self, i + 1, caps),
            Node::Start => (i == 0 || (self.multi && self.t[i - 1] == '\n')) && k(self, i, caps),
            Node::End => (i == self.t.len() || (self.multi && self.t[i] == '\n')) && k(self, i, caps),
            Node::Group(None, inner) => self.go(inner, i, caps, k),
            Node::Group(Some(g), inner) => {
                let g = *g;
                let before = caps[g];
                let ok = self.go(inner, i, caps, &mut |m, j, caps| {
                    let was = caps[g];
                    caps[g] = Some((i, j));
                    if k(m, j, caps) {
                        return true;
                    }
                    caps[g] = was;
                    false
                });
                if !ok {
                    caps[g] = before;
                }
                ok
            }
            Node::Cat(parts) => self.cat(parts, i, caps, k),
            Node::Alt(alts) => {
                for a in alts {
                    if self.go(a, i, caps, k) {
                        return true;
                    }
                }
                false
            }
            Node::Rep(inner, min, max, greedy) => {
                if self.single(inner, usize::MAX).is_some() {
                    // a run of single characters is counted, not walked into
                    let mut n = 0;
                    while n < *max && self.single(inner, i + n) == Some(true) {
                        n += 1;
                    }
                    if n < *min {
                        return false;
                    }
                    if *greedy {
                        let mut take = n;
                        loop {
                            if k(self, i + take, caps) {
                                return true;
                            }
                            if take == *min || self.steps > STEPS {
                                return false;
                            }
                            take -= 1;
                            self.steps += 1;
                        }
                    }
                    for take in *min..=n {
                        self.steps += 1;
                        if k(self, i + take, caps) {
                            return true;
                        }
                    }
                    return false;
                }
                self.rep(inner, *min, *max, *greedy, i, 0, caps, k)
            }
            Node::Back(g) => match caps[*g] {
                Some((a, b)) => {
                    let len = b - a;
                    i + len <= self.t.len() && (0..len).all(|x| self.eq(self.t[a + x], self.t[i + x])) && k(self, i + len, caps)
                }
                None => false,
            },
        }
    }

    fn cat(&mut self, parts: &[Node], i: usize, caps: &mut Caps, k: Next) -> bool {
        match parts.split_first() {
            None => k(self, i, caps),
            Some((first, rest)) => self.go(first, i, caps, &mut |m, j, caps| m.cat(rest, j, caps, k)),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn rep(&mut self, inner: &Node, min: usize, max: usize, greedy: bool, i: usize, count: usize, caps: &mut Caps, k: Next) -> bool {
        if count < min {
            return self.go(inner, i, caps, &mut |m, j, caps| m.rep(inner, min, max, greedy, j, count + 1, caps, k));
        }
        if !greedy && k(self, i, caps) {
            return true;
        }
        // one more time round, unless it would stand still
        if count < max && self.go(inner, i, caps, &mut |m, j, caps| j > i && m.rep(inner, min, max, greedy, j, count + 1, caps, k)) {
            return true;
        }
        greedy && k(self, i, caps)
    }
}

pub fn compile(pattern: &str, flags: &str) -> Result<Regex, String> {
    let (mut fold, mut dotall, mut multi, mut free, mut quote) = (false, false, false, false, false);
    for f in flags.chars() {
        match f {
            'i' => fold = true,
            's' => dotall = true,
            'm' => multi = true,
            'x' => free = true,
            'q' => quote = true,
            other => return Err(format!("unknown regex flag {other:?}")),
        }
    }
    let chars: Vec<char> = pattern.chars().collect();
    let special = |c: &char| "\\.^$|?*+()[]{}".contains(*c) || (free && c.is_whitespace());
    if quote || !chars.iter().any(special) {
        let plain: Vec<char> = if fold { chars.iter().map(|c| lower(*c)).collect() } else { chars.clone() };
        let node = Node::Cat(chars.into_iter().map(Node::Char).collect());
        return Ok(Regex { node, groups: 0, fold, dotall, multi, plain: Some(plain) });
    }
    let mut r = Reader { p: &chars, i: 0, groups: 0, free };
    let node = r.alt()?;
    if r.i < chars.len() {
        return Err("unmatched ) in the pattern".into());
    }
    Ok(Regex { node, groups: r.groups, fold, dotall, multi, plain: None })
}

impl Regex {
    /// The first match at or after `from`: the places of the whole match and of each group.
    pub fn find(&self, t: &[char], from: usize) -> Option<Caps> {
        let mut run = Run { t, fold: self.fold, dotall: self.dotall, multi: self.multi, steps: 0 };
        for start in from..=t.len() {
            let mut caps: Caps = vec![None; self.groups + 1];
            let mut end = None;
            if run.go(&self.node, start, &mut caps, &mut |_, j, _| {
                end = Some(j);
                true
            }) {
                caps[0] = Some((start, end.unwrap()));
                return Some(caps);
            }
            if run.steps > STEPS {
                return None;
            }
        }
        None
    }

    pub fn is_match(&self, text: &str) -> bool {
        if let Some(plain) = &self.plain {
            if !self.fold {
                // plain text without case folding: the bytes are searched
                let needle: String = plain.iter().collect();
                return text.contains(&needle);
            }
            let hay: Vec<char> = text.chars().map(lower).collect();
            return plain.is_empty() || hay.windows(plain.len()).any(|w| w == plain.as_slice());
        }
        let t: Vec<char> = text.chars().collect();
        self.find(&t, 0).is_some()
    }

    pub fn matches_empty(&self) -> bool {
        self.find(&[], 0).is_some()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn m(p: &str, f: &str, t: &str) -> bool {
        compile(p, f).unwrap().is_match(t)
    }

    #[test]
    fn matches() {
        assert!(m("^Jane", "", "Jane Doe") && !m("^jane", "", "Jane Doe") && m("^jane", "i", "Jane Doe"));
        assert!(m("[A-Z][a-z]+ [A-Z]", "", "x Jane Doe") && !m("^[a-z]+$", "", "abc1") && m("^[^0-9]+$", "", "abc"));
        assert!(m("a(b|cd)*e", "", "xabcdbe") && !m("^a(b|cd)+e$", "", "ae") && m("^(a+)+b$", "", "aaab"));
        assert!(m("\\d{2,3}-\\w+", "", "tel 12-ab") && !m("^\\d{2,3}$", "", "1234") && m("^\\s*$", "", " \t"));
        assert!(m("(a)(b)\\2\\1", "", "abba") && m("a.c", "s", "a\nc") && !m("a.c", "", "a\nc") && m("^b$", "m", "a\nb\nc"));
        assert!(m("a.c", "q", "xa.cx") && !m("a.c", "q", "abc") && m("a b", "x", "ab") && m("[a-z-[aeiou]]+$", "", "xyz"));
        assert!(!m("^[a-z-[aeiou]]+$", "", "xaz") && m("^\\p{Lu}\\p{Ll}+$", "", "Jane") && m("colou?r", "", "color"));
        assert!(m("a*?b", "", "aaab") && m("", "", "x") && m("\\.", "", "a.b") && !m("\\.", "", "ab"));
        assert!(compile("a(", "").is_err() && compile("[a", "").is_err() && compile("*a", "").is_err() && compile("a", "z").is_err());
        let r = compile("(\\w+)@(\\w+)", "").unwrap();
        let t: Vec<char> = "to bob@site now".chars().collect();
        assert_eq!(r.find(&t, 0).unwrap(), vec![Some((3, 11)), Some((3, 6)), Some((7, 11))]);
    }
}
