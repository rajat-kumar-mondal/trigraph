// Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later
//! The query as the join engine (`eval.rs`) takes it, and the step from the full syntax tree (`syntax.rs`) to it.
//!
//! The text is read by the SPARQL 1.1 parser. A query made of the shapes the join engine answers directly (triple
//! patterns, "+" and "*" on one predicate, FILTER, OPTIONAL, UNION, nested groups, COUNT with GROUP BY, ORDER BY,
//! DISTINCT, LIMIT, OFFSET) is handed to it in the form below. Anything else is handed to the general evaluator
//! (`eval/general.rs`) as the full syntax tree.

use crate::syntax::{self, Ast, Form, Item, Node};
use crate::term::Term;

#[derive(Debug, Clone)]
pub enum PTerm {
    Var(usize),
    Term(Term),
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Op {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Debug, Clone)]
pub struct Agg {
    pub name: String,
    /// None for COUNT(*)
    pub arg: Option<Expr>,
    pub distinct: bool,
    /// GROUP_CONCAT's separator
    pub sep: String,
    /// the variable its value is put in for each group, so the expression around it can read it
    pub slot: usize,
}

#[derive(Debug, Clone)]
pub enum Expr {
    Var(usize),
    Term(Term),
    Cmp(Box<Expr>, Op, Box<Expr>),
    And(Box<Expr>, Box<Expr>),
    Or(Box<Expr>, Box<Expr>),
    Not(Box<Expr>),
    /// '+', '-', '*' or '/'
    Arith(char, Box<Expr>, Box<Expr>),
    Neg(Box<Expr>),
    Plus(Box<Expr>),
    /// value, list, NOT IN
    In(Box<Expr>, Vec<Expr>, bool),
    /// a built-in function by its name in upper case
    Call(String, Vec<Expr>),
    /// a function named by an IRI (the XPath constructor functions)
    Func(String, Vec<Expr>),
    /// pattern, NOT EXISTS
    Exists(Box<Node>, bool),
    Agg(Box<Agg>),
}

impl Expr {
    /// The value of a numeric constant.
    pub fn number(&self) -> Option<f64> {
        match self {
            Expr::Term(t @ Term::Literal { value, .. }) if crate::expr::is_numeric_term(t) => Some(crate::registry::float_of(value)),
            _ => None,
        }
    }
}

#[derive(Debug, Clone)]
pub enum Element {
    Triple([PTerm; 3]),
    /// subject, predicate IRI, object, at least one step ("+") or zero or more ("*")
    Path(PTerm, Term, PTerm, bool),
    Filter(Expr),
    Optional(Group),
    Union(Vec<Group>),
    Group(Group),
}

pub type Group = Vec<Element>;

#[derive(Debug, Clone)]
pub enum Select {
    Var(usize),
    /// COUNT: the counted variable (None for *), DISTINCT, and the variable it is bound to
    Count(Option<usize>, bool, usize),
}

#[derive(Debug, Clone)]
pub struct Query {
    pub ask: bool,
    pub distinct: bool,
    pub select: Option<Vec<Select>>, // None for SELECT *
    pub pattern: Group,
    pub group_by: Vec<usize>,
    pub order: Vec<(Expr, bool)>, // expression, descending
    pub limit: Option<usize>,
    pub offset: usize,
    pub vars: Vec<String>,
}

/// A query as it will be answered: by the join engine in its own form, or by the general evaluator from the tree.
pub enum Plan {
    Fast(Query),
    Full(Box<Ast>),
}

/// Can the join engine's FILTER and ORDER BY take the expression? Err for an expression that is wrong anywhere.
pub fn plain_expr(e: &Expr) -> Result<bool, String> {
    let all = |list: &[&Expr]| -> Result<bool, String> {
        let mut ok = true;
        for x in list {
            ok &= plain_expr(x)?;
        }
        Ok(ok)
    };
    match e {
        Expr::Var(_) | Expr::Term(_) => Ok(true),
        Expr::Cmp(a, _, b) | Expr::And(a, b) | Expr::Or(a, b) | Expr::Arith(_, a, b) => all(&[a, b]),
        Expr::Not(a) | Expr::Neg(a) | Expr::Plus(a) => plain_expr(a),
        Expr::In(a, list, _) => Ok(plain_expr(a)? & all(&list.iter().collect::<Vec<_>>())?),
        // BNODE makes a node for a row, and IRI reads the BASE of the query: both need the general evaluator
        Expr::Call(name, args) => Ok(all(&args.iter().collect::<Vec<_>>())? && !matches!(name.as_str(), "BNODE" | "IRI" | "URI")),
        Expr::Func(_, args) => all(&args.iter().collect::<Vec<_>>()),
        Expr::Exists(..) => Ok(false),
        // the parser lets an aggregate stand only in SELECT, HAVING and ORDER BY; the general evaluator works it out
        Expr::Agg(_) => Ok(false),
    }
}

/// A group in the join engine's form; None when it holds something that engine does not answer as the
/// recommendation defines it. `bound`: the variables that may hold a value when the group is reached. The join
/// engine hands its rows into nested groups, which is right only where `syntax::safe` holds.
fn lower_group(n: &Node, bound: &[bool]) -> Result<Option<Group>, String> {
    let Node::Group(elements, filters) = n else { return Ok(None) };
    let nv = bound.len();
    let mut bound = bound.to_vec();
    let mut out: Group = Vec::new();
    for el in elements {
        if matches!(el, Node::Optional(..) | Node::Union(_) | Node::Group(..)) {
            let inner = match el {
                Node::Optional(inner, _) => inner,
                other => other,
            };
            if !syntax::safe(inner, &bound, nv) {
                return Ok(None);
            }
        }
        match el {
            Node::Bgp(items) => {
                for it in items {
                    match it {
                        Item::T(t) => out.push(Element::Triple(t.clone())),
                        // every property path goes to the general evaluator, which follows 18.4 to the letter
                        Item::P(..) => return Ok(None),
                    }
                }
            }
            Node::Optional(inner, cond) => {
                let Some(mut g) = lower_group(inner, &bound)? else { return Ok(None) };
                if let Some(c) = cond {
                    if !plain_expr(c)? {
                        return Ok(None);
                    }
                    g.push(Element::Filter(c.clone()));
                }
                out.push(Element::Optional(g));
            }
            Node::Union(alts) => {
                let mut branches = Vec::new();
                for a in alts {
                    let Some(g) = lower_group(a, &bound)? else { return Ok(None) };
                    branches.push(g);
                }
                out.push(Element::Union(branches));
            }
            Node::Group(..) => {
                let Some(g) = lower_group(el, &bound)? else { return Ok(None) };
                out.push(Element::Group(g));
            }
            Node::Minus(_) | Node::Graph(..) | Node::Bind(..) | Node::Values(..) | Node::Sub(_) => return Ok(None),
        }
        syntax::mentions(el, &mut bound);
    }
    for f in filters {
        if !plain_expr(f)? {
            return Ok(None);
        }
        out.push(Element::Filter(f.clone()));
    }
    Ok(Some(out))
}

/// The variables an expression reads outside its aggregates.
pub fn outside_aggregates(e: &Expr, out: &mut Vec<bool>) {
    match e {
        Expr::Agg(_) | Expr::Term(_) | Expr::Exists(..) => {}
        Expr::Var(v) => out[*v] = true,
        Expr::Cmp(a, _, b) | Expr::And(a, b) | Expr::Or(a, b) | Expr::Arith(_, a, b) => {
            outside_aggregates(a, out);
            outside_aggregates(b, out);
        }
        Expr::Not(a) | Expr::Neg(a) | Expr::Plus(a) => outside_aggregates(a, out),
        Expr::In(a, list, _) => {
            outside_aggregates(a, out);
            list.iter().for_each(|x| outside_aggregates(x, out));
        }
        Expr::Call(name, args) => {
            if name != "BOUND" {
                args.iter().for_each(|a| outside_aggregates(a, out));
            }
        }
        Expr::Func(_, args) => args.iter().for_each(|a| outside_aggregates(a, out)),
    }
}

fn has_aggregate(e: &Expr) -> bool {
    let mut found = false;
    let _ = syntax::walk_expr(e, &mut |x| {
        found |= matches!(x, Expr::Agg(_));
        Ok(())
    });
    found
}

/// The rules of the grammar's notes that the grammar itself does not say (19.8, notes 12 and 14, and 11.4 to 11.6):
/// a variable given a value by (expression AS ?v) must not be in scope already; with GROUP BY or an aggregate,
/// SELECT may read only the grouped variables outside an aggregate. The subqueries are checked the same way.
pub fn check(q: &Ast, vars: &[String]) -> Result<(), String> {
    let nv = vars.len();
    let mut subs = Vec::new();
    syntax::subqueries(&q.pattern, &mut subs);
    subs.into_iter().try_for_each(|s| check(s, vars))?;
    let name = |v: usize| vars.get(v).map(|s| s.as_str()).unwrap_or("");
    let mut scope = vec![false; nv];
    let mut in_pattern = Vec::new();
    syntax::node_vars(&q.pattern, &mut in_pattern);
    if let Some(v) = &q.values {
        syntax::node_vars(v, &mut in_pattern);
    }
    in_pattern.into_iter().for_each(|v| scope[v] = true);
    let aggregates = q.items.iter().flatten().any(|(_, e)| e.as_ref().is_some_and(has_aggregate))
        || q.having.iter().any(has_aggregate) || q.order.iter().any(|(e, _)| has_aggregate(e));
    if !q.group.is_empty() || aggregates {
        let mut keys = vec![false; nv];
        for (e, alias) in &q.group {
            match (e, alias) {
                (_, Some(a)) => {
                    if scope[*a] {
                        return Err(format!("variable ?{} in GROUP BY is already in use", name(*a)));
                    }
                    keys[*a] = true;
                }
                (Expr::Var(v), None) => keys[*v] = true,
                _ => {}
            }
        }
        if q.items.is_none() && q.form == Form::Select {
            return Err("SELECT * is not allowed with GROUP BY or aggregates".into());
        }
        let mut visible = keys.clone();
        for (v, e) in q.items.iter().flatten() {
            let mut read = vec![false; nv];
            match e {
                None => read[*v] = true,
                Some(e) => outside_aggregates(e, &mut read),
            }
            if let Some(bad) = (0..nv).find(|x| read[*x] && !visible[*x]) {
                return Err(format!("?{} must be a GROUP BY variable or used inside an aggregate", name(bad)));
            }
            visible[*v] = true;
        }
        scope = keys;
    }
    let mut seen = Vec::new();
    for (v, e) in q.items.iter().flatten() {
        if seen.contains(v) && e.is_none() {
            return Err(format!("?{} is in SELECT twice", name(*v)));
        }
        if e.is_some() && (scope[*v] || seen.contains(v)) {
            return Err(format!("?{} in SELECT is already in use", name(*v)));
        }
        seen.push(*v);
    }
    Ok(())
}

/// The functions named by an IRI that there are: the casts of XPath. Any other is refused, with its name.
fn functions(q: &Ast) -> Result<(), String> {
    syntax::walk_query(q, &mut |e| match e {
        Expr::Func(iri, args) => {
            let local = iri.strip_prefix(crate::term::XSD).unwrap_or("");
            if !matches!(local, "string" | "boolean" | "dateTime" | "integer" | "decimal" | "float" | "double") {
                return Err(format!("unknown function <{iri}>"));
            }
            if args.len() != 1 {
                return Err(format!("<{iri}> takes one argument"));
            }
            Ok(())
        }
        _ => Ok(()),
    })
}

/// The same rules for the WHERE of an update, which is a pattern without a SELECT around it.
pub fn check_pattern(pattern: &Node, vars: &[String]) -> Result<(), String> {
    let q = Ast {
        form: Form::Construct, distinct: false, reduced: false, items: None, from: Vec::new(), from_named: Vec::new(),
        pattern: pattern.clone(), group: Vec::new(), having: Vec::new(), order: Vec::new(), limit: None, offset: 0, values: None,
        template: Vec::new(), describe: None, vars: vars.to_vec(), base: String::new(), prefixes: Vec::new(),
    };
    check(&q, vars)?;
    functions(&q)
}

/// The query in the join engine's form; None when it is not made of that engine's shapes alone.
pub fn lower(a: &Ast) -> Result<Option<Query>, String> {
    check(a, &a.vars)?;
    functions(a)?;
    if !matches!(a.form, Form::Select | Form::Ask) || !a.from.is_empty() || !a.from_named.is_empty() || a.values.is_some()
        || !a.having.is_empty() {
        return Ok(None);
    }
    let Some(pattern) = lower_group(&a.pattern, &vec![false; a.vars.len()])? else { return Ok(None) };
    let mut group_by = Vec::new();
    for (e, alias) in &a.group {
        match (e, alias) {
            (Expr::Var(v), None) => group_by.push(*v),
            _ => return Ok(None),
        }
    }
    let hidden = |v: &usize| a.vars[*v].starts_with('.');
    let select = match &a.items {
        // every variable of the pattern that a query can write, in the order of first appearance
        None => Some(syntax::projected(a).into_iter().filter(|v| !hidden(v)).map(Select::Var).collect()),
        Some(items) => {
            let mut out = Vec::new();
            for (v, e) in items {
                match e {
                    None => out.push(Select::Var(*v)),
                    Some(Expr::Agg(g)) if g.name == "COUNT" => match &g.arg {
                        None => out.push(Select::Count(None, g.distinct, *v)),
                        Some(Expr::Var(x)) => out.push(Select::Count(Some(*x), g.distinct, *v)),
                        Some(_) => return Ok(None),
                    },
                    Some(_) => return Ok(None),
                }
            }
            let counting = out.iter().any(|x| matches!(x, Select::Count(..)));
            if counting || !group_by.is_empty() {
                for x in &out {
                    if let Select::Var(v) = x {
                        if !group_by.contains(v) {
                            return Err(format!("?{} must be a GROUP BY variable or used inside an aggregate", a.vars[*v]));
                        }
                    }
                }
            }
            Some(out)
        }
    };
    for (e, _) in &a.order {
        if !plain_expr(e)? {
            return Ok(None);
        }
    }
    let ask = a.form == Form::Ask;
    Ok(Some(Query {
        ask,
        distinct: a.distinct,
        select: if ask { None } else { select },
        pattern,
        group_by,
        order: a.order.clone(),
        limit: a.limit,
        offset: a.offset,
        vars: a.vars.clone(),
    }))
}

pub fn parse(text: &str) -> Result<Plan, String> {
    parse_in(text, &[], &[])
}

/// As `parse`, with the dataset the SPARQL Protocol can name beside the query (default-graph-uri, named-graph-uri).
/// It holds for a query that names no dataset itself; FROM and FROM NAMED in the query go before it.
pub fn parse_in(text: &str, default: &[String], named: &[String]) -> Result<Plan, String> {
    let mut ast = syntax::parse(text)?;
    if ast.from.is_empty() && ast.from_named.is_empty() {
        ast.from = default.to_vec();
        ast.from_named = named.to_vec();
    }
    Ok(match lower(&ast)? {
        Some(q) => Plan::Fast(q),
        None => Plan::Full(Box::new(ast)),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fast(q: &str) -> Query {
        match parse(q).unwrap_or_else(|e| panic!("{q}: {e}")) {
            Plan::Fast(q) => q,
            Plan::Full(_) => panic!("{q}: not in the join engine's form"),
        }
    }

    #[test]
    fn parses_benchmark_shapes() {
        for q in [
            "SELECT (COUNT(*) AS ?n) WHERE { ?s ?p ?o }",
            "SELECT ?p (COUNT(*) AS ?n) WHERE { ?s ?p ?o } GROUP BY ?p",
            "SELECT (COUNT(DISTINCT ?s) AS ?n) WHERE { ?s ?p ?o }",
            "SELECT ?s ?v WHERE { ?s <http://a/p> ?v FILTER(?v > 139) }",
            "SELECT ?s ?l WHERE { ?s <http://a/p> ?l FILTER(REGEX(?l, \"GBBHF\", \"i\")) }",
            "SELECT ?s ?v WHERE { ?s <http://a/p> ?v } ORDER BY DESC(?v) ?s LIMIT 100",
            "SELECT ?s ?o WHERE { ?s <http://a/p> <http://a/x> OPTIONAL { ?s <http://a/q> ?o } }",
            "SELECT ?s WHERE { { ?s <http://a/p> <http://a/x> } UNION { ?s <http://a/q> <http://a/y> } }",
            "SELECT * WHERE { ?s a <http://a/C> ; <http://a/p> 5, 6 . }",
            "ASK {}",
        ] {
            fast(q);
        }
        let q = fast("SELECT ?s WHERE { ?s <http://a/p> ?v FILTER(?v < 5) } LIMIT 3");
        assert_eq!(q.limit, Some(3));
        assert!(matches!(q.pattern[1], Element::Filter(Expr::Cmp(_, Op::Lt, _))));
    }

    #[test]
    fn the_rest_goes_to_the_general_evaluator() {
        for q in [
            "SELECT ?s WHERE { GRAPH ?g { ?s ?p ?o } }",
            "SELECT ?s WHERE { ?s ?p ?o BIND(1 AS ?x) }",
            "SELECT (SUM(?o) AS ?t) WHERE { ?s ?p ?o }",
            "SELECT ?s FROM <http://a/g> WHERE { ?s ?p ?o }",
            "SELECT ?s WHERE { ?s ?p ?o FILTER NOT EXISTS { ?s ?p 1 } }",
        ] {
            assert!(matches!(parse(q), Ok(Plan::Full(_))), "{q}");
        }
        assert!(parse("SELECT ?s ?s WHERE { ?s ?p ?o }").is_err());
        assert!(parse("SELECT ?s WHERE { ?s ?p ?o FILTER(COUNT(?o) > 1) }").is_err());
        assert!(matches!(parse("SELECT ?p WHERE { ?s ?p ?o } GROUP BY ?p ORDER BY DESC(COUNT(*))"), Ok(Plan::Full(_))));
    }
}
