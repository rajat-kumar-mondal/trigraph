<!-- Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later -->
# TriGraph: the design of the storage

I designed this storage on paper between mid September and mid October 2026. This note describes the design as
the engine implements it. It is meant for any RDF data: nothing in it is fitted to one dataset.

Rajat Kumar Mondal

The image shows the whole design on five statements: [trigraph-design.svg](trigraph-design.svg).

![The design on five statements](trigraph-design.svg)

## 1. The idea

Many stores give every term one number and keep the triples in several sorted copies. TriGraph does three things
in another way:

1. **Four registries, one for each role.** A term is registered as a graph, a subject, a predicate or an object,
   once in each role it has. So the number of different subjects is the length of the subject registry, and
   nothing is scanned to count it.
2. **The registry order is the order of everything.** Each registry is kept sorted, and a term's ID is its rank
   there. Lists of IDs and tables are then in one order, and a join reads forward through them.
3. **The ID says what the term is.** Its first part is the datatype. Numbers are sorted by value, so a number
   filter or an ORDER BY is a search in the registry and a read of the stretch after it.

## 2. The example

Five statements in two named graphs. It is the example `design` of the package
(`python -m trigraph example build design DB`).

```
<http://example.org/city/Tokyo>    <http://example.org/prop/capital_of> <http://example.org/country/Japan>  <http://example.org/graph/g1> .
<http://example.org/city/Tokyo>    <http://example.org/prop/population> "13960000"^^xsd:integer        <http://example.org/graph/g1> .
<http://example.org/city/Osaka>    <http://example.org/prop/population> "2750000"^^xsd:integer         <http://example.org/graph/g1> .
<http://example.org/country/Japan> <http://example.org/prop/capital>    <http://example.org/city/Tokyo>     <http://example.org/graph/g2> .
<http://example.org/city/Kyoto>    <http://example.org/prop/population> "1460000"^^xsd:integer         <http://example.org/graph/g2> .
```

## 3. Datatypes and prefixes

Two small registries are made before any term is registered.

| Registry | Holds | In the example |
|---|---|---|
| Datatype | Every kind of term, numbered: IRI, `xsd:integer`, `xsd:float`, `xsd:string`, `xsd:date`, blank node, then every other datatype as it is met. Each language tag is an entry of its own (`@en`). | 1 IRI, 2 `xsd:integer`, and four more that the example does not use |
| Prefix | Every beginning that many IRIs share, numbered in the order first met. 0 means none. | 1 `http://example.org/city/`, 2 `http://example.org/prop/`, 3 `http://example.org/country/`, 4 `http://example.org/graph/` |

The prefixes are found on a sample of the data (the first 200,000 statements) by `autogrouper`, which needs no
list of namespaces. An IRI that fits no prefix is stored whole.

**A term is stored as what its datatype and prefix do not already say.** Tokyo is datatype 1, prefix 1 and the
text `Tokyo`. The integer is datatype 2 and the text `13960000`. No brackets, no quotes and no datatype IRI are
stored with a term.

| Rule | What it does |
|---|---|
| Plain strings | `"abc"` and `"abc"^^xsd:string` are one term. |
| Language tags | Kept in lower case. |
| A value its datatype does not allow (`"xyz"^^xsd:integer`) | Is kept as written, in a datatype entry of its own (`invalid:` and the datatype), sorted as text. It never stands among the numbers. |
| Blank nodes | Belong to their file. From the second file on, a label gets the number of its file in front, so nodes of two files never meet. |

## 4. Four registries

| Registry | Holds |
|---|---|
| Graph | Every named graph |
| Subject | Every term used as a subject |
| Predicate | Every term used as a predicate |
| Object | Every term used as an object |

Each registry is divided by datatype, and each part is sorted by its own rule: IRIs by their full text, numbers
by value, other values as text. A term's place among the terms of its datatype is its rank.

**An ID is the datatype and the rank.** The prefix is found in the registry, beside the entry, so tables do not
repeat it. How many bits each part takes is chosen for each database from the sizes of its registries.

The registries of the example, each in its sorted order:

| Registry | Rank: term | List |
|---|---|---|
| Graph | 1: g1, 2: g2 | g1 `[1(3)]`, g2 `[2(2)]` |
| Subject | 1: Kyoto, 2: Osaka, 3: Tokyo, 4: Japan | Kyoto `[2(1)]`, Osaka `[1(1)]`, Tokyo `[1(2)]`, Japan `[2(1)]` |
| Predicate | 1: capital, 2: capital_of, 3: population | capital `[2(1)]`, capital_of `[1(1)]`, population `[1(2), 2(1)]` |
| Object, IRIs | 1: Tokyo, 2: Japan | Tokyo `[2(1)]`, Japan `[1(1)]` |
| Object, integers | 1: 1460000, 2: 2750000, 3: 13960000 | `[2(1)]`, `[1(1)]`, `[1(1)]` |

Japan comes after the cities because IRIs are sorted by their full text, and `country/` follows `city/`. The
integers are in the order of their values, not of their text.

An entry has these columns:

| Column | What it holds |
|---|---|
| Data | The text of the term without its prefix |
| Prefix | The number of its prefix |
| List | The graphs the term is used in, in this role, each with its number of statements there: `[graph(count)]`. Without named graphs only the count. |
| Roles | Four bits that say which other roles the term has |
| Number | The number the term got when it was first read |

What the List gives: the statements of a predicate (the sum of its counts), the statements of a predicate in one
graph (one entry), the graphs to look into for a term, and sizes for the query planner.

The Data of subjects, predicates and graphs is stored in blocks of four, each entry as the bytes it shares with
the one before and the rest. Objects are stored whole: they are mostly literals, which share little and are read
most.

## 5. The tables

The statements are stored as IDs only. The tables hold the union of all graphs, each triple once, and each is
reached through a registry entry, so the entry's own ID is not stored again.

| Table | Reached from | Holds | In the example |
|---|---|---|---|
| 1 | a predicate | its subjects, in rising order | population: Kyoto, Osaka, Tokyo |
| 2 | a subject | its predicates, and the objects of each | Tokyo: capital_of Japan; population 13960000 |
| 3 | a predicate | its objects in value order, and the subjects of each | population: 1460000 Kyoto; 2750000 Osaka; 13960000 Tokyo |
| 4 | an object | its predicates, each with the place of that predicate and object in table 3 | Japan: capital_of |
| Graph table | a graph | its subjects and predicates, and the objects of each | g2: Japan capital Tokyo; Kyoto population 1460000 |

A query without GRAPH or FROM does not read the graph table. Data in named graphs is then as fast as data
without them.

Which table answers what:

| Pattern | How |
|---|---|
| `<s> p ?o` | Table 2, from the entry of s |
| `<s> ?p ?o` | Table 2: the predicates of s lie together |
| `?s p ?o` | Table 3, or table 1 and then table 2 |
| `?s p <o>` | Table 4 gives the place in table 3; the subjects are read there |
| `?s ?p <o>` | Table 4: the predicates of o, then table 3 for each |
| `FILTER(?v > c)`, `ORDER BY ?v LIMIT k` | Table 3: the objects of a predicate are in value order, so a search and a read of one stretch |
| Different subjects, predicates or objects of the whole database | The length of a registry |
| Different subjects of a predicate | The length of its list in table 1 |
| Statements of a term | The sum of its List |

## 6. A term in more than one role

Japan is an object in the first statement and a subject in the fourth. Its two IDs differ, because each registry
has its own ranks. The cross table links them: for each pair of roles that share terms, one file gives the ID in
the other role.

| Term | As a subject | As an object |
|---|---|---|
| Tokyo | IRI, rank 3 | IRI, rank 1 |
| Japan | IRI, rank 4 | IRI, rank 2 |

- A join that carries a value from one role to another (`?city capital_of ?c . ?c capital ?x`) goes through it.
- It is also a filter: an object that is not in the cross table can never be a subject, so it is passed over at
  once.
- The four registries keep their own dense ranks, so a table is reached by adding, without a search.

## 7. Joins

- **Forward reading.** A term has the same rank order in every role. So the objects of one predicate (table 3)
  and the subjects of another (table 1) can be read forward together, and a join "the object of p is the subject
  of q" looks nothing up for the objects that q does not have.
- **A star** (`?s p1 ?a . ?s p2 ?b`) joins the subject lists of the two predicates in table 1.
- **Counts for the planner.** For every pair of predicates that share a term (the subjects of both, the objects
  of both, or the subject of one with the object of the other) the build writes the exact size of their join, and
  for each of the two how many of its triples have a partner. The planner expects rows from these counts, not
  from averages.

## 8. Text

A trigram index serves CONTAINS, STRSTARTS, STRENDS and the plain stretches of REGEX: each string is cut into
pieces of three letters, and each piece has the sorted list of the strings that hold it. A search joins the lists
of its pieces and then tests only the strings that are left.

## 9. On disk

A database is a folder of plain files:

| Files | What |
|---|---|
| `datatypes.txt`, `prefixes.txt`, `meta.json` | The two small registries; the counts and the width of IDs |
| `graph.*`, `subject.*`, `predicate.*`, `object.*` | The four registries, a file for each column |
| `table1.*` to `table4.*`, `tableg.*` | The tables and the graph table |
| `cross.*` | The links between roles, a file for each pair of roles that share terms |
| `pairs.ss`, `pairs.oo`, `pairs.so` | The counts for the planner |
| `text.*` | The text index |

The files are read in place through memory mapping. Opening a database loads nothing, and the system keeps in
memory the parts that are read.

## 10. Building

1. A sample is read and the prefixes are found.
2. The files are read, and each term is registered in its role.
3. Each registry is sorted, in pieces on disk, and written while the pieces are merged.
4. The triples are sorted in pieces on disk, and the tables are written as they are merged.
5. The pair counts are read off the finished tables.

While building, the text of the terms is on disk. The memory of a build grows with the number of different terms,
about 100 bytes for each, not with the number of statements.

## 11. Changing

The files are sorted, so a statement is not changed in place. A change is made by merging: the database and a
small database built from what is added are read forward together, and the new database is written forward.
This is possible because a term's ID is its rank: when terms come or go, the old ranks shift but keep their
order, and a sorted table stays sorted. The steps are in [trigraph-merge.md](trigraph-merge.md).

A change is one pass over the database, whatever its size. A change that costs only what is changed would need
the database kept in pieces; that is not built.

## 12. What the design costs

- **A term used in two roles is stored in both registries.** In data where most objects are also subjects the
  registries and the cross table grow.
- **A value passes through the cross table when it changes its role in a join.**
- **Sorted files make single changes dear** (part 11).
- **Many small datatypes make many small parts.** Each language tag and each unusual datatype has a part of its
  own in the object registry.
- **The IDs of a database belong to it.** They change when it is changed, so nothing outside may keep them.

---

Copyright (c) 2026 Rajat Kumar Mondal. Part of TriGraph, free software under the GNU Affero General Public License, version 3 or later.
