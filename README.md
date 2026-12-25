# TriGraph

TriGraph is a store for RDF knowledge graphs. It reads N-Triples, N-Quads, Turtle, TriG and RDF/XML (also `.owl`
and gzip files), keeps named graphs, and answers SPARQL 1.1 queries and updates. The engine is written in Rust and
used from Python, from the command line, or over HTTP as a SPARQL endpoint.

## Why I built TriGraph

I wanted an open-source triple store with speed and good inference, and I asked someone more experienced whether it
could be built. Their doubt was fair: the field was mature, and I was new to it. I am not an expert, and I am still
learning. I built it anyway, in my own time beside a full-time job, with no team and no funding. Three months
later, TriGraph had the shortest time of ten stores on 62 of 85 queries of a public benchmark, timed by a harness I
did not write.

I don't chase perfection, because it has no end. When a question catches me, I start digging at once. Not
everything is there yet: inference is still to come. So judge TriGraph by what is measured and by its listed
limitations, not by who made it. If you find a fault or have a suggestion, tell me: every comment is welcome. As I
see it, a curious mind, the will to do something, a laptop, an internet connection and a small AI subscription are
enough today. The only thing left to stop you is you.

## Install

TriGraph needs Python 3.9 or newer.

**Step 1. Only if you are not on a Mac with Apple silicon and Python 3.14:** install Rust first, once.

```bash
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh
```

On Windows, use the installer from rustup.rs instead.

**Step 2. Install TriGraph:**

```bash
pip install trigraph
```

On many Macs and Linux machines the command is `pip3 install trigraph`. There, write `python3` in place of `python`
in the examples below.

On a Mac with Apple silicon and Python 3.14 a ready package installs in seconds. Everywhere else `pip` builds
TriGraph on your computer by itself, which takes a minute or two and needs the Rust of step 1.

**For developers.** To build from the code of this repository, with Rust installed (step 1):

```bash
python3 -m venv .venv
.venv/bin/pip install maturin
.venv/bin/maturin develop --release
```

## A first knowledge graph

The package carries a small part of the Gene Ontology to try it on (13,805 statements):

```bash
python -m trigraph example build go-glyco go-db
python -m trigraph query go-db "SELECT (COUNT(*) AS ?n) WHERE { ?s ?p ?o }"
```

```python
import trigraph
from trigraph import examples

examples.build("go-glyco", "go-db")
db = trigraph.open("go-db")
print(db.sparql("SELECT ?s ?p ?o WHERE { ?s ?p ?o } LIMIT 5"))
```

## Your own data

```bash
python -m trigraph build data.ttl DB                               # one file
python -m trigraph build go.owl doid.owl extra.ttl.gz DB           # several files, of different formats
python -m trigraph build dumps/ DB --graph http://example.org/g    # a folder, into a named graph
python -m trigraph query DB "SELECT ?s WHERE { ?s ?p ?o } LIMIT 10" --format tsv
python -m trigraph update DB more.ttl                              # add a file
python -m trigraph update DB --sparql 'DELETE WHERE { GRAPH <http://example.org/g> { ?s ?p ?o } }'
python -m trigraph dump DB all.nq                                  # write everything out
python -m trigraph serve DB --port 8772                            # a SPARQL endpoint
```

```python
trigraph.build(["a.ttl", "b.nt", "c.owl"], "DB")
db = trigraph.open("DB")
db.sparql(query, format="csv")                  # rows as json, xml, csv or tsv
db.sparql(query, format="turtle")               # triples as ntriples, turtle, rdfxml or jsonld
trigraph.update("DB", "more.ttl", graph="http://example.org/new")
trigraph.sparql_update("DB", "INSERT DATA { <http://example.org/a> <http://example.org/p> 1 }")
trigraph.serve("DB", port=8772)
```

## What is there

| Area | What TriGraph does |
|---|---|
| Input | N-Triples, N-Quads, Turtle, TriG, RDF/XML and `.owl` files, plain or gzip; several files or a folder into one database; named graphs |
| Queries | SPARQL 1.1 Query: SELECT, ASK, CONSTRUCT and DESCRIBE, with paths, aggregates, subqueries and named graphs |
| Changes | Files added, graphs taken out or replaced, and SPARQL 1.1 Update |
| Output | Rows as JSON, XML, CSV or TSV; triples as N-Triples, Turtle, RDF/XML or JSON-LD; a dump as N-Quads or TriG |
| Endpoint | The SPARQL 1.1 Protocol at `/sparql` and `/update`, the Graph Store Protocol at `/data`, keys for reading and changing, a request log, limits for each client, HTTPS through a proxy |
| Limits for a query | A time limit, a memory limit and a number of cores |

[`GUIDE.md`](https://github.com/rajat-kumar-mondal/trigraph/blob/main/GUIDE.md) in the source has every command and option.

## How it works

The design of the storage is my own. Three ideas carry it:

1. **Four registries, one for each role.** A term is registered as a graph, a subject, a predicate or an object,
   once in each role it has. The number of different subjects is then the length of the subject registry, and
   nothing is scanned to count it.
2. **The registry order is the order of everything.** Each registry is kept sorted, and a term's ID is its rank
   there. Lists and tables are in that one order, so a join reads forward through them.
3. **The ID says what the term is.** Its first part is the datatype, and numbers are sorted by value. A number
   filter or an ORDER BY is then a search in the registry and a read of one stretch.

The statements are stored as IDs only, in four tables and a graph table, each reached through a registry entry.
A small table links the IDs of a term that has two roles, for joins that carry a value from one role to the
other. The image shows the design on five statements in two named graphs; select it for the full size.
[`docs/trigraph-design.md`](https://github.com/rajat-kumar-mondal/trigraph/blob/main/docs/trigraph-design.md) in the source has the whole design in words.

<a href="https://github.com/rajat-kumar-mondal/trigraph/blob/main/docs/trigraph-design.svg"><img src="https://raw.githubusercontent.com/rajat-kumar-mondal/trigraph/main/docs/trigraph-design.svg" width="640"
alt="The TriGraph storage design on five statements: registries, IDs, lists, tables and the cross table"></a>

## No cache, by design

TriGraph keeps no cache of its own: none of answers, none of parts of answers, and no buffer of pages. A query
that is asked again is worked out again from the files of the database. Many stores keep such caches; leaving
them out is a principle of this design, not something still to be built.

- Memory is left to the operating system, which holds the parts of the files that were read, as it does for
  every program.
- An answer is never out of date, and there is nothing to empty after a change.
- The cost: an answer is never taken from an earlier one, so asking the same query again saves no work.

## Measured against other stores

Ten stores answered the same 85 queries on the same data, timed by IGUANA 4.1.1, a public benchmark runner that
this project did not write (Conrads and others, ISWC 2017; [github.com/dice-group/IGUANA](https://github.com/dice-group/IGUANA)).

| Store | Version | Right answers of 85 | Shortest time on | Within 1.5 times of the shortest | Median time, ms | Query mixes per hour | Queries per second, average |
|---|---|---|---|---|---|---|---|
| TriGraph | 0.2.31 | 85 | 62 | 79 | 0.62 | 27,700 | 1,466 |
| MillenniumDB | 1.0.0 | 85 | 14 | 43 | 1.09 | 17,985 | 998 |
| Virtuoso | 7.2.17 | 85 | 5 | 17 | 2.72 | 1,589 | 530 |
| Fluree | 4.2.7 | 83 | 4 | 12 | 3.34 | 2,500 | 448 |
| qEndpoint | 2.5.4 | 85 | 0 | 0 | 3.37 | 2,836 | 286 |
| QLever | 0.6.0 | 85 | 0 | 1 | 9.65 | 3,923 | 119 |
| Jena | 6.2.0 | 85 | 0 | 0 | 12.9 | 408 | 107 |
| RDF4J | 6.1.0 | 85 | 0 | 0 | 15.6 | 388 | 76 |
| Blazegraph | 2.1.6 RC | 85 | 0 | 0 | 20.5 | 777 | 48 |
| Oxigraph | 0.5.13 | 85 | 0 | 0 | 29.7 | 123 | 59 |

The query mixes per hour and the average queries per second are IGUANA's own figures, each the middle of the
three sessions; higher is better. A query mix is the 85 queries asked once each. The median time and the two
counts of shortest times are worked out by this project from IGUANA's times.

| Part of the run | How it was |
|---|---|
| Benchmark | The Wikidata Graph Pattern Benchmark (Hogan, Riveros, Rojas, Soto, ISWC 2019): 81,469,120 triples of Wikidata. The 85 queries are the eleventh to fifteenth of each of its 17 join shapes. |
| Timing | One client. Each query is asked once in a pass, in a shuffled order; one pass is not recorded, ten are. A query's time is the middle of its ten, and then the middle over three sessions. Every store runs with all cores and with its defaults, with two exceptions: stores that have a memory setting were given 16 GB, and QLever's result cache was switched off. No run reached the limit of 30 seconds. |
| Machine and day | Mac Studio, M2 Max, 12 cores, 64 GB, macOS 15.2; 2026-12-15. |
| With one thread for each store | One session: TriGraph has the shortest time on 64 queries (median 0.60 ms), MillenniumDB on 14 (1.01 ms). |

**Where TriGraph does not have the shortest time.** On 23 of the 85 queries another store is faster: MillenniumDB on 14,
Virtuoso on 5, Fluree on 4. On 12 of them it is faster by 1.25 times or more, and at the worst by 3.8 times.

**What this does not show.**

- It is one benchmark on one machine. Every query is a join of 2 to 4 triple patterns that ends in LIMIT 1000;
  nothing else of SPARQL is measured, and most answers are small.
- The stores were set up, each with its defaults, and the run was made by this project. Nobody from the other
  projects has looked at their setups, and newer versions of them may exist.
- These 85 queries were not known while TriGraph was built, but the benchmark's 17 join shapes were. Two earlier
  runs, with other queries of this benchmark on the same data, were made while TriGraph was built, and what the
  first one showed was used to make the engine faster.
- IGUANA does not look at answers. Right and wrong come from a check by this project: Fluree gave no row on two
  queries where the nine others gave one. IGUANA's figures count those two as answered.
- The machine was in use during the run. That falls on every store alike, and the order of the stores is
  shuffled in each session.
- Each query is asked eleven times. TriGraph works it out each time, and QLever's result cache was off. What the
  caches of the other stores gave them was not measured.
- The benchmark ran on this version's engine. After the run, the licence lines, the texts, a few error messages
  and the `example` command with its data were added. Nothing that answers a query was changed.
- Loading time, size on disk and memory are not shown: IGUANA does not measure them.

The scripts of the run and IGUANA's result files are at
[github.com/rajat-kumar-mondal/trigraph-benchmark](https://github.com/rajat-kumar-mondal/trigraph-benchmark). One script
there works this table out again.

## Limitations

| Area | What TriGraph does not do, or does at a cost |
|---|---|
| Reasoning | There is no inference. An `.owl` file is read and stored, but its rules (subclass, inverse, same as) add no statements. A query can follow a class tree itself, with `rdfs:subClassOf*`. |
| Queries to other endpoints | SERVICE is refused. |
| Changes | Every change is one pass over the whole database, for one statement as for a million. It is not made for data that changes many times a minute. |
| A crash during a change | What a power cut leaves behind is not worked out. The old database is replaced only when the new one is whole. |
| Large queries outside plain joins | Queries with GRAPH, BIND, VALUES, MINUS, EXISTS, subqueries, property paths, or aggregates other than counts work on one core and hold their rows. A large one can reach the memory limit. |
| Property paths | A path with `*` or `+` whose start comes from another pattern can take long on large data. |
| Input | Not read: JSON-LD, RDF 1.2 (triple terms), OWL/XML, OBO, and files packed with bzip2, xz or zip. A file with a syntax error stops a build. |
| Unusual values | A malformed `xsd:date` with a non-ASCII character among its first ten can stop a build. Where the data holds a whole number of more than 38 digits, whole numbers may be sorted wrongly. |
| Size | Tried up to 288 million statements, on a machine with 64 GB. The memory of a build grows with the number of different terms, about 100 bytes for each. |
| The endpoint | It speaks plain HTTP; HTTPS needs a proxy in front. Each request is one connection. |
| An endpoint open to strangers | One query nested about a thousand levels deep ends the server. With `--keys`, and without `--public-read`, a request without a key is refused before its query is read. |
| The files of a database | Their format may change with a version. A database may then have to be built again from its sources. |
| Systems | Tried on macOS with Apple silicon only. Linux and Windows are untried. |
| Maturity | This is the first public version. It has not been used by others yet, so some faults are expected. |

[`GUIDE.md`](https://github.com/rajat-kumar-mondal/trigraph/blob/main/GUIDE.md) has more on each.

## In the source

| Folder or file | What it holds |
|---|---|
| `src/` | The engine, in Rust. |
| `python/trigraph/` | The Python package `trigraph` and its command line, with the example data. |
| `tests/` | Checks that run from the source alone (see `tests/README.md`). |
| `docs/` | The design of the storage, and how a database is changed without building it again. |
| [`GUIDE.md`](https://github.com/rajat-kumar-mondal/trigraph/blob/main/GUIDE.md) | How to use it: build, query, change, write out, serve, and what is not there. |

## Use of AI

The design of the storage is my own: the registries, the IDs, the tables and the principles named above. I
worked it out on paper first, before any AI assistant was used. I directed the work and decided what was built.

The code was written at my direction with an AI assistant, Claude by Anthropic, used through Claude Code. The
models were Claude Fable 5.2, Claude Opus 5.5 and Claude Sonnet 5.5, in November and December 2026.
This holds for the Rust engine, the Python package, the checks, and the text of this page, of `GUIDE.md` and of
the notes in `docs/`.

At my direction, the assistant also set up the stores of the benchmark above and ran it. The times were taken
by IGUANA, and I checked the setup and the results myself.

No AI runs inside TriGraph: the engine uses no language model and sends no data anywhere.

## How to cite

If you use TriGraph in your work, please cite it:

> Mondal, Rajat Kumar (2026). TriGraph: an RDF quad store with a Rust core and a Python package. Version 0.2.31. Zenodo.
> https://doi.org/10.5281/zenodo.25634832

```bibtex
@software{mondal_trigraph_2026,
  author  = {Mondal, Rajat Kumar},
  title   = {TriGraph: an RDF quad store with a Rust core and a Python package},
  year    = {2026},
  version = {0.2.31},
  doi     = {10.5281/zenodo.25634832},
  url     = {https://github.com/rajat-kumar-mondal/trigraph}
}
```

`CITATION.cff` holds the same details in the form that reference managers read.

## Author and licence

Rajat Kumar Mondal (rajatmondal925@gmail.com). Copyright (c) 2026 Rajat Kumar Mondal.

TriGraph is free software under the GNU Affero General Public License, version 3 or later ([`LICENSE`](https://github.com/rajat-kumar-mondal/trigraph/blob/main/LICENSE)), with no
warranty. [`NOTICE`](https://github.com/rajat-kumar-mondal/trigraph/blob/main/NOTICE) names the libraries a built package holds and the sources of the example data.

---

Built with 💙 and overthinking.

Inspired by intuition and simplicity.

Drinking rooibos tea, with roasted nuts and seeds, while building in the evenings.
