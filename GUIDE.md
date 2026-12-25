<!-- Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later -->
# TriGraph: user guide

TriGraph stores RDF statements in a database folder and answers SPARQL 1.1 over it. This guide says how to build
a database, query it, change it, write it out and serve it over HTTP, and what is not there.

| Part | What it covers |
|---|---|
| 1. Install | From source, with Rust |
| 2. A first database | The example data of the package |
| 3. Build | Files, formats, named graphs, errors |
| 4. Query | Python, the command line, answer formats, limits |
| 5. Change | Files in and out, SPARQL 1.1 Update |
| 6. Write out | `dump` |
| 7. The endpoint | `/sparql`, `/update`, `/data`, keys, log, limits, HTTPS |
| 8. Example data | What comes with the package, what is fetched |
| 9. How the data is stored | A short account of the design |
| 10. What is not there | Known limits |
| 11. How it is checked | The test suites |

## 1. Install

Python 3.9 or newer and a Rust compiler are needed. The package needs `autogrouper` 0.2.8 or newer, which `pip`
fetches.

```bash
python3 -m venv .venv
.venv/bin/pip install maturin
.venv/bin/maturin develop --release
```

The engine was built and tried on macOS with Apple silicon only. The source has the lines Linux needs; they have
not been compiled there yet. Windows is untried.

The commands below are written as `python -m trigraph ...`; with the steps above that is
`.venv/bin/python -m trigraph ...`.

## 2. A first database

```bash
python -m trigraph example build go-glyco go-db
python -m trigraph query go-db "SELECT (COUNT(*) AS ?n) WHERE { ?s ?p ?o }"
```

The first line builds the glycobiology part of the Gene Ontology into the folder `go-db` (13,805 statements). The
second counts them. In Python:

```python
import trigraph
from trigraph import examples

examples.build("go-glyco", "go-db")
db = trigraph.open("go-db")
print(db.sparql("SELECT ?s ?p ?o WHERE { ?s ?p ?o } LIMIT 5"))
```

Three questions to ask it, each with these two lines in front:

```
PREFIX rdfs: <http://www.w3.org/2000/01/rdf-schema#>
PREFIX obo: <http://purl.obolibrary.org/obo/>
```

```
SELECT ?t ?name WHERE { ?t rdfs:subClassOf+ obo:GO_0016757 ; rdfs:label ?name } ORDER BY ?name
SELECT ?name WHERE { obo:GO_0006493 rdfs:subClassOf+ ?p . ?p rdfs:label ?name }
SELECT ?t ?d WHERE { ?t obo:IAO_0000115 ?d FILTER(CONTAINS(LCASE(?d), "glycan")) }
```

They list the 434 kinds of glycosyltransferase activity, the 12 terms above protein O-linked glycosylation, and
the 65 terms whose definition names a glycan.

## 3. Build

A database is a folder. `build` makes it from source files.

```bash
python -m trigraph build data.ttl DB
python -m trigraph build go.owl doid.owl extra.ttl.gz DB
python -m trigraph build dumps/reactome DB --graph http://example.org/reactome
python -m trigraph check dumps/
```

```python
trigraph.build("data.ttl", "DB")
trigraph.build(["a.ttl", "b.nt", "c.owl"], "DB")
trigraph.build("dumps/go", "DB", graph="http://purl.obolibrary.org/obo/go.owl")
trigraph.build([("dumps/go", "http://purl.obolibrary.org/obo/go.owl"),          # (path, graph)
                {"path": "more.trig", "base": "https://example.org/"}], "DB")
trigraph.check("dumps/")
```

### What can be read

| Format | Seen by |
|---|---|
| N-Triples, N-Quads | Any file name not listed below; read a line at a time |
| Turtle | `.ttl`, `.turtle`, `.n3` (what Notation3 has beyond Turtle is refused) |
| TriG | `.trig` |
| RDF/XML | `.rdf`, `.owl`, `.xml`. These files are looked into, because the ending does not say what is inside. RDF/XML and Turtle are read. OWL/XML, OWL functional syntax, Manchester syntax and OBO are refused by name. |
| gzip | A file whose first bytes say gzip is unpacked while it is read, in every format above. `data.ttl.gz` is Turtle. |

`--format` (`format=`) names the format outright: `nt`, `nq`, `ttl`, `trig`, `rdfxml` or `owl`.

All readers are part of the engine. A file is read in pieces, so it may be larger than memory.

Not read: JSON-LD, RDF 1.2 (triple terms), bzip2, xz, zstd and zip files, XML in UTF-16.

### Sources and named graphs

| Setting | What it does |
|---|---|
| The sources | A file; a folder, which stands for every source file below it in the order of their paths; or several of these. The files may be of different formats. |
| `--graph IRI` (`graph=`) | The named graph for the statements that name none. Without it they go to the default graph. In Python each entry of the list can have a graph of its own. The graphs of a TriG or N-Quads file are kept. |
| Notes beside files | A file `NAME.graph` holds the graph of the file `NAME`, and `global.graph` the graph of every file in its folder, as Virtuoso's bulk loader reads them. `--no-graph-files` (`graph_files=False`) leaves them unread. |
| Relative IRIs | Resolved against `@base` or `xml:base`; before that against `--base` (`base=`); without that against the address of the file. |
| Blank nodes | Belong to their file: `_:b1` of two files are two nodes. From the second file on, a label gets the number of its file in front (`f2.b1`). |
| Values | Kept as they are written: `+5` stays `"+5"^^xsd:integer`. Language tags are kept in lower case. |

### Errors and warnings

| Case | What happens |
|---|---|
| A syntax error in Turtle, TriG or RDF/XML | Ends the build with the file, the line, the column and what was expected. Nothing is left in the database folder. |
| A line of N-Triples or N-Quads that cannot be read | Is left out and listed in the answer. |
| An IRI with a character the standard does not allow | Is kept as written and reported under `warnings`. Real files have such IRIs. `--strict` (`strict=True`) refuses the file. |
| A damaged gzip file | Is refused. The check sum and the length of each member are compared with what came out. |
| XML entities | Only those the file declares itself. Nothing outside the file is fetched, and the text entities give is bounded. |
| `check` | Reads every file to its end without building, and says for each its format, its statements, its warnings, and whether a build would stop at it. It ends with status 1 when a file would stop a build. |

`build` answers with the counts of the database and, for each file, its path, format, graph, statements, rejected
lines, warnings and seconds.

**OWL means storage, not reasoning.** The statements of an ontology are stored as they are written. A query for
the members of a class finds the members of its subclasses only when it asks for them, for example with
`rdfs:subClassOf*`.

## 4. Query

```python
db = trigraph.open("DB")
db.sparql(query)                                   # SELECT, ASK: SPARQL JSON; CONSTRUCT, DESCRIBE: N-Triples
db.sparql(query, format="csv")                     # rows as json, xml, csv or tsv
db.sparql(query, format="turtle")                  # triples as ntriples, turtle, rdfxml or jsonld
db.sparql(query, timeout=30, max_memory_mb=2048)
db.sparql(query, default_graphs=[...], named_graphs=[...])    # the dataset of a query without FROM
```

```bash
python -m trigraph query DB "SELECT ?s WHERE { ?s ?p ?o } LIMIT 10" --format tsv
python -m trigraph query DB "DESCRIBE <http://example.org/a>" --format jsonld
```

| Topic | How it works |
|---|---|
| The language | SPARQL 1.1 Query: SELECT, ASK, CONSTRUCT, DESCRIBE, with OPTIONAL, UNION, MINUS, FILTER, BIND, VALUES, EXISTS, subqueries, property paths, aggregates, GROUP BY, HAVING, ORDER BY, LIMIT and OFFSET, GRAPH, FROM and FROM NAMED, and the functions of section 17.4 of the recommendation. SERVICE is refused. |
| A triple pattern without GRAPH | Is looked for in every graph together, unless FROM, `default_graphs` or the protocol's `default-graph-uri` name the graphs. |
| One `format` for both kinds of answer | A format for rows leaves triples as N-Triples; a format for triples leaves rows as JSON. |
| Time | `timeout` (`--timeout`) stops a query after that many seconds. Without it there is no time limit. |
| Memory | A query that is given no limit gets a quarter of the machine's memory, and is stopped with a message when it holds more. `max_memory_mb=N` (`--max-memory-mb`) sets another limit, 0 none. `TRIGRAPH_MAX_MEMORY_MB` sets the default of a process. |
| Cores | A query with much work takes helper threads; a small one starts none. The answer is the same on any number of threads. `trigraph.set_threads(n)`, `--threads N` or `TRIGRAPH_THREADS` set the number; the default is all cores. |
| No answer cache | Every query is worked out from the files of the database. |
| What a format cannot say | Is an error, never a silent change. RDF/XML cannot name a predicate whose IRI does not end in a name; Turtle, JSON-LD and N-Triples write such data. |

Turtle answers use the query's own prefixes and the well-known ones (`rdf`, `rdfs`, `xsd`, `owl`, `skos`, `foaf`
and others), and `ns1`, `ns2` for the rest. JSON-LD is the expanded form: full IRIs, no context, and a value keeps
its text.

## 5. Change

A database that exists is changed in two ways: by files, or by a SPARQL 1.1 Update request.

### By files

```bash
python -m trigraph update DB more.ttl
python -m trigraph update DB dumps/go --graph http://purl.obolibrary.org/obo/go.owl --replace
python -m trigraph update DB --remove-graph http://example.org/old
```

```python
trigraph.update("DB", ["a.ttl", "b.nt.gz"], graph="http://example.org/new")
trigraph.update("DB", ("dumps/go", "http://purl.obolibrary.org/obo/go.owl"), replace=True)
trigraph.update("DB", remove_graphs=["http://example.org/old", "default"])
trigraph.update("DB", "more.ttl", out="DB2")
```

| Change | How it is asked for |
|---|---|
| Add files | The sources are given as to `build`. |
| Take graphs out | `--remove-graph IRI` (`remove_graphs=`), as often as wanted; `default` is the default graph. |
| Files in the place of a graph | `--replace` (`replace=True`) empties the graphs the added files go into first. |
| `--out NEWDB` (`out=`) | Writes the changed database to another folder and leaves the old one as it is. |
| The answer | What `build` gives, and `kept`, `removed`, `removed_graphs`, `missing_graphs`. |

### By SPARQL 1.1 Update

```bash
python -m trigraph update DB --sparql 'INSERT DATA { GRAPH <http://example.org/g> { <http://example.org/a> <http://example.org/p> 1 } }'
python -m trigraph update DB --sparql-file request.ru
```

```python
trigraph.sparql_update("DB", "DELETE WHERE { GRAPH <http://example.org/g> { ?s <http://example.org/p> ?o } }")
```

| Operation | What it does |
|---|---|
| `INSERT DATA`, `DELETE DATA` | Statements written out in the request, with `GRAPH` for a named graph. |
| `DELETE ... INSERT ... WHERE`, `DELETE WHERE` | With `WITH`, `USING` and `USING NAMED`. WHERE is everything a query can be. |
| `CLEAR`, `DROP` | `GRAPH <iri>`, `DEFAULT`, `NAMED`, `ALL`. Both do the same: a graph is there as long as it holds a statement. |
| `CREATE` | Does nothing, for the same reason. Without `SILENT` it is refused for a graph that is there. |
| `COPY`, `MOVE`, `ADD` | Between named graphs and `DEFAULT`. |
| `LOAD <file:///folder/name.ttl> INTO GRAPH <iri>` | A file of the machine the engine runs on, from Python and the command line only. Nothing is fetched from the network. |
| Several operations, set apart by `;` | Done in their order, each seeing what those before it did. |
| All or nothing | When any operation fails, or a WHERE runs into its limit, nothing is changed. |

**A triple without GRAPH in a template means the default graph**, or the graph of `WITH`, as the standard says.
So `DELETE WHERE { <x> ?p ?o }` on data that lives in named graphs removes nothing, and says so (`removed: 0`).
Name the graph: `WITH <g> DELETE WHERE ...` or `DELETE WHERE { GRAPH <g> { <x> ?p ?o } }`.

### What a change costs

The files of a database are sorted, so a statement is not changed in place. A change writes the database once
more, in one pass, merged with what comes and without what goes. The new database takes the place of the old one
only when it is whole; a reader that has the old one open goes on reading it, and an error leaves the old one
as it was.

**An operation costs about the same for one statement as for a million.** Put many statements into one
operation, not one statement into each. A database without named graphs, and one under 100,000 statements, is
built anew instead of merged.

## 6. Write out

```bash
python -m trigraph dump DB all.nq
python -m trigraph dump DB all.trig --format trig
python -m trigraph dump DB go.ttl --graph http://purl.obolibrary.org/obo/go.owl --format turtle
```

```python
trigraph.dump("DB", "go.nq", graphs=["http://purl.obolibrary.org/obo/go.owl"])
```

`dump` writes N-Quads unless `--format` says `trig`, `ntriples`, `turtle`, `rdfxml` or `jsonld`. N-Quads and TriG
say which graph a statement is in; the others do not. A dump is written as it is read, so a database of any size
can be written. A dump can be built again and gives the same statements.

## 7. The endpoint

```bash
python -m trigraph serve DB --port 8772
```

```python
trigraph.serve("DB", port=8772)      # blocks until stopped
```

| Address | What it does |
|---|---|
| `/sparql` | The SPARQL 1.1 Protocol for queries: GET with `query=`, POST of a form, POST of `application/sparql-query`; `default-graph-uri` and `named-graph-uri`. The answer format follows `format=` in the address, or else the `Accept` line. |
| `/update` | SPARQL 1.1 Update: POST of `application/sparql-update`, or a form with `update=`. Needs a key that may write. |
| `/data` | The SPARQL 1.1 Graph Store HTTP Protocol: `/data?graph=IRI` for a named graph, `/data?default` for the default graph. |

Any program that speaks the SPARQL Protocol can use the endpoint.

```bash
curl http://127.0.0.1:8772/sparql --data-urlencode "query=SELECT * WHERE { ?s ?p ?o } LIMIT 3"
curl -H "Accept: text/csv" http://127.0.0.1:8772/sparql --data-urlencode "query=SELECT * WHERE { ?s ?p ?o } LIMIT 3"
```

### Graphs at `/data`

| Method | What it does |
|---|---|
| `GET`, `HEAD` | The statements of the graph: N-Triples, or Turtle, RDF/XML or JSON-LD when the `Accept` line or `format=` asks for it. 404 when there is no such graph. |
| `PUT` | The file that is sent takes the graph's place. |
| `POST` | The file is added to the graph. |
| `DELETE` | The graph is taken out. |

A file is sent as `text/turtle`, `application/n-triples` or `application/rdf+xml`, plain or packed with gzip, up
to `--max-upload-mb` megabytes (1024). A file with an error changes nothing; the reader's words come back with
400. One change is made at a time; a second one is told 409 and to come again.

```bash
curl -H "Authorization: Bearer KEY" -T go.owl -H "Content-Type: application/rdf+xml" \
     "http://127.0.0.1:8772/data?graph=http://purl.obolibrary.org/obo/go.owl"
curl -H "Accept: text/turtle" "http://127.0.0.1:8772/data?graph=http://purl.obolibrary.org/obo/go.owl"
```

### Keys

```bash
python -m trigraph key keys.txt alice
python -m trigraph key keys.txt loader --write
python -m trigraph serve DB --keys keys.txt --public-read
```

| Setting | What it means |
|---|---|
| Without `--keys` | Anyone who reaches the endpoint may query. Nobody may change anything. |
| With `--keys FILE` | Every request needs a key. A key that may read can query and fetch graphs; a key that may write can also change them. |
| `--public-read` | With keys: reading needs none, changing does. |
| How a key is sent | `Authorization: Bearer KEY`, or as the password of HTTP Basic. |
| The key file | A line for each key: its holder's name, `read` or `write`, and the SHA-256 of the key. The key itself is in no file: `key` shows it once. To take a key away, delete its line and start the server again. |

### Limits and the log

| Option | What it does |
|---|---|
| `--timeout S` | Seconds after which a query is stopped. |
| `--max-memory-mb M` | Megabytes of rows one query may hold. |
| `--threads N` | Cores one query may use. |
| `--max-connections N` | Connections served at one time (64). One more gets 503. |
| `--max-per-client N` | Requests of one client address answered at one time. One more gets 429. |
| `--per-minute N` | Requests one client address may begin in a minute. |
| `--allow-origin ORIGIN` | Lets web pages of that origin read the answers: `*` for any site, or one origin. Give `*` only for data anyone may read. |
| `--log FILE` | A line for each request: time, client address, key name, method, path, status, milliseconds, bytes, and of a query its length and a short hash. A key is never logged. |
| `--log-queries` | The log holds the text of each query. |

A request may have 256 KB of headers and a body of 16 MB (a file sent to `/data` has its own limit), and a client
has 30 seconds to send it.

### A public endpoint, with HTTPS

The endpoint speaks plain HTTP. HTTPS is the work of a proxy in front of it that holds the certificate. Keep the
endpoint on 127.0.0.1 and name the proxy:

```bash
python -m trigraph serve DB --host 127.0.0.1 --port 8772 --keys keys.txt --public-read \
       --trust-proxy 127.0.0.1 --timeout 30 --max-memory-mb 2048 --threads 4 --per-minute 600 --log requests.log
```

`--trust-proxy ADDRESS` makes the limits and the log count a request under the client's address, which the proxy
puts into `X-Forwarded-For`. From any other address that line is not looked at.

`--max-connections` times `--max-memory-mb` is what all queries together may hold. Choose the two numbers for
the machine.

**One kind of query can end the server.** A query whose braces are nested about a thousand levels deep uses up the
stack, and the program ends; none of the limits above stops it. The database is not harmed, and the server can be
started again on it. With `--public-read`, as in the command above, anyone can send such a query. Without
`--public-read`, a request without a key is refused before its query is read, so only holders of a key can.

nginx:

```
server {
    listen 443 ssl;
    server_name sparql.example.org;
    ssl_certificate     /etc/ssl/sparql.example.org/fullchain.pem;
    ssl_certificate_key /etc/ssl/sparql.example.org/privkey.pem;
    client_max_body_size 1100m;              # the largest file sent to /data
    location / {
        proxy_pass http://127.0.0.1:8772;
        proxy_http_version 1.1;
        proxy_set_header Host $http_host;
        proxy_set_header X-Forwarded-For $proxy_add_x_forwarded_for;
        proxy_set_header X-Forwarded-Proto $scheme;
        proxy_request_buffering off;
        proxy_buffering off;
        proxy_read_timeout 3600s;            # a change keeps its request open until it is done
        proxy_send_timeout 3600s;
    }
}
```

Apache, with `mod_ssl`, `mod_proxy`, `mod_proxy_http` and `mod_headers`:

```
<VirtualHost *:443>
    ServerName sparql.example.org
    SSLEngine on
    SSLCertificateFile    /etc/ssl/sparql.example.org/fullchain.pem
    SSLCertificateKeyFile /etc/ssl/sparql.example.org/privkey.pem
    ProxyRequests Off
    ProxyPreserveHost On
    ProxyTimeout 3600
    ProxyPass        / http://127.0.0.1:8772/
    ProxyPassReverse / http://127.0.0.1:8772/
    RequestHeader set X-Forwarded-Proto "https"
    LimitRequestBody 0
</VirtualHost>
```

Both settings were run on one machine with a certificate made for the test. A real certificate, a real network
and a proxy on another machine are untried.

## 8. Example data

| Command | What |
|---|---|
| `python -m trigraph example list` | What comes with the package and what can be fetched |
| `python -m trigraph example build go-glyco DB` | The glycobiology part of the Gene Ontology, release 2026-07-26: 993 terms, 13,805 statements |
| `python -m trigraph example build design DB` | The five statements of the design note's figure |
| `python -m trigraph example fetch go FOLDER [--build DB]` | The whole Gene Ontology, latest release, about 118 MB |
| `python -m trigraph example fetch chebi FOLDER [--build DB]` | ChEBI lite, latest release, about 184 MB |
| `python -m trigraph example fetch wikidata FOLDER [--build DB]` | The Wikidata graph of the Wikidata Graph Pattern Benchmark, 594 MB packed, 9.9 GB unpacked |

`fetch` shows the address, the size and the licence first and asks before it downloads (`--yes` does not ask).
`NOTICE` names the sources and their licences.

## 9. How the data is stored

The design is in `docs/trigraph-design.md`, shown on five statements in the image beside it. In short:

- **Four registries.** Every different term is stored once in each role it has: graph, subject, predicate,
  object. A registry is kept in sorted order, and a term's ID is its datatype and its rank there.
- **Prefixes once.** The common beginnings of IRIs are found before the build and stored once.
- **Tables of numbers.** The statements are stored as IDs only, in tables reached through a registry entry: the
  subjects of a predicate, the objects of a subject and predicate, the subjects of a predicate and object, the
  predicates of an object, and for named graphs which graph holds what.
- **One order everywhere.** Lists and tables are in the order of the registries, so a join reads forward through
  them.
- **A table for terms in two roles.** It carries a value from the object side to the subject side in a join.
- **Counts for the planner.** For every pair of predicates that share a term, the exact size of their join.
- **A text index** for CONTAINS, STRSTARTS, STRENDS and the plain stretches of REGEX.
- **Files read in place.** A database is opened by memory mapping; nothing is loaded.

How a change is made by merging is in `docs/trigraph-merge.md`.

## 10. What is not there

- **Inference.** Statements are stored and queried as written.
- **SERVICE** (queries that ask other endpoints) is refused.
- **A change that costs only what is changed.** Every change is one pass over the database (part 5).
- **Crash safety.** What a power cut during a change leaves behind is not worked out.
- **A file format document and migration.** A database built by another version may have to be built again
  from its sources.
- **Some queries work on one core and hold their rows:** those with GRAPH, BIND, VALUES, MINUS, EXISTS,
  subqueries, property paths, or aggregates other than counts. A large one can reach the memory limit.
- **`GRAPH ?g` around an OPTIONAL or UNION** is asked graph by graph.
- **A property path with `*` or `+` whose start comes from another pattern** can take long on large data.
- **Regular expressions** are matched by going back on failure; a costly pattern is given up after 50 million
  steps.
- **Build memory** grows with the number of different terms, about 100 bytes for each.
- **A file with a syntax error cannot be left out of a build.** Find it first with `check`.
- **Some malformed dates stop a build.** An `xsd:date` with a non-ASCII character among its first ten, such as
  digits typed in full width, can end the build with a `PanicException` that names no line. `check` does not find it.
  Correct the value in the source and build again; the same folder can be used.
- **Whole numbers of more than 38 digits** are kept as written, but are sorted as text. Where the data holds one,
  the order of the numbers around it can be wrong too: 2, 10, a number of 41 digits, then 3.
- **A query nested about a thousand levels deep** ends the program (part 7, "A public endpoint").
- **Writing:** JSON-LD has no compaction and no `@list`; Turtle and RDF/XML are written plain, without nested
  blank nodes or collections. N3, RDF/JSON, RDFa and HDT are not written.
- **The endpoint:** no keep-alive (each request is one connection); `Forwarded:` (RFC 7239) is not read, only
  `X-Forwarded-For`; a change keeps its HTTP request open until it is done.
- **Systems:** only macOS with Apple silicon is tried (part 1).

## 11. How it is checked

| Suite | Result |
|---|---|
| W3C SPARQL 1.1 Query tests | 280 passed, 4 known differences: two tests on an order the recommendation leaves open, two that expect RDF 1.0's rule for xsd:string |
| W3C SPARQL 1.1 Update tests | 149 of 149 |
| W3C Turtle tests | 291 of 291 |
| W3C TriG tests | 335 of 335 |
| W3C RDF/XML tests | 162 of 162 |

These suites need their own files, so the scripts that run them are not in this repository. What runs from it
alone: the unit tests inside `src/` (`cargo test --release`) and the two checks in `tests/`, for the text index
and for damaged gzip files. `tests/README.md` says how to run them.

---

Copyright (c) 2026 Rajat Kumar Mondal. Part of TriGraph, free software under the GNU Affero General Public License, version 3 or later.
