# Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later
"""python -m trigraph build SOURCE [SOURCE ...] DB [--graph IRI] [--format nt|nq|ttl|trig|rdfxml|owl] [--base IRI] [--strict] [--no-graph-files] | check SOURCE [SOURCE ...] [--format F] [--strict] | update DB [SOURCE ...] [--graph IRI] [--replace] [--remove-graph IRI ...] [--out NEWDB] | update DB --sparql "UPDATE" (or --sparql-file FILE) | dump DB FILE [--graph IRI ...] [--format nquads|trig|ntriples|turtle|rdfxml|jsonld] | serve DB [--port 8772] [--host 127.0.0.1] [--timeout S] [--max-memory-mb M] [--threads N] [--allow-origin ORIGIN] [--max-connections N] [--keys FILE] [--public-read] [--log FILE] [--log-queries] [--max-per-client N] [--per-minute N] [--max-upload-mb M] [--trust-proxy ADDRESS] | key FILE NAME [--write] | example list | example build NAME DB | example fetch NAME FOLDER [--build DB] [--yes] | query DB "SPARQL" [--format F] [--threads N] [--timeout S] [--max-memory-mb M]."""
import argparse
import json
import os
import sys

import trigraph

ap = argparse.ArgumentParser(prog="trigraph")
sub = ap.add_subparsers(dest="command", required=True)
b = sub.add_parser("build")
b.add_argument("source", nargs="+", help="a file, or a folder for every source file below it; several may be given")
b.add_argument("db")
b.add_argument("--graph", metavar="IRI", help="the named graph for the statements that name none (default: the default graph)")
b.add_argument("--no-graph-files", action="store_true",
               help="do not read the notes beside the files that name their graph (NAME.graph, global.graph)")
b.add_argument("--format", help="nt, nq, ttl, trig, rdfxml or owl (default: by the end of the file name; .ttl and .n3 are Turtle, .trig is TriG; an .owl, .rdf or .xml file is looked into and read as RDF/XML or Turtle)")
b.add_argument("--strict", action="store_true",
               help="Turtle, TriG and RDF/XML: refuse a file with an IRI that holds a character an IRI may not hold (default: keep it and list it under warnings)")
b.add_argument("--base", metavar="IRI", help="Turtle, TriG and RDF/XML: the IRI that relative IRIs are resolved against (default: the address of the file)")
c = sub.add_parser("check", help="read the files to their end without building, and say which a build would stop at")
c.add_argument("source", nargs="+")
c.add_argument("--format")
c.add_argument("--strict", action="store_true")
u = sub.add_parser("update", help="change a database: add files, take graphs out, or put files in the place of a graph")
u.add_argument("db")
u.add_argument("source", nargs="*", help="files and folders to add")
u.add_argument("--graph", metavar="IRI", help="the named graph the added statements go into when they name none")
u.add_argument("--replace", action="store_true", help="empty the graphs the added files go into first, so the files take their place")
u.add_argument("--remove-graph", metavar="IRI", action="append", default=[],
               help='take this graph out; "default" is the default graph; may be given several times')
u.add_argument("--out", metavar="NEWDB", help="write the changed database to this folder and leave the old one as it is")
u.add_argument("--method", choices=["merge", "rebuild"], help="how the new database is made (default: by merging where that can be done)")
u.add_argument("--sparql", metavar="TEXT", help="a SPARQL 1.1 Update request to do on the database, such as 'DELETE WHERE { GRAPH <g> { ?s <p> ?o } }'")
u.add_argument("--sparql-file", metavar="FILE", help="the same, read from a file")
u.add_argument("--timeout", type=float, help="--sparql: seconds each WHERE may take")
u.add_argument("--max-memory-mb", type=int, help="--sparql: megabytes of rows each WHERE may hold")
u.add_argument("--format")
u.add_argument("--base", metavar="IRI")
u.add_argument("--strict", action="store_true")
u.add_argument("--no-graph-files", action="store_true")
d = sub.add_parser("dump", help="write the statements of a database to a file (N-Quads unless --format says otherwise)")
d.add_argument("db")
d.add_argument("file")
d.add_argument("--graph", metavar="IRI", action="append", help='only this graph; "default" is the default graph; may be given several times')
d.add_argument("--format", choices=["nquads", "trig", "ntriples", "turtle", "rdfxml", "jsonld"],
               help="how the file is written (default nquads). nquads and trig say which graph a statement is in; the others do not")
s = sub.add_parser("serve")
s.add_argument("db")
s.add_argument("--port", type=int, default=8772)
s.add_argument("--host", default="127.0.0.1")
s.add_argument("--timeout", type=float, help="seconds after which a query is stopped")
s.add_argument("--max-memory-mb", type=int,
               help="a query holding more megabytes of rows than this is stopped (default: a quarter of the machine's memory; 0: no limit)")
s.add_argument("--threads", type=int, help="threads one query may use (1: one thread; default: all cores)")
s.add_argument("--allow-origin", metavar="ORIGIN",
               help='let web pages of this origin read the answers: "*" for any site, or one origin such as https://example.org (default: none)')
s.add_argument("--max-connections", type=int, metavar="N",
               help="connections served at one time; one more gets HTTP 503 (default: 64; 0: no limit)")
s.add_argument("--keys", metavar="FILE", help="the key file (made with: key FILE NAME). With it every request needs a key, and a key that may write can change the database at /data")
s.add_argument("--public-read", action="store_true", help="with --keys: reading needs no key, only changing does")
s.add_argument("--log", metavar="FILE", help="a file that gets a line for each request")
s.add_argument("--log-queries", action="store_true", help="the log holds the text of each query (default: its length and a short hash)")
s.add_argument("--max-per-client", type=int, default=0, metavar="N", help="requests of one client address answered at one time (default: no limit)")
s.add_argument("--per-minute", type=int, default=0, metavar="N", help="requests one client address may begin in a minute (default: no limit)")
s.add_argument("--max-upload-mb", type=int, default=1024, metavar="M", help="the largest file taken at /data (default 1024)")
s.add_argument("--trust-proxy", metavar="ADDRESS", action="append", default=[],
               help="the address of a proxy in front of this server, such as 127.0.0.1 (may be given more than once). A request "
                    "from it is counted and logged under the client address in its X-Forwarded-For line")
k = sub.add_parser("key", help="make a key for the endpoint: its line is added to the key file and the key is shown once")
k.add_argument("file")
k.add_argument("name")
k.add_argument("--write", action="store_true", help="the key may also change the database")
e = sub.add_parser("example", help="example data: list, build one that comes with the package, or fetch public data")
esub = e.add_subparsers(dest="action", required=True)
esub.add_parser("list", help="the examples that come with the package and the data that can be fetched")
eb = esub.add_parser("build", help="build an example that comes with the package")
eb.add_argument("name")
eb.add_argument("db")
ef = esub.add_parser("fetch", help="fetch public data (the size is shown and asked about first), and build it if --build is given")
ef.add_argument("name")
ef.add_argument("folder")
ef.add_argument("--build", metavar="DB", help="build the fetched file into this database folder")
ef.add_argument("--yes", action="store_true", help="do not ask before downloading")
q = sub.add_parser("query")
q.add_argument("db")
q.add_argument("sparql")
q.add_argument("--format", help="json (default), xml, csv or tsv for rows; ntriples (default), turtle, rdfxml or jsonld for the triples of CONSTRUCT and DESCRIBE")
q.add_argument("--threads", type=int, help="threads the query may use (1: one thread; default: all cores)")
q.add_argument("--timeout", type=float, help="seconds after which the query is stopped")
q.add_argument("--max-memory-mb", type=int,
               help="the query is stopped when it holds more megabytes than this (default: a quarter of the machine's memory; 0: no limit)")
a = ap.parse_args()
if a.command == "build":
    print(json.dumps(trigraph.build(a.source, a.db, format=a.format, base=a.base, strict=a.strict, graph=a.graph,
                                    graph_files=not a.no_graph_files)))
elif a.command == "example":
    from trigraph import examples
    if a.action == "list":
        print("Come with the package (python -m trigraph example build NAME DB):")
        for n in sorted(examples.EXAMPLES):
            print("  %-10s %s" % (n, examples.EXAMPLES[n]["title"]))
        print("Fetched on request (python -m trigraph example fetch NAME FOLDER):")
        for n in sorted(examples.DOWNLOADS):
            d = examples.DOWNLOADS[n]
            print("  %-10s %s, %s" % (n, d["title"], d["size"]))
    elif a.action == "build":
        r = examples.build(a.name, a.db)
        print("Built %s into %s: %d statements." % (a.name, a.db, r["quads"]))
        print("Source: " + examples.EXAMPLES[a.name]["credit"])
    else:
        if a.name not in examples.DOWNLOADS:
            sys.exit("unknown data %r: %s" % (a.name, ", ".join(sorted(examples.DOWNLOADS))))
        d = examples.DOWNLOADS[a.name]
        print("%s\nFrom: %s\nSize: %s\nLicence and credit: %s" % (d["title"], d["url"], d["size"], d["credit"]), flush=True)
        if not os.path.exists(os.path.join(a.folder, d["file"])) and not a.yes:
            if not sys.stdin.isatty():
                sys.exit("Add --yes to download without being asked.")
            if input("Download it? [y/N] ").strip().lower() not in ("y", "yes"):
                sys.exit("Nothing was downloaded.")
        def shown(done, total):
            print("\r%d MB%s" % (done >> 20, " of %d MB" % (total >> 20) if total else ""), end="", file=sys.stderr, flush=True)
        f = examples.fetch(a.name, a.folder, progress=shown if sys.stderr.isatty() else None)
        print("\nFile: " + f)
        if a.build:
            r = trigraph.build(f, a.build)
            print("Built into %s: %d statements." % (a.build, r["quads"]))
elif a.command == "update" and (a.sparql is not None or a.sparql_file):
    if a.source or a.remove_graph or a.replace or a.out:
        sys.exit("update: --sparql is a request of its own; give it without files, --remove-graph, --replace and --out")
    text = a.sparql if a.sparql is not None else open(a.sparql_file, encoding="utf-8").read()
    print(json.dumps(trigraph.sparql_update(a.db, text, a.timeout, a.max_memory_mb), indent=2))
elif a.command == "update":
    print(json.dumps(trigraph.update(a.db, a.source or None, a.remove_graph, a.replace, a.out, graph=a.graph, format=a.format,
                                     base=a.base, strict=a.strict, graph_files=not a.no_graph_files, method=a.method)))
elif a.command == "dump":
    print("%d statements written to %s" % (trigraph.dump(a.db, a.file, a.graph, a.format), a.file))
elif a.command == "check":
    found = trigraph.check(a.source, format=a.format, strict=a.strict)
    for f in found:
        if f["error"]:
            print("STOPS   %s\n        %s" % (f["path"], f["error"]))
        else:
            notes = "".join(", %d %s" % (f[k], word) for k, word in (("warnings", "IRIs kept against the standard"), ("rejected", "lines rejected")) if f[k])
            print("ok      %s  %s, %d statements%s, %.2f s" % (f["path"], f["format"], f["statements"], notes, f["seconds"]))
    bad = sum(1 for f in found if f["error"])
    print("%d files, %d statements, %d of the files would stop a build" % (len(found), sum(f["statements"] for f in found), bad))
    sys.exit(1 if bad else 0)
elif a.command == "serve":
    trigraph.serve(a.db, a.port, a.host, a.timeout, a.max_memory_mb, a.threads, a.allow_origin, a.max_connections,
                   a.keys, a.public_read, a.log, a.log_queries, a.max_per_client, a.per_minute, a.max_upload_mb,
                   trust_proxy=a.trust_proxy)
elif a.command == "key":
    made = trigraph.new_key(a.file, a.name, a.write)
    print("A line for the key of %s was added to %s (%s). Keep the key: it is shown this once and is not in the file.\n%s" % (
        a.name, a.file, "may read and change" if a.write else "may read", made))
else:
    if a.threads is not None:
        trigraph.set_threads(a.threads)
    print(trigraph.open(a.db).sparql(a.sparql, a.timeout, a.max_memory_mb, format=a.format), end="" if a.format else "\n")
