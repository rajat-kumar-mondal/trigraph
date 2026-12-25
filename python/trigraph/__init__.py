# Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later
"""TriGraph: a Rust core (trigraph._core) with this Python package on top.

Design: docs/trigraph-design.md. build() makes a database folder and open() reads one.
"""
import builtins
import gzip as _gzip
import json as _json
import os
import pathlib
import re
import shutil as _shutil
import sys

from . import _core

__version__ = "0.2.31"
__author__ = "Rajat Kumar Mondal"
__email__ = "rajatmondal925@gmail.com"
__license__ = "AGPL-3.0-or-later"
__copyright__ = "Copyright (c) 2026 Rajat Kumar Mondal"

_IRI = re.compile(r'(?<!\^\^)<([^<>"{}|^`\\\s]*)>')


_FORMATS = {"nt": "ntriples", "nq": "ntriples", "ntriples": "ntriples", "nquads": "ntriples",
            "n-triples": "ntriples", "n-quads": "ntriples", "ttl": "turtle", "turtle": "turtle", "n3": "turtle",
            "trig": "trig", "rdf": "owl", "xml": "owl", "rdfxml": "rdfxml", "rdf/xml": "rdfxml", "owl": "owl"}
_BY_ENDING = {".ttl": "turtle", ".turtle": "turtle", ".n3": "turtle", ".trig": "trig", ".rdf": "owl", ".xml": "owl",
              ".owl": "owl"}


def _packed(source):
    """True when a file is a gzip file, by its first two bytes."""
    try:
        with builtins.open(source, "rb") as f:
            return f.read(2) == b"\x1f\x8b"
    except OSError:
        return False


def _owl_format(source):
    """What an .owl, .rdf or .xml file is written in, by its first bytes. Ontology editors save RDF/XML, Turtle
    and other formats under the ending .owl, and files named .rdf that hold Turtle are met as well."""
    try:
        with (_gzip.open if _packed(source) else builtins.open)(source, "rb") as f:
            head = f.read(65536)
    except (EOFError, _gzip.BadGzipFile) as e:
        raise ValueError("%s: the gzip file is damaged: %s" % (source, e)) from None
    if head[:2] in (b"\xff\xfe", b"\xfe\xff"):
        return "rdfxml"                     # UTF-16: the XML reader says that it is not read
    text = head.decode("utf-8", "replace").lstrip("\ufeff \t\r\n")
    if text.startswith(("<?xml", "<!--", "<!DOCTYPE")) or (text.startswith("<") and "xmlns" in text):
        return "rdfxml"
    for start, name in (("Prefix(", "OWL functional syntax"), ("Ontology(", "OWL functional syntax"),
                        ("Prefix:", "OWL Manchester syntax"), ("Ontology:", "OWL Manchester syntax"),
                        ("format-version:", "OBO"), ("{", "JSON-LD"), ("[", "JSON-LD")):
        if text.startswith(start):
            raise ValueError("%s is written in %s, which is not read. Save it as RDF/XML or Turtle in the "
                             "ontology editor." % (source, name))
    return "turtle"


def source_format(source, format=None):
    """How a source file is read: "ntriples" (N-Triples and N-Quads, one statement a line), "turtle", "trig" or
    "rdfxml".

    format None: by the end of the file name; .ttl, .turtle and .n3 are Turtle, .trig is TriG, anything else is
    read a line at a time. An .owl, .rdf or .xml file is looked into: it is RDF/XML or Turtle, and another OWL
    format is refused by name. Or one of: nt, nq, ntriples, nquads, ttl, turtle, n3, trig, rdfxml, and rdf, xml
    or owl to have the file looked into. What Notation3 has beyond Turtle (rules, formulas) is refused as a syntax
    error.

    A gzip file is read as what it holds: the ending .gz is left off before the name is looked at (data.ttl.gz is
    Turtle), and a file that begins as gzip does is unpacked while it is read, whatever its name."""
    if format is None:
        name = str(source).lower()
        if name.endswith(".gz"):          # a packed file is read as what it holds: data.ttl.gz as data.ttl
            name = name[:-3]
        kind = _BY_ENDING.get(os.path.splitext(name)[1], "ntriples")
    else:
        try:
            kind = _FORMATS[str(format).lower()]
        except KeyError:
            raise ValueError("unknown format %r: nt, nq, ttl, n3, trig, rdfxml, rdf, xml or owl" % (format,)) from None
    return _owl_format(source) if kind == "owl" else kind


def _base(source, base):
    """The base IRI of a Turtle, TriG or RDF/XML file: the one given, else the address of the file itself."""
    return str(base) if base is not None else pathlib.Path(source).resolve().as_uri()


SOURCE_ENDINGS = (".nt", ".nq", ".ntriples", ".nquads", ".ttl", ".turtle", ".n3", ".trig", ".rdf", ".owl", ".xml")
SOURCE_ENDINGS += tuple(e + ".gz" for e in SOURCE_ENDINGS)


def _graph_beside(path):
    """The graph a file is to go into by a note beside it, as Virtuoso's bulk loader reads them: the file
    NAME.graph for the file NAME, else global.graph in the same folder. Its first line is the graph's IRI."""
    notes = [path + ".graph", os.path.join(os.path.dirname(path), "global.graph")]
    if path.lower().endswith(".gz"):
        notes.insert(1, path[:-3] + ".graph")          # data.ttl.graph beside data.ttl.gz
    for note in notes:
        try:
            with builtins.open(note, encoding="utf-8") as f:
                iri = f.readline().strip()
        except (OSError, UnicodeDecodeError):
            continue
        if iri:
            return iri
    return None


def sources(source, format=None, base=None, graph=None, strict=False, graph_files=True, _errors=False):
    """The files of a build, in the order they are read: a list of dicts with path, format, base, graph, strict.

    source: the path of a file; the path of a folder, which stands for every file below it whose name ends as a
    source file does (.nt .nq .ttl .turtle .n3 .trig .rdf .owl .xml, each also with .gz after it), in the order of
    their paths, hidden files and folders left out; or a list of such. An entry of the list may also be a pair (path, graph), or a dict with
    "path" and any of "graph", "format", "base", "strict", to say them for that entry alone. One pair (path, graph)
    may also be given by itself.

    graph: the IRI of the named graph for the statements that name no graph (a TriG or N-Quads file can name its
    own). None: the default graph. Which graph a file gets, first that applies: the one said for its entry; with
    graph_files, the one in a note beside it (NAME.graph for the file NAME, else global.graph in its folder, as
    Virtuoso's loader reads them); the `graph` of the call.

    format, base, strict: as for build(), for every file that says nothing else."""
    if isinstance(source, list) and source and all(isinstance(x, dict) and x.get("_resolved") for x in source):
        return source
    entries = source if isinstance(source, (list, tuple)) else [source]
    if (isinstance(source, tuple) and len(source) == 2 and all(isinstance(x, (str, os.PathLike)) for x in source)
            and re.match(r"[A-Za-z][A-Za-z0-9+.-]+:", str(source[1])) and not os.path.exists(str(source[1]))):
        entries = [source]          # one pair (path, graph), not two paths
    out = []
    for entry in entries:
        own = {}
        if isinstance(entry, dict):
            own = dict(entry)
            entry = own.pop("path", None)
        elif isinstance(entry, (list, tuple)):
            if len(entry) != 2:
                raise ValueError("an entry of the sources is a path, a pair (path, graph) or a dict, not %r" % (entry,))
            entry, own["graph"] = entry
        if not isinstance(entry, (str, os.PathLike)) or not str(entry):
            raise ValueError("a source needs the path of a file or a folder, not %r" % (entry,))
        path = os.path.abspath(os.path.expanduser(str(entry)))
        if os.path.isdir(path):
            found = []
            for root, dirs, names in os.walk(path):
                dirs[:] = sorted(d for d in dirs if not d.startswith("."))
                found += [os.path.join(root, n) for n in names if not n.startswith(".") and n.lower().endswith(SOURCE_ENDINGS)]
            if not found:
                raise ValueError("the folder %s holds no source file (%s, each also with .gz)" % (path, " ".join(SOURCE_ENDINGS[:11])))
            found.sort()
        elif os.path.isfile(path):
            found = [path]
        else:
            raise ValueError("there is no file or folder %s" % path)
        for f in found:
            item = {"path": f, "strict": bool(own.get("strict", strict)), "error": None, "_resolved": True}
            try:
                item["format"] = source_format(f, own.get("format", format))
            except ValueError as e:
                if not _errors:
                    raise
                item["format"], item["error"] = None, str(e)
            item["base"] = None if item["format"] in ("ntriples", None) else _base(f, own.get("base", base))
            item["graph"] = own.get("graph") or (_graph_beside(f) if graph_files else None) or graph
            out.append(item)
    if not out:
        raise ValueError("no source file was given")
    return out


def _sample(item, most):
    """The IRIs of the first `most` statements of one source file, each once, in the order they are met."""
    if item["format"] != "ntriples":
        return _core.sample_iris(item["path"], item["format"], item["base"], most)
    seen, order = set(), []
    opened = _gzip.open(item["path"], "rt", encoding="utf-8") if _packed(item["path"]) else builtins.open(item["path"], encoding="utf-8")
    try:
        with opened as f:
            for n, line in enumerate(f):
                if n >= most:
                    break
                for iri in _IRI.findall(line):
                    if iri not in seen:
                        seen.add(iri)
                        order.append(iri)
    except (EOFError, _gzip.BadGzipFile) as e:
        raise ValueError("the gzip file is damaged: %s" % e) from None
    return order


def find_prefixes(source, sample=200_000, delimiters=("#", "/"), format=None, base=None):
    """The prefix registry, found by autogrouper on the IRIs of the first `sample` statements of a file.

    Prefixes are numbered in the order they are first met in the data (prefix 1 first). Datatype IRIs (after ^^) are
    not terms, so they are not sampled. A group that autogrouper cannot cut at a delimiter gives no prefix. For
    N-Triples and N-Quads the sample is the first `sample` lines.

    source: as for build(). With several files the sample is shared out among them: the first `sample` divided
    by the number of files from each, and 2,000 at least, so that every file's IRIs are seen."""
    from autogrouper import AutoPrefixGrouper

    files = sources(source, format, base)
    each = sample if len(files) == 1 else max(sample // len(files), 2000)
    seen, order = set(), []
    for item in files:
        try:
            found = _sample(item, each)
        except ValueError as e:
            if len(files) == 1:
                raise
            raise ValueError("%s: %s" % (os.path.basename(item["path"]), e)) from None      # as the builder names it
        for iri in found:
            if iri not in seen:
                seen.add(iri)
                order.append(iri)
    if not order:
        return []
    groups = AutoPrefixGrouper().fit(order, prefix_depth=list(delimiters)).get_groups()
    key_of = {iri: key for key, members in groups.items() for iri in members}   # one pass, not one search per IRI
    prefixes, known = [], set()
    for iri in order:
        key = key_of.get(iri)
        if key and key != iri and key[-1] in delimiters and key not in known:
            known.add(key)
            prefixes.append(key)
    return prefixes


def open(path):
    """Open a TriGraph database folder. Files are read through memory mapping, so this reads almost nothing.

    Store methods: quads, count(role), list(role, term), query(patterns, limit), query_count(patterns),
    group_by_object(p), order_by_object(p, desc, limit), filter_number(p, op, value). Terms are written as in
    N-Triples; "?x" is a variable."""
    return _core.Store(str(path))


def add_statistics(path):
    """Add the planner's statistics to a database folder that was built without them (same file format).

    They are the join sizes of pairs of predicates, read off the tables. build() writes them itself. Without them
    the planner uses averages. Returns the bytes written."""
    return _core.add_statistics(str(path))


def default_memory_mb():
    """The memory limit, in megabytes, of a query that is given none; None when there is no limit.

    It is a quarter of the machine's memory. The environment variable TRIGRAPH_MAX_MEMORY_MB sets another value for
    the process (0: no limit). A single query takes its own limit with max_memory_mb (0: no limit). What is counted
    is the rows a query holds at one place, or its answer text; the process can hold about twice that."""
    return _core.default_memory_mb()


def set_threads(n):
    """Set how many threads one query may use, for every database opened in this process.

    1: a query stays on one thread. 0 (the start value): as many as the environment variable TRIGRAPH_THREADS says,
    else as many as the machine has cores. The answer of a query is the same for any number, row for row. Queries
    running at the same time share the threads."""
    _core.set_threads(int(n))


def threads():
    """How many threads one query may use."""
    return _core.threads()


def read_keys(path):
    """The keys in a key file, as serve() takes them: [(name, may it change the database, SHA-256 of the key)].

    A line of the file is: NAME, then read or write, then the SHA-256 of the key in hexadecimal. Lines that are
    empty or begin with # are passed over. The file never holds a key itself: new_key() writes such a line."""
    keys = []
    with builtins.open(path, encoding="utf-8") as f:
        for n, line in enumerate(f, 1):
            parts = line.split()
            if not parts or parts[0].startswith("#"):
                continue
            if len(parts) != 3 or parts[1] not in ("read", "write") or not re.fullmatch(r"[0-9a-f]{64}", parts[2]):
                raise ValueError("%s, line %d: a line is NAME, then read or write, then the SHA-256 of the key" % (path, n))
            keys.append((parts[0], parts[1] == "write", parts[2]))
    return keys


def new_key(path, name, write=False):
    """Make a key for the endpoint: a line for it is added to the key file `path`, and the key is returned.

    Keep what is returned: it cannot be read from the file again. name: letters, digits, dot, dash, underscore; it stands in the request
    log. write: the key may also change the database (PUT, POST, DELETE at /data). The server reads the file when
    it starts."""
    import hashlib
    import secrets

    if not re.fullmatch(r"[A-Za-z0-9._-]{1,64}", str(name)):
        raise ValueError("the name of a key is 1 to 64 letters, digits, dots, dashes or underscores")
    if os.path.exists(path) and any(k[0] == name for k in read_keys(path)):
        raise ValueError("%s has a key named %s already" % (path, name))
    key = secrets.token_urlsafe(32)
    opened = os.open(path, os.O_WRONLY | os.O_APPEND | os.O_CREAT, 0o600)
    with os.fdopen(opened, "a", encoding="utf-8") as f:
        f.write("%s %s %s\n" % (name, "write" if write else "read", hashlib.sha256(key.encode()).hexdigest()))
    return key


def serve_warnings(host, keys=None, trust_proxy=None):
    """What serve() says on standard error before it starts, as a list of sentences: the ways a server set up
    like this lets a key be read on the network."""
    import ipaddress

    try:
        local = host == "localhost" or ipaddress.ip_address(host).is_loopback
    except ValueError:
        local = False
    out = []
    if keys and not local and not trust_proxy:
        out.append("keys are in use and the server listens on %s, which other machines can reach. It speaks plain HTTP, so a key "
                   "can be read by anyone on the way. Put a proxy with a certificate in front, listen on 127.0.0.1 and name the "
                   "proxy with trust_proxy (--trust-proxy)." % host)
    if trust_proxy and not local:
        out.append("a proxy is named, but the server listens on %s, where a client can come straight to this port and gets plain "
                   "HTTP. Listen on 127.0.0.1, or close this port to all but the proxy." % host)
    return out


def serve(path, port=8772, host="127.0.0.1", timeout=None, max_memory_mb=None, threads=None, allow_origin=None,
          max_connections=None, keys=None, public_read=False, log=None, log_queries=False, max_per_client=0,
          per_minute=0, max_upload_mb=1024, sort_mb=512, trust_proxy=None):
    """Serve a database over HTTP: SPARQL Protocol at /sparql; results as JSON, XML, CSV or TSV. Blocks until stopped.

    timeout: seconds after which a query is stopped (HTTP 503); None: no limit. max_memory_mb: a query is stopped
    when it holds more than this many megabytes of rows at once; None: the default limit (see default_memory_mb());
    0: no limit. A query is always stopped when its client closes the connection. threads: see set_threads(); None
    leaves it as it is.

    allow_origin: "*" or one origin such as "https://example.org". Every answer then carries the header
    Access-Control-Allow-Origin with it, so that web pages of that origin (of any site, for "*") can read the
    answers. None: no such header; a page of another site cannot read them. Give "*" only for data anyone may read.
    max_connections: the connections served at one time; one more gets HTTP 503 with Retry-After. None: 64; 0: no
    limit. Memory is limited for each query, so max_connections times max_memory_mb is what all queries together
    may hold.

    keys: a key file (see new_key()), or what read_keys() gives. Without keys anyone who reaches the endpoint may
    read, and nobody may change the database. With keys every request needs one, sent as "Authorization: Bearer
    KEY" or as the password of HTTP Basic; a change needs a key that may write. public_read: with keys, reading
    needs none.

    The graph store (SPARQL 1.1 Graph Store HTTP Protocol) is at /data?graph=IRI and /data?default: GET gives the
    graph as N-Triples; PUT puts the file that is sent in its place, POST adds it, DELETE takes the graph out. A
    file is sent as text/turtle, application/n-triples or application/rdf+xml, plain or packed with gzip, and may
    have max_upload_mb megabytes. A change is made beside the database and the server then reads the new one;
    answers that are on their way are finished from the old one. One change is made at a time. sort_mb: the
    memory a change may use for sorting.

    log: a file that gets a line for each request: time, address, name of the key, method, path, status, time
    taken, bytes sent, and of a query its length and a short hash; log_queries: its text instead.
    max_per_client: requests of one client address answered at one time; per_minute: requests it may begin in a
    minute. One more gets HTTP 429 with Retry-After. 0: no limit.

    HTTPS: the server speaks plain HTTP. For other machines put a proxy that holds the certificate in front
    (nginx, Apache, Caddy; the README has a setup that was run), let this server listen on 127.0.0.1, and name the
    proxy's address in trust_proxy ("127.0.0.1", or a list). A request that comes from that address is then
    counted (max_per_client, per_minute) and logged under the client address the proxy writes into
    X-Forwarded-For; from any other address that line is not looked at, so a client cannot give itself another
    address. Two things are said on standard error when the server starts: keys in use on an address other
    machines reach without a proxy named, and a proxy named while the server itself can be reached past it.

    A request may have 256 KB of first line and headers and 16 MB of body (a file sent to /data: max_upload_mb),
    and 30 seconds to arrive."""
    if threads is not None:
        set_threads(threads)
    if isinstance(keys, (str, os.PathLike)):
        keys = read_keys(keys)
    if isinstance(trust_proxy, str):
        trust_proxy = [trust_proxy]
    trust_proxy = [str(a) for a in (trust_proxy or [])]
    for warning in serve_warnings(host, keys, trust_proxy):
        sys.stderr.write("trigraph: warning: %s\n" % warning)
        sys.stderr.flush()
    _core.serve(str(path), "%s:%d" % (host, port), timeout, max_memory_mb, allow_origin, max_connections,
                [(str(n), bool(w), str(h)) for n, w, h in (keys or [])], bool(public_read),
                None if log is None else str(log), bool(log_queries), int(max_per_client), int(per_minute),
                int(max_upload_mb), int(sort_mb), trust_proxy)


def build(source, out_dir, prefixes=None, sample=200_000, load=1, sort_mb=512, format=None, base=None, strict=False,
          graph=None, graph_files=True):
    """Build a TriGraph database folder from N-Triples, N-Quads, Turtle, TriG and RDF/XML files.

    source: a file, a folder (every source file below it), or a list of files and folders, each with a graph of its
    own if wanted. The files are read one after the other into the one database.

    source, graph and graph_files are as in sources(), which says which graph a file goes into.

    format: None reads the kind off each file's name (see source_format()); or nt, nq, ttl, trig, rdfxml, owl.
    base: for Turtle, TriG and RDF/XML, the IRI that relative IRIs are resolved against until the file names its own
    (@base, xml:base); None: the address of the file (file:///...).

    A line of an N-Triples or N-Quads file that cannot be read is left out and listed under "rejected". A Turtle,
    TriG or RDF/XML file with a syntax error ends the build, with nothing built: ValueError names the file, the line
    and the column. check() reads the files without building, to find such a file first.

    strict: False keeps an IRI of a Turtle, TriG or RDF/XML file that holds a character an IRI may not hold (a
    blank, " { } | ^ ` or a backslash), as real files have them; "warning_count" says how many and "warnings" lists
    the first 100 with their lines. True refuses such a file, as the standard does.

    A blank node belongs to its file: _:b1 of two files are two nodes. With several files, the label of every file
    after the first gets the number of its file in front (f2.b1).

    prefixes: the prefix registry; found with find_prefixes() when not given. Returns the counts, the bytes written
    and the seconds of each step, and under "files" what each file gave."""
    files = sources(source, format, base, graph, strict, graph_files)
    if prefixes is None:
        prefixes = find_prefixes(files, sample)
    result = _core.build([(f["path"], f["format"], f["base"], f["graph"], f["strict"], []) for f in files],
                         str(out_dir), list(prefixes), load, sort_mb)
    result["prefix_list"] = list(prefixes)
    kinds = sorted({f["format"] for f in files})
    result["format"] = kinds[0] if len(kinds) == 1 else "several"
    result["files"] = [{"path": f["path"], "format": f["format"], "graph": f["graph"], "lines": lines,
                        "statements": statements, "rejected": rejected, "warnings": warnings, "seconds": seconds}
                       for f, (lines, statements, rejected, warnings, seconds) in zip(files, result["files"])]
    return result


def check(source, format=None, base=None, strict=False, graph=None, graph_files=True):
    """Read source files to their end without building anything, to find the ones a build would stop at.

    source and the other arguments: as for build(). Returns a list with a dict for each file: path, format, graph,
    bytes, statements, lines, warnings (IRIs kept against the standard), rejected (lines of an N-Triples or N-Quads
    file that cannot be read), seconds, and error: None, or why a build would stop at this file."""
    import time

    out = []
    for f in sources(source, format, base, graph, strict, graph_files, _errors=True):
        item = {"path": f["path"], "format": f["format"], "graph": f["graph"], "bytes": os.path.getsize(f["path"]),
                "statements": 0, "lines": 0, "warnings": 0, "rejected": 0, "seconds": 0.0, "error": f["error"]}
        if f["error"] is None:
            t = time.perf_counter()
            try:
                item["statements"], item["lines"], item["warnings"], item["rejected"] = _core._count(
                    f["path"], f["format"], f["base"], f["strict"])
            except ValueError as e:
                item["error"] = str(e)
            item["seconds"] = time.perf_counter() - t
        out.append(item)
    return out


def _graph_name(graph):
    """A graph as the core names it: its IRI, or "" for the default graph (None, "" or "default")."""
    return "" if graph in (None, "", "default") else str(graph)


def update(db, add=None, remove_graphs=(), replace=False, out=None, graph=None, sample=200_000, sort_mb=512, format=None,
           base=None, strict=False, graph_files=True, method=None):
    """Change a database that exists: add files, take whole graphs out, or put new files in the place of a graph.

    db: the database folder. add: source files to add, as build() takes them (a file, a folder, a list, each with
    a graph of its own if wanted); graph, format, base, strict and graph_files are for them, as in build().
    remove_graphs: IRIs of named graphs whose statements are taken out; None or "default" names the default graph.
    replace: the graphs the added files go into are emptied first, so the files take the place of what was there
    (as CLEAR GRAPH and a load do in other stores).

    The database is not changed in place. The new one is built beside it, from the statements of the old one that
    stay and from the added files, and takes its place only when it is complete: a reader that has the old one
    open goes on reading it, and an error leaves the old one as it was. out: build the new database in this folder
    and leave the old one where it is.

    method: how the new database is made. "merge": the old database and a small one built from the added files
    are read forward together and the new one is written forward; nothing of the old one is sorted or looked up
    again, and little memory is used. "rebuild": the old database is a source of an ordinary build, which takes
    about the time and memory of building the whole database. None: by merging where that can be done, which is
    a database with named graphs of 100,000 statements or more that still has a named graph afterwards.

    The source files of the old database are not read again: they need not exist any more. Returns what build()
    returns, and: "method", "kept" (statements taken from the old database), "removed" (statements of it that were
    left out), "removed_graphs" and of those "missing_graphs" (named for removal but not in the database)."""
    if method not in (None, "merge", "rebuild"):
        raise ValueError('method is "merge", "rebuild" or None')
    db = os.path.abspath(os.path.expanduser(str(db)))
    try:
        with builtins.open(os.path.join(db, "meta.json"), encoding="utf-8") as f:
            meta = _json.load(f)
        with builtins.open(os.path.join(db, "prefixes.txt"), encoding="utf-8") as f:
            prefixes = [line for line in f.read().split("\n") if line]
    except (OSError, ValueError):
        raise ValueError("%s is not a database folder" % db) from None
    files = sources(add, format, base, graph, strict, graph_files) if add else []
    gone = {_graph_name(g) for g in ([remove_graphs] if isinstance(remove_graphs, str) or remove_graphs is None else remove_graphs)}
    if replace:
        gone |= {_graph_name(f["graph"]) for f in files}
    if not files and not gone:
        raise ValueError("nothing to change: give files to add, or graphs to take out")
    old = _core.Store(db)
    missing = sorted(g for g in gone if g and not replace and old.sparql("ASK { GRAPH <%s> { ?s ?p ?o } }" % g).find("true") < 0)
    del old
    if out is not None:
        target = os.path.abspath(os.path.expanduser(str(out)))
        if os.path.lexists(target):
            raise ValueError("%s exists already" % target)
    else:
        # beside the old one, so that putting it in place is a change of name and not a copy
        target = os.path.join(os.path.dirname(db), ".%s.new-%d" % (os.path.basename(db), os.getpid()))
        _shutil.rmtree(target, ignore_errors=True)
    load = int(meta.get("load", 1))
    result = added = None
    try:
        if method != "rebuild":
            # the added files become a small database of their own, laid out to fit the old one; then the two are merged
            small = target + ".added"
            _shutil.rmtree(small, ignore_errors=True)
            try:
                if files:
                    added = _core.build([(f["path"], f["format"], f["base"], f["graph"], f["strict"], []) for f in files],
                                        small, prefixes, load, sort_mb, db)
                result = _core.merge(db, small if files else None, sorted(gone), target, sort_mb)
            finally:
                _shutil.rmtree(small, ignore_errors=True)
            if result is None and method == "merge":
                raise ValueError("this change is not one that is made by merging: the database needs named graphs, "
                                 "before and after, and 100,000 statements or more")
        if result is not None:
            result["method"] = "merge"
            kept, by_file = result["files"][0][1], (added["files"] if added else [])
            if added:
                for key in ("lines", "repeated", "warning_count"):
                    result[key] += added[key]
                result["rejected"], result["warnings"] = added["rejected"], added["warnings"]
                result["seconds"] = [("build of the added files", sum(v for _, v in added["seconds"]))] + result["seconds"]
            seconds_old = sum(v for _, v in result["seconds"])
        else:
            if files:
                known = set(prefixes)
                prefixes = prefixes + [p for p in find_prefixes(files, sample) if p not in known]
            result = _core.build([(db, "database", None, None, False, sorted(gone))]
                                 + [(f["path"], f["format"], f["base"], f["graph"], f["strict"], []) for f in files],
                                 target, prefixes, load, sort_mb)
            result["method"] = "rebuild"
            kept, by_file, seconds_old = result["files"][0][1], result["files"][1:], result["files"][0][4]
        if out is None:
            aside = os.path.join(os.path.dirname(db), ".%s.old-%d" % (os.path.basename(db), os.getpid()))
            _shutil.rmtree(aside, ignore_errors=True)
            os.rename(db, aside)
            try:
                os.rename(target, db)
            except OSError:
                os.rename(aside, db)
                raise
            _shutil.rmtree(aside, ignore_errors=True)
    except BaseException:
        if out is None:
            _shutil.rmtree(target, ignore_errors=True)
        raise
    result["prefix_list"] = list(prefixes)
    result["kept"], result["removed"] = kept, int(meta.get("quads", kept)) - kept
    result["removed_graphs"] = sorted(g or "default" for g in gone)
    result["missing_graphs"] = missing
    result["format"] = "database" if not files else "several"
    result["files"] = [{"path": db, "format": "database", "graph": None, "lines": 0, "statements": kept, "rejected": 0,
                        "warnings": 0, "seconds": seconds_old}] + [
        {"path": f["path"], "format": f["format"], "graph": f["graph"], "lines": lines, "statements": statements,
         "rejected": rejected, "warnings": warnings, "seconds": seconds}
        for f, (lines, statements, rejected, warnings, seconds) in zip(files, by_file)]
    return result


def sparql_update(db, text, timeout=None, max_memory_mb=None, sort_mb=512, load_files=True, using_graphs=None,
                  using_named_graphs=None):
    """Do a SPARQL 1.1 Update request on a database: INSERT DATA, DELETE DATA, DELETE and INSERT with WHERE,
    DELETE WHERE, CLEAR, DROP, CREATE, ADD, MOVE, COPY and LOAD of a file; several operations set apart by ";".

    db: the database folder. Returns a list with a dict for each operation, in their order: operation, removed,
    added (statements that were not there before), statements (of the database after it), seconds, method ("merge",
    "rebuild", or "none" when the operation changed nothing).

    The operations are done in their order, each seeing what those before it did, and
    the new database takes the place of the old one when the last is done. An error leaves the database as it was.
    A database that is open (open(), or a server) goes on reading the old one; open it again to see the change.

    A statement is not changed in place: each operation that changes something writes the database once more, in
    one pass (by merging where that can be done). So an operation costs about as much on one statement as on a
    million; put many statements into one operation, not one into each.

    What WHERE sees is what a query sees: the default graph is every graph of the database together, unless USING
    or WITH say otherwise. What a template writes is what it says: a triple outside GRAPH goes to the default
    graph itself (to the graph of WITH when there is one), and DELETE of a triple outside GRAPH takes it from
    there only, not from the named graphs.

    CLEAR and DROP do the same: a graph is there as long as it holds a statement. CREATE does nothing. LOAD reads a
    file of this machine (file:///folder/name.ttl, also .nt .nq .trig .rdf .owl, each with .gz); nothing is
    fetched from the network. load_files=False refuses LOAD. timeout and max_memory_mb: the limits of each WHERE,
    as for a query. using_graphs, using_named_graphs: the dataset of every WHERE, for a request that names none
    with USING or WITH (the SPARQL Protocol's using-graph-uri and using-named-graph-uri)."""
    return _core.sparql_update(str(db), text, timeout, max_memory_mb, int(sort_mb), bool(load_files),
                               list(using_graphs or []), list(using_named_graphs or []))


def check_update(text):
    """Read a SPARQL 1.1 Update request without doing it: the number of its operations. ValueError says what is
    wrong, and where."""
    return _core.check_update(text)


def dump(db, target, graphs=None, format=None):
    """Write the statements of a database to a file.

    format: "nquads" (the default: N-Quads lines, N-Triples lines for the default graph) or "trig", which say
    which graph a statement is in; "ntriples", "turtle", "rdfxml" or "jsonld", which do not.
    graphs: only these graphs, by IRI; None or "default" in the list names the default graph. None: everything;
    in a format without graphs each triple is then written once, however many graphs have it.

    Nothing is changed on the way: a literal keeps its text, a blank node its label. What a format cannot say is
    an error and leaves no file: RDF/XML cannot name a predicate whose IRI does not end in a name, and cannot hold
    most control characters. Returns the number of statements written."""
    if graphs is not None:
        graphs = [_graph_name(g) for g in ([graphs] if isinstance(graphs, str) else graphs)]
    return _core.dump(str(db), str(target), graphs, format)
