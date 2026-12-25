# Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later
"""Make the Gene Ontology example of the package (python/trigraph/examples/go-glyco.nt.gz) from a GO release.

    python tests/make_go_example.py GO-BASIC.OWL OUT.nt.gz

The example is the glycobiology part of the Gene Ontology: every term below the six branches named in ROOTS, every
term above them up to the three top terms, and for each such term its statements whose object is an IRI or a
literal (name, definition, synonyms, identifiers, cross references, parent terms). Statements with blank nodes
(axiom annotations, part_of restrictions) are left out. The statements about the ontology itself (its title,
version and licence) and the names of the properties used are added, so the file says where it comes from.

TriGraph builds the release and answers the queries below; their answers are sorted and written gzipped with a
fixed time stamp, so the same release gives the same file, byte for byte. The Gene Ontology is under CC BY 4.0.
"""
import gzip
import os
import shutil
import sys
import tempfile

import trigraph

ROOTS = ["GO_0009100",    # glycoprotein metabolic process
         "GO_0006664",    # glycolipid metabolic process
         "GO_0009311",    # oligosaccharide metabolic process
         "GO_0006022",    # aminoglycan metabolic process
         "GO_0016757",    # glycosyltransferase activity
         "GO_0016798"]    # hydrolase activity, acting on glycosyl bonds
PREFIXES = ("PREFIX rdfs: <http://www.w3.org/2000/01/rdf-schema#> PREFIX owl: <http://www.w3.org/2002/07/owl#> "
            "PREFIX obo: <http://purl.obolibrary.org/obo/> ")
BELOW = ("SELECT DISTINCT ?c WHERE { VALUES ?root { %s } ?c rdfs:subClassOf* ?root . "
         "FILTER NOT EXISTS { ?c owl:deprecated true } }" % " ".join("obo:" + r for r in ROOTS))
PARENTS = "SELECT DISTINCT ?p WHERE { VALUES ?c { %s } ?c rdfs:subClassOf ?p . ?p a owl:Class }"
STATEMENTS = "CONSTRUCT { ?x ?p ?o } WHERE { VALUES ?x { %s } ?x ?p ?o . FILTER(!isBlank(?o)) }"
PROPERTY_NAMES = "CONSTRUCT { ?p rdfs:label ?l } WHERE { VALUES ?p { %s } ?p rdfs:label ?l }"
ONTOLOGY = "CONSTRUCT { ?g ?p ?o } WHERE { ?g a owl:Ontology ; ?p ?o . FILTER(!isBlank(?o)) }"
# The terms above are found one step at a time. "?c rdfs:subClassOf* ?x" with ?c bound by the pattern before it ran
# over 60 s; one step at a time takes well under a second.


def column(text):
    return [line.split("\t")[0] for line in text.splitlines()[1:] if line.strip()]


def batches(items, size=400):
    items = sorted(items)
    for i in range(0, len(items), size):
        yield " ".join(items[i:i + size])


def main():
    source, out = sys.argv[1], sys.argv[2]
    work = tempfile.mkdtemp(prefix="go-example-")
    try:
        db = os.path.join(work, "go")
        built = trigraph.build(source, db)
        store = trigraph.open(db)
        ask = lambda q, f: store.sparql(PREFIXES + q, format=f)
        terms = set(column(ask(BELOW, "tsv")))
        frontier = set(terms)
        while frontier:
            found = set()
            for chunk in batches(frontier):
                found.update(column(ask(PARENTS % chunk, "tsv")))
            frontier = found - terms
            terms |= found
        lines = set()
        for chunk in batches(terms):
            lines.update(line for line in ask(STATEMENTS % chunk, "ntriples").splitlines() if line.strip())
        used = {line.split(" ", 2)[1] for line in lines}
        for chunk in batches(used):
            lines.update(line for line in ask(PROPERTY_NAMES % chunk, "ntriples").splitlines() if line.strip())
        lines.update(line for line in ask(ONTOLOGY, "ntriples").splitlines() if line.strip())
    finally:
        shutil.rmtree(work, ignore_errors=True)
    data = ("\n".join(sorted(lines)) + "\n").encode("utf-8")
    with open(out, "wb") as raw, gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0, compresslevel=9) as f:
        f.write(data)
    print("release statements: %d; terms: %d; example statements: %d; %d bytes, %d bytes packed" % (
        built["quads"], len(terms), len(lines), len(data), os.path.getsize(out)))


if __name__ == "__main__":
    main()
