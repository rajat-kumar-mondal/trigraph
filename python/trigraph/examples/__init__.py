# Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later
"""Example data: two small files that come with the package, and public data that is fetched only on request.

    trigraph.examples.build("go-glyco", "go-db")        # build an example that comes with the package
    trigraph.examples.fetch("go", "downloads")          # fetch public data; returns the path of the file

From the command line: python -m trigraph example list | build NAME DB | fetch NAME FOLDER [--build DB] [--yes]

Each data set keeps its own licence. Its credit is in EXAMPLES and DOWNLOADS, in NOTICE, and printed by the
command line.
"""
import bz2
import hashlib
import os
import shutil
import urllib.request

HERE = os.path.dirname(os.path.abspath(__file__))

EXAMPLES = {
    "go-glyco": {
        "file": "go-glyco.nt.gz",
        "title": "Gene Ontology, the glycobiology part: 993 terms, 13,805 statements, release 2026-07-26",
        "credit": "Gene Ontology Consortium, release 2026-07-26, http://geneontology.org. CC BY 4.0, "
                  "https://creativecommons.org/licenses/by/4.0/. The terms below glycoprotein, glycolipid, "
                  "oligosaccharide and aminoglycan metabolic process, glycosyltransferase activity and glycosyl "
                  "hydrolase activity, the terms above them, and their names, definitions, synonyms and "
                  "references, taken from go-basic.owl without change (tests/make_go_example.py).",
    },
    "design": {
        "file": "example.nq",
        "title": "The five statements of the design note's figure: cities, a country, two named graphs",
        "credit": "Made for TriGraph. AGPL-3.0-or-later.",
    },
}

DOWNLOADS = {
    "go": {
        "url": "https://current.geneontology.org/ontology/go-basic.owl",
        "file": "go-basic.owl",
        "size": "about 118 MB",
        "title": "Gene Ontology, the whole ontology, latest release (RDF/XML)",
        "credit": "Gene Ontology Consortium, http://geneontology.org. CC BY 4.0, "
                  "https://creativecommons.org/licenses/by/4.0/.",
    },
    "chebi": {
        "url": "https://ftp.ebi.ac.uk/pub/databases/chebi/ontology/chebi_lite.owl",
        "file": "chebi_lite.owl",
        "size": "about 184 MB",
        "title": "ChEBI, chemical entities of biological interest, lite ontology, latest release (RDF/XML)",
        "credit": "ChEBI, EMBL-EBI, https://www.ebi.ac.uk/chebi. CC BY 4.0, "
                  "https://creativecommons.org/licenses/by/4.0/.",
    },
    "wikidata": {
        "url": "https://zenodo.org/records/4035223/files/wikidata-wcg-filtered.nt.bz2?download=1",
        "file": "wikidata-wcg-filtered.nt.bz2",
        "size": "594 MB, 9.9 GB unpacked",
        "md5": "a11b29999983209cfc5fad6f9f439b82",
        "unpack": "wikidata-wcg-filtered.nt",
        "title": "Wikidata as in the Wikidata Graph Pattern Benchmark: 81 million statements (N-Triples)",
        "credit": "Hogan, Riveros, Rojas, Soto, the Wikidata Graph Pattern Benchmark (ISWC 2019), "
                  "https://doi.org/10.5281/zenodo.4035223. CC BY 4.0. The data is from Wikidata, CC0.",
    },
}


def names():
    """The names of the examples that come with the package, then the names of the data that can be fetched."""
    return sorted(EXAMPLES), sorted(DOWNLOADS)


def path(name):
    """The path of an example that comes with the package."""
    if name not in EXAMPLES:
        raise ValueError("unknown example %r: %s" % (name, ", ".join(sorted(EXAMPLES))))
    return os.path.join(HERE, EXAMPLES[name]["file"])


def build(name, out_dir, **options):
    """Build an example that comes with the package into the database folder out_dir. Options as for build()."""
    from trigraph import build as _build
    return _build(path(name), out_dir, **options)


def fetch(name, folder, progress=None):
    """Fetch public data into folder and return the path of the file to build. A file that is there already and
    whole is used again. The download goes to NAME.part first and gets its name only when it is complete and its
    checksum, where one is published, is right. progress: called with (bytes so far, bytes in all or None)."""
    if name not in DOWNLOADS:
        raise ValueError("unknown data %r: %s" % (name, ", ".join(sorted(DOWNLOADS))))
    d = DOWNLOADS[name]
    os.makedirs(folder, exist_ok=True)
    target = os.path.join(folder, d["file"])
    if not os.path.exists(target):
        from trigraph import __version__
        part = target + ".part"
        request = urllib.request.Request(d["url"], headers={"User-Agent": "TriGraph/" + __version__})
        digest = hashlib.md5()
        with urllib.request.urlopen(request, timeout=60) as answer, open(part, "wb") as out:
            total = answer.headers.get("Content-Length")
            total = int(total) if total and total.isdigit() else None
            done = 0
            while True:
                block = answer.read(1 << 20)
                if not block:
                    break
                out.write(block)
                digest.update(block)
                done += len(block)
                if progress:
                    progress(done, total)
        if total is not None and done != total:
            os.remove(part)
            raise OSError("the download of %s stopped at %d of %d bytes" % (d["file"], done, total))
        if d.get("md5") and digest.hexdigest() != d["md5"]:
            os.remove(part)
            raise OSError("%s has the MD5 %s, not the published %s" % (d["file"], digest.hexdigest(), d["md5"]))
        os.replace(part, target)
    if d.get("unpack"):
        plain = os.path.join(folder, d["unpack"])
        if not os.path.exists(plain):
            with bz2.open(target, "rb") as src, open(plain + ".part", "wb") as out:
                shutil.copyfileobj(src, out, 1 << 22)
            os.replace(plain + ".part", plain)
        return plain
    return target
