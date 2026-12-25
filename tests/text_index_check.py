# Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later
"""Check the text index: every CONTAINS / STRSTARTS / STRENDS / REGEX answer equals a plain Python check of all labels."""
import json, random, re, sys, tempfile, time
import trigraph

random.seed(7)
words = ["Dublin", "Supplement", "Nyctalus", "GBBHF", "noctula", "Straße", "ÅSA", "Ωmega", "data", "Bank", "x"]
labels = {}
with tempfile.TemporaryDirectory() as d:
    src = d + "/t.nt"
    with open(src, "w") as f:
        for i in range(5000):
            lab = " ".join(random.choice(words) + random.choice(["", "s", "-1", "ing"]) for _ in range(random.randint(1, 4)))
            lang = random.choice(["", "@en", "@DE"])
            labels[i] = lab
            f.write('<http://example.org/s%d> <http://example.org/label> "%s"%s .\n' % (i, lab, lang))
            f.write('<http://example.org/s%d> <http://example.org/n> "%d"^^<http://www.w3.org/2001/XMLSchema#integer> .\n' % (i, i))
    r = trigraph.build(src, d + "/db")
    st = trigraph.open(d + "/db")
    checks = [("CONTAINS(?l, \"%s\")", lambda l, x: x in l), ("STRSTARTS(?l, \"%s\")", lambda l, x: l.startswith(x)),
              ("STRENDS(?l, \"%s\")", lambda l, x: l.endswith(x)),
              ("REGEX(?l, \"%s\", \"i\")", lambda l, x: x.lower() in l.lower()),
              ("REGEX(?l, \"%s\")", lambda l, x: x in l)]
    bad = 0
    for piece in ["Dub", "Dublin", "upplem", "nyctalus", "GBBHF", "aße", "åsa", "Ωme", "ings", "Bank-1", "zzz", "Ba"]:
        for fmt, py in checks:
            q = "SELECT ?s WHERE { ?s <http://example.org/label> ?l FILTER(%s) }" % (fmt % piece)
            got = {b["s"]["value"] for b in json.loads(st.sparql(q))["results"]["bindings"]}
            want = {"http://example.org/s%d" % i for i, l in labels.items() if py(l, piece)}
            if got != want:
                bad += 1
                print("MISMATCH", fmt % piece, len(got), len(want))
    q = 'SELECT ?s WHERE { ?s <http://example.org/label> ?l FILTER(REGEX(?l, "^Dub.in s?Bank", "i")) }'
    got = {b["s"]["value"] for b in json.loads(st.sparql(q))["results"]["bindings"]}
    want = {"http://example.org/s%d" % i for i, l in labels.items() if re.search("^Dub.in s?Bank", l, re.I)}
    print("regex with . ^ ? :", got == want, len(got))
    print("text grams:", r.get("text_grams", "?"), "checks failed:", bad)
