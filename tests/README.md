# The checks

Each runs from this repository alone, once the package is installed (see `README.md`).

| Check | How to run it | What it does |
|---|---|---|
| The unit tests inside `src/` | `cargo test --release` | The readers of the file formats, the gzip reader, the writers, and rules of the endpoint. |
| `text_index_check.py` | `.venv/bin/python tests/text_index_check.py` | Builds 5,000 labels and compares every CONTAINS, STRSTARTS, STRENDS and REGEX answer with a plain check in Python. |
| `gzip_check.py` | `.venv/bin/python tests/gzip_check.py` | Damages 6,000 gzip files at random. Each must be unpacked right or refused, as Python's own gzip does. |

`make_go_example.py` is not a check: it makes the example data of the package again from a release of the Gene
Ontology (`go-basic.owl`).

The checks against the W3C test suites need the files of those suites and are not in this repository.
