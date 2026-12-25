# Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later
"""Check the gzip reader on damaged files: every one must be unpacked right or refused, never crash or hang.

    python gzip_check.py [COUNT] [SEED]            (default: 6000 files, seed 20261214)

Six small gzip files are packed here by Python's zlib in different ways (the best and the fast setting, the fixed
codes, stored blocks, text with noise, codes only). Each round takes one and damages it at random: bits turned,
the end cut off, a piece overwritten, or a piece of the file put in a second time. Python's own gzip says what
the right answer is. TriGraph's reader must give the same bytes when Python reads the file, and refuse it when
Python refuses it. A file whose first two bytes no longer say gzip is no gzip file to TriGraph: it is handed on
as it is, for the reader of the format to judge.
"""
import gzip
import os
import random
import sys
import tempfile
import time
import zlib

from trigraph import _core

count = int(sys.argv[1]) if len(sys.argv) > 1 else 6000
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 20261214)
text = ("".join("<http://example.org/s%d> <http://example.org/p> \"value %d\" .\n" % (i, i * 7919 % 1000) for i in range(3000))).encode()
noise = bytes(random.randrange(256) for _ in range(20000))


def pack(data, level, strategy):
    c = zlib.compressobj(level, zlib.DEFLATED, 31, 9, strategy)
    return c.compress(data) + c.flush()


seeds = [pack(text, 9, zlib.Z_DEFAULT_STRATEGY), pack(text, 1, zlib.Z_DEFAULT_STRATEGY), pack(text[:5000], 9, zlib.Z_FIXED),
         pack(noise, 0, zlib.Z_DEFAULT_STRATEGY), pack(text + noise + text, 6, zlib.Z_DEFAULT_STRATEGY), pack(text, 9, zlib.Z_HUFFMAN_ONLY)]
right = refused = passed = 0
wrong = []
t0 = time.time()
with tempfile.TemporaryDirectory(prefix="trigraph-gzip-check-") as work:
    src, dst = os.path.join(work, "damaged.gz"), os.path.join(work, "out")
    for n in range(count):
        data = bytearray(random.choice(seeds))
        kind = n % 4
        if kind == 0:
            for _ in range(random.randint(1, 4)):
                data[random.randrange(len(data))] ^= 1 << random.randrange(8)
        elif kind == 1:
            del data[random.randrange(len(data)):]
        elif kind == 2:
            at = random.randrange(len(data))
            data[at:at + random.randint(1, 40)] = bytes(random.randrange(256) for _ in range(random.randint(0, 60)))
        else:
            at = random.randrange(10, len(data))
            data[at:at] = data[random.randrange(len(data)):][:random.randint(1, 300)]
        data = bytes(data)
        with open(src, "wb") as f:
            f.write(data)
        if data[:2] != b"\x1f\x8b":
            want, how = data, "handed on"            # no gzip file any more
        else:
            try:
                want, how = gzip.decompress(data), "unpacked"
            except Exception:  # noqa: BLE001
                want, how = None, "refused"
        try:
            _core._gunzip(src, dst)
            with open(dst, "rb") as f:
                got = f.read()
        except ValueError:
            got = None
        if got != want:
            wrong.append("file %d (damage %d): Python's gzip: %s; TriGraph: %s" % (
                n, kind, how, "refused" if got is None else "gave %d bytes" % len(got)))
        elif how == "unpacked":
            right += 1
        elif how == "refused":
            refused += 1
        else:
            passed += 1
for w in wrong[:20]:
    print("WRONG " + w)
print("%d damaged files: %d refused as Python's gzip refuses them, %d unpacked to the same bytes, %d no gzip file any more "
      "and handed on, %d wrong, %.1f s" % (count, refused, right, passed, len(wrong), time.time() - t0))
sys.exit(1 if wrong else 0)
