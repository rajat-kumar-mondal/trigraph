<!-- Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later -->
# TriGraph: how a database is changed without building it again

TriGraph keeps everything sorted, which makes queries fast and changes hard: one new term shifts the place of
every term after it. This note describes how a database is changed all the same, in one pass over its files,
without building it again.

It applies to `update`, to SPARQL Update and to a change at `/data`. The code is `src/builder/merge.rs`. The
storage it works on is described in [trigraph-design.md](trigraph-design.md).

## Why

The plain way to change a database is to build it again, with the old one as a source beside the new files. That
costs about half a build and all of a build's memory. Merging changes a database in one pass over its files,
with memory for a few arrays of numbers. One rule has to be kept: a graph that is emptied and filled again in
one step keeps its first-seen number.

## What makes it possible

1. Every role's registry is stored in sorted order (datatype, then value), and a term's ID is its datatype and its
   rank in that order.
2. So when terms are added or dropped, an old term's new rank is its old rank shifted, and the shift only grows
   along the registry: the way from old ranks to new ranks keeps their order.
3. Every table is sorted by IDs or by ranks. A sorted table whose numbers are replaced through such a way is still
   sorted. Two sorted tables are joined by reading both forward.

So nothing has to be sorted again and no text has to be looked up by a hash: the old database (O) and a small
database built from the new files (D, the delta) are read forward together and the new one (N) is written forward.

## Steps

1. Before: D is built from the added files by the ordinary builder, with O's prefix list, with O's datatypes first
   in its datatype list, and with blank node labels numbered after O's (`fN.`). Then, in time that grows with the
   change only:
   - the graph numbers of N (the Lists name a graph by the number it got when first seen): O's stay, new graphs
     get numbers after O's highest;
   - R, the triples that leave the union of all graphs: those of the removed graphs that are in no graph that
     stays (asked through the subject's List and the graph table); kept twice, in the order of table 2 and of
     table 3;
   - the statements of D that O already has in the same graph (counted once in N: the Lists are corrected by them).
2. Registries. All four roles of O and of D are read forward at once, eight readers, always taking the smallest
   term. A term of O is alive in a role when its List still has a graph that stays. For each term that comes out:
   it gets the next place in every role it is alive in; `data`, `dataoff`, `prefix`, `number`, `roles`, `lists`,
   `listoff` are written; the ways O-place to N-place and D-place to N-place are kept (4 bytes a term); a term in
   two or more roles gives its cross rows.
3. From the number of terms of each datatype: `bynumoff`, the width of IDs, and the cross files.
4. Text index: for each trigram the entries of O (through the way, the dead ones dropped) and of D, joined.
5. Tables, each O minus R joined with D, forward:
   - table 2 by (subject, predicate, object); the keys that die are noted for table 1;
   - table 3 by (predicate, object, subject); the way from old keys to new keys is kept for table 4;
   - table 4 by (object, predicate), through that way;
   - table 1 by (predicate, subject), minus the noted keys;
   - the graph table by (graph, subject, predicate, object), without the removed graphs.
6. `meta.json`, `datatypes.txt`, `prefixes.txt`, and the pair counts read off the finished tables.

## When the merge is not used

The database is built again instead when O has no named graphs, when N would have none, or when O is small
(under 100,000 statements, where a build takes less than a second).

## How it is checked

The same change is made both ways, by the merge and by a build with the old database as a source. Compared: every file, byte for byte, where the tables, the cross files and the text index
must be the same; the counts; and the answer text of 622 queries. On a large database, where a rebuild
numbers the datatypes anew and the bytes differ, the statements themselves: the same number of lines in the two
dumps and the same sum over the hashes of all lines. A second check compares every change, made by merge, with
a database built from scratch. The scripts of both checks are not in this repository.

---

Copyright (c) 2026 Rajat Kumar Mondal. Part of TriGraph, free software under the GNU Affero General Public License, version 3 or later.
