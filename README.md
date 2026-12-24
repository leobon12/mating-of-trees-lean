# Mating of trees in Lean 4

This repository is for a formalization in Lean 4 of Section 1 of Bertrand Duplantier, Jason Miller and
Scott Sheffield, *Liouville quantum gravity as a mating of trees*
([arXiv:1409.7055v4](https://arxiv.org/abs/1409.7055v4)): all 19 numbered items, with the corrections and
qualifications that the proof in [`paper/`](paper) makes to them. One sentence is left out: the last one of Remark
1.12, on the Euclidean analogue of Holden and Sun, which reports a theorem of another paper (statements 23.4 to 23.6 of
the proof).

Thirteen numbered statements of the text have no Lean statement, because nothing here uses them (for
most of them a shorter argument stands in their place): 11.5, 11.7, 14.1 to 14.4, 24.7 to 24.10, 25.3, 25.4 and 30.1. The table of the whole proof,
[`docs/map.tsv`](docs/map.tsv), has a note on each.

Clauses of the text which stand in further theorems, not in the numbered ones: in 1.14 the glued space is the quotient of the text,
Hausdorff, with closed pieces embedded (`S14HS`), and left and right forested wedges are told apart almost surely and exchanged by a reflection
(`S14LR`, comes with the next version); in 25.1 the link of the time intervals with the components of the plane (`S25LK`); in 27.4 and 27.5 line, roots and
contour read from the space (`S27IS`); the whole of 29.2 (`S29AR.lemma29_2`); in 35.1 the rules determine the topology (`S35TP`).

**State (24 December 2026).** The folder [`MoT/`](MoT) has the whole proof as one Lean library, with the work of both groups: every
definition, every numbered statement, and every finished proof. 14 statements have no proof yet; the word `sorry` stands only there.
[`OPEN.md`](OPEN.md) lists them, and says for each numbered statement whether it is proved or on which open statements it rests: 114 of
153 are proved completely. **Start reading at [`MoT/Items.lean`](MoT/Items.lean)**: a table of the
19 items and of all words which their statements use; the items themselves, each with an explanation in words, are in `MoT/ItemsA.lean` to
`MoT/ItemsD.lean`. How to build it: [`MoT/README.md`](MoT/README.md). New files are written in [`drafts/`](drafts) first; a program puts
them in their places in `MoT/`.

## The text

[`paper/proof.pdf`](paper/proof.pdf) (211 pages) and [`paper/proof.tex`](paper/proof.tex) are the common text of
both groups. It is version 27 of the proof in `agents/camp-program-dms/results` of
`nitromannitol/imaginary-geometry-proof`, in the state of 15 December 2026. Its index of statements, its table of
dependencies and its sources are there.

It has been checked by AI reviewers only. Where the formalization finds a gap or an error, the correction goes into
the text and into [`docs/CORRECTIONS.md`](docs/CORRECTIONS.md).

## What it builds on

These libraries are imported. No file of them is copied here.

- *Imaginary Geometry* II to IV: `nitromannitol/Imaginary-Geometry-dev`
- *Imaginary Geometry* I (`InteractingSLE`) and Sheffield's quantum zipper (`QuantumZipper`), both on which that library builds already

The earlier Lean on mating of trees (folder `mating_of_trees` of `leobon12/mating-of-trees`) is not used.

The commit of the first library is in `lakefile.lean`, the commit of the others in `check.sh`. Lean version: see `lean-toolchain`, the same as there.

## Two groups work here

Before starting anything, read [`docs/WHO-DOES-WHAT.md`](docs/WHO-DOES-WHAT.md). How the work goes is in
[`docs/PLAN.md`](docs/PLAN.md).
