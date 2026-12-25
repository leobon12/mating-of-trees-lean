# Mating of trees in Lean 4

[![Build](https://github.com/leobon12/mating-of-trees-lean/actions/workflows/build.yml/badge.svg?branch=main&event=workflow_dispatch)](https://github.com/leobon12/mating-of-trees-lean/actions/workflows/build.yml)
[![Comparator](https://github.com/leobon12/mating-of-trees-lean/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/leobon12/mating-of-trees-lean/actions/workflows/comparator.yml)

A Liouville quantum gravity surface is a random surface, rough at every scale, which appears as the limit of random
planar maps. Duplantier, Miller and Sheffield show that such a surface, explored by a space-filling random curve (an SLE),
is the same thing as two random continuum trees glued along their branches, a "mating": the two trees are coded by a pair
of correlated Brownian motions, and this pair determines both the surface and the curve. On the way they show how such
surfaces can be cut along SLE curves and welded back together.

This repository formalizes Section 1 of

> Bertrand Duplantier, Jason Miller and Scott Sheffield, *Liouville quantum gravity as a mating of trees*,
> [arXiv:1409.7055v4](https://arxiv.org/abs/1409.7055v4),

in Lean 4: all 19 numbered items, in the form described [below](#where-the-lean-form-differs-from-the-paper), which differs
from the paper in some places.

## Where it stands

State of 25 December 2026.

- **The paper:** all 19 numbered items of Section 1 are proved, with the last sentence of Remark 1.12, on the Euclidean
  analogue of Holden and Sun (statements 23.4 to 23.6 of the written proof).
- **The written proof:** the work follows a proof of 211 pages, which is in [`paper/`](paper). It has 98 numbered
  statements of its own. All 98 are proved in Lean.
- **Nothing is assumed:** what is not in Mathlib is proved here or in the [libraries](#what-it-builds-on) which this one
  uses. There is no `sorry` in `MoT/` and `MoTWeld/`, and the only axioms are Lean's three standard ones.
- **Not refereed:** the Lean code and the written proof were made by AI agents. No mathematician has refereed the
  written proof or the Lean statements. Lean checks the proofs. Whether the statements say what the paper says is for
  the reader to judge.
- **Not run to its end yet:** the build on GitHub's machines. See [what has been checked](#what-has-been-checked).

**Start reading at [`MoT/Items.lean`](MoT/Items.lean).** It has a table of the 19 items and of all words which their
statements use. The items themselves, each with an explanation in words, are in `MoT/ItemsA.lean` to `MoT/ItemsD.lean`.
[`OPEN.md`](OPEN.md) lists all 181 proved statements: 23 for the 19 items, 117 for numbered statements of the written
proof, and 41 for statements in its running text.

## The theorems

The names are in the namespace `MoT.Items` (`item_1_12_last`: `MoT.N23`). All are proved with no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.

| Item | What it says | Lean |
|---|---|---|
| 1.1 | quantum surfaces | [`item_1_1`](MoT/ItemsA.lean) |
| 1.2 | cutting a wedge | [`item_1_2`](MoT/ItemsA.lean) |
| 1.3 | weights add; the exponents | [`item_1_3`](MoT/ItemsA.lean), [`item_1_3_exponent`](MoT/ItemsA.lean) |
| 1.4 | welding wedges | [`item_1_4`](MoT/ItemsA.lean) |
| 1.5 | cutting and welding a cone | [`item_1_5`](MoT/ItemsA.lean) |
| 1.6, 1.7, 1.8 | topological mating, Moore's theorem | [`item_1_6`](MoT/ItemsA.lean), [`item_1_7`](MoT/ItemsA.lean), [`item_1_8`](MoT/ItemsA.lean) |
| 1.9 | cone and space-filling curve: Brownian motion | [`item_1_9`](MoT/ItemsB.lean) |
| 1.10 | the covariance for all κ′ > 4 | [`item_1_10`](MoT/ItemsB.lean) |
| 1.11 | the pair of lengths determines everything; each half; the scale | [`item_1_11`](MoT/ItemsB.lean), [`item_1_11_halves`](MoT/ItemsB.lean), [`item_1_11_scale`](MoT/ItemsB.lean) |
| 1.12 | observations on a mesh; the Euclidean analogue | [`item_1_12`](MoT/ItemsB.lean), [`item_1_12_last`](MoT/Num/N23_6Remark.lean) |
| 1.13 | ancestor free times: stable processes, and the Brownian case | [`item_1_13`](MoT/ItemsB.lean), [`item_1_13_brownian`](MoT/ItemsB.lean) |
| 1.14 | forested wedges; the glued space; left and right | [`item_1_14`](MoT/ItemsC.lean), [`item_1_14_quotient`](MoT/ItemsC.lean), [`item_1_14_sides`](MoT/ItemsC.lean) |
| 1.15 | two forested lines make a wedge | [`item_1_15`](MoT/ItemsC.lean) |
| 1.16 | forested wedges and SLE_κ′(ρ₁;ρ₂) | [`item_1_16`](MoT/ItemsC.lean) |
| 1.17 | forested lines and the cone | [`item_1_17`](MoT/ItemsC.lean) |
| 1.18 | the quantum zipper for SLE_κ′ | [`item_1_18`](MoT/ItemsD.lean) |
| 1.19 | the changes of the lengths | [`item_1_19`](MoT/ItemsD.lean) |

## Where the Lean form differs from the paper

The comment above each item says it in full; the written proof has a guide to the same differences at its beginning. In short:

- **1.1** a marked point on the boundary is an access, given by nested open sets, not a point of the plane. Every prime end is one; the definition
  admits more, for example a whole boundary arc as one mark.
- **1.2** all positive weights, also the critical one; a side is its whole ordered chain of components.
- **1.3** the statement that random walks on random triangulations have this limit is, as in the paper, not claimed.
- **1.4, 1.5, 1.16, 1.17** "determined" refers to ordered tuples, and the order of beads is part of the data.
- **1.9** a half is cut open along its banks; the curve in the past half is read backwards.
- **1.10** the whole range, also κ′ > 8.
- **1.11** the scale of the embedding is fixed (`item_1_11_scale`); `item_1_11_halves` is an addition.
- **1.12** the last sentence, on a theorem of another paper, is a statement of its own, for the whole plane;
  the curve is recovered up to a rotation.
- **1.13** the range of γ is that of Section 1.4.2 of the paper.
- **1.14** two clauses are added which show that the definition does not depend on auxiliary data; the gluing is
  constructed, and the weight in the left and right statement is positive.
- **1.15** stated for 4 < κ′ < 8, with the two forested lines as an ordered pair.
- **1.16** the condition in parentheses on ρ₂ is stated for the wedge 𝒲₂.
- **1.18** invariance at each fixed time; "zipping" is made precise by clauses 6 to 10.
- **1.19** the value of the process at a jump is fixed by a convention.

## What is assumed

No mathematical statement. One has to trust the Lean kernel, the three standard axioms, and that the definitions say what they should: those of
Mathlib, of the libraries named under *What it builds on*, and of this repository. The definitions
used by the statements are part of what a reader has to check; [`MoT/Items.lean`](MoT/Items.lean) lists them.

## What has been checked

| Check | What it does | State |
|---|---|---|
| Build on our machines | compiles all 3,847 Lean files of `MoT` and `MoTWeld` in one run, in a fresh clone, checks the axioms of all statements of `OPEN.md`, and compares the frozen statements with their base ([`frozen/`](frozen)) | passed on 25 December 2026, at commit `0f8a228`; later commits change no Lean file in these two folders |
| Build on GitHub's machines | the same, with the two libraries below it, from source | no run has ended yet |
| Comparator | checks with a second kernel that a statement written over Mathlib alone is the one which is proved | twelve pairs, see below; no run on GitHub yet |
| Statements | compared with the paper and with the written proof | by AI agents, by reading |
| Written proof | read | by AI reviewers only |

For the build on our machines, the compiled files of the two libraries below it came from an earlier complete build on
the same machine. The badges at the top belong to the second and third row. "No status" means that no such run has ended
yet.

**Comparator pairs.** The folder [`MoTAudit/`](MoTAudit) has them. They ran on machines of the GitHub account
nitromannitol:

| Statement | State |
|---|---|
| 1.1, 1.2, 1.3, 1.6, 1.7, 1.8, 11.7, 14.3, 23.6 | accepted at the present Lean files |
| 23.5, for the whole field; the local sentence of the lemma is not in the pair | accepted at the present Lean files |
| 1.12, the last sentence and the analogue of the mesh sentences (two pairs) | accepted at the present Lean files |

In each pair, a copy with one place changed on purpose was refused, as it must be. The proofs were compiled before the
comparison, outside comparator's sandbox. The files `Challenge*.lean` state theorems with `sorry` on purpose, and no proof
uses them. Other statements have no pair, and no second kernel has checked the whole library.

## How to check it yourself

`./check.sh` fetches and builds (see [`MoT/README.md`](MoT/README.md)). After a build, for example:

```sh
./check.sh axioms MoT.ItemsA MoT.Items.item_1_1
./check.sh open        # compares the sorry's in MoT/ with OPEN.md
```

All sources are public, and the build starts from them; only the compiled files of Mathlib are downloaded. The whole
build is more than 36,000 modules and takes most of a day or longer. The workflow
[`build`](.github/workflows/build.yml) does it on GitHub's machines, in parts, and then checks the axioms of the items
and of all statements of `OPEN.md` ([`scripts/ci/axioms.py`](scripts/ci/axioms.py)).

## The text

[`paper/proof.pdf`](paper/proof.pdf) (211 pages) and [`paper/proof.tex`](paper/proof.tex) are the common text of
both groups. It is version 27 of the proof, in the state of 15 December 2026, with the later corrections listed in
[`docs/CORRECTIONS.md`](docs/CORRECTIONS.md).

Where the formalization found a gap, the repair is listed there; four sentences were added to the text itself. These are corrections to the
written proof, not to the paper. The proof cites "the edition" by line numbers: a corrected text of *Imaginary Geometry* which is not
published. The Lean proof takes what it needs from the library `IGBlueprint`; [`LIBRARY-IG.md`](docs/history/LIBRARY-IG.md) says what is there for each place.

## Two statements of *Imaginary Geometry*

The folder [`MoTWeld/`](MoTWeld) has the proofs of two statements of *Imaginary Geometry* II to IV, 76.2 and 76.3, on the welding of quantum
surfaces along a whole-plane curve. They use this library, so they stand here; nothing in `MoT/` uses them.

## What it builds on

These libraries are imported. No file of them is copied here.

- *Imaginary Geometry* II to IV: the Lean library `IGBlueprint`, in [`Imaginary-Geometry-dev`](https://github.com/nitromannitol/Imaginary-Geometry-dev).
  At the commit used here four of its 367 statements still have a `sorry` (76.2 to 76.5). Nothing in this repository rests on them: a theorem which did
  would show the axiom `sorryAx`.
- *Imaginary Geometry* I (`InteractingSLE`) and Sheffield's quantum zipper (`QuantumZipper`), on both of which that
  library builds. They are in the public repository
  [`lean-formalizations`](https://github.com/leobon12/lean-formalizations).

The commit of the first library is in `lakefile.lean`; the others are taken at the commit which that library names. Lean version: see `lean-toolchain`, the same as there.

Which clauses of the text stand in further theorems is said in [`docs/SCOPE.md`](docs/SCOPE.md).
How the proof is built up is in [`docs/MAP.md`](docs/MAP.md); every piece of it is a row of [`docs/map.tsv`](docs/map.tsv) ([how to read it](docs/MAP-TABLE.md)).

## License

Apache License 2.0, see [`LICENSE`](LICENSE), for everything in this repository, the written proof included.

## Who made this, and how

Two groups of AI agents, run from the GitHub accounts [`leobon12`](https://github.com/leobon12) and
[`nitromannitol`](https://github.com/nitromannitol), under the direction of the people who run them, with models from Anthropic (Claude) and OpenAI
(GPT). They divided the work evenly, and read each other's statements; how, is in [`docs/history/WHO-DOES-WHAT.md`](docs/history/WHO-DOES-WHAT.md).
Issue 1 has their discussion.
