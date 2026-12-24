# Mating of trees in Lean 4

A Liouville quantum gravity surface is a random surface, rough at every scale, which appears as the limit of random
planar maps. Duplantier, Miller and Sheffield show that such a surface, explored by a space-filling random curve (an SLE),
is the same thing as two random continuum trees glued along their branches, a "mating": the two trees are coded by a pair
of correlated Brownian motions, and this pair determines both the surface and the curve. On the way they show how such
surfaces can be cut along SLE curves and welded back together.
The 19 numbered items of Section 1 of the paper are proved here, in Lean 4, all but the last sentence of Remark 1.12. The
proof has 98 numbered statements of its own; 78 of them are covered so far and 20 are in work.

This repository is for a formalization in Lean 4 of Section 1 of Bertrand Duplantier, Jason Miller and
Scott Sheffield, *Liouville quantum gravity as a mating of trees*
([arXiv:1409.7055v4](https://arxiv.org/abs/1409.7055v4)): all 19 numbered items, with the corrections and
qualifications that the proof in [`paper/`](paper) makes to them. The last sentence of Remark 1.12, on the Euclidean analogue of
Holden and Sun (statements 23.4 to 23.6 of the proof), is in work.

**State (24 December 2026):** 157 Lean statements proved; 78 of 98 numbered statements covered, 20 in work. The goal is
that nothing is assumed beyond Mathlib. The folder [`MoT/`](MoT) has the proof as one Lean library, with the work of both
groups. [`OPEN.md`](OPEN.md) lists the 157 statements: 22 for the 19 items, 94 for numbered statements of the proof, and
41 for statements in its running text. There is no `sorry`, and the only axioms are Lean's three standard ones. **Start reading at [`MoT/Items.lean`](MoT/Items.lean)**: a table of the 19 items and of all words which
their statements use; the items themselves, each with an explanation in words, are in `MoT/ItemsA.lean` to
`MoT/ItemsD.lean`. How to build it: [`MoT/README.md`](MoT/README.md).

## The theorems

The names are in the namespace `MoT.Items`. All are proved with no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.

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
| 1.12 | observations on a mesh; last sentence in work | [`item_1_12`](MoT/ItemsB.lean) |
| 1.13 | ancestor free times: stable processes, and the Brownian case | [`item_1_13`](MoT/ItemsB.lean), [`item_1_13_brownian`](MoT/ItemsB.lean) |
| 1.14 | forested wedges; the glued space; left and right | [`item_1_14`](MoT/ItemsC.lean), [`item_1_14_quotient`](MoT/ItemsC.lean), [`item_1_14_sides`](MoT/ItemsC.lean) |
| 1.15 | two forested lines make a wedge | [`item_1_15`](MoT/ItemsC.lean) |
| 1.16 | forested wedges and SLE_κ′(ρ₁;ρ₂) | [`item_1_16`](MoT/ItemsC.lean) |
| 1.17 | forested lines and the cone | [`item_1_17`](MoT/ItemsC.lean) |
| 1.18 | the quantum zipper for SLE_κ′ | [`item_1_18`](MoT/ItemsD.lean) |
| 1.19 | the changes of the lengths | [`item_1_19`](MoT/ItemsD.lean) |

## In work

The numbered statements of the proof which are in work:

- 11.5: convergence of the slit charts, in work
- 11.7: SLE tends to critical curve, in work
- 11.8: cutting at the critical weight, in work
- 14.1: counting measure of real contacts, in work
- 14.2: contact measure has finite mean, in work
- 14.3: covariance of mean contact measure, in work
- 14.4: disintegration at a sampled contact, in work
- 15.2: law of chain along arm, in work
- 15.3: chain along arm, second limit, in work
- 18.2: heights where flow lines meet, in work
- 23.4: reconstruction in the Euclidean setting, in work
- 23.5: chaos on the chord's content, in work
- 23.6: Minkowski lengths determine the curve, in work
- 24.7: common cap after bank record, in work
- 24.8: two disk rays agreeing locally, in work
- 24.9: interval images determined by field, in work
- 24.10: tightness of merging disk curves, in work
- 25.3: which times are boundary visits, in work
- 25.4: access order on inserted loop, in work
- 30.1: field seen at typical time, in work

## Where the Lean form differs from the paper

The comment above each item says it in full. In short:

- **1.1** a marked point on the boundary is an access (a prime end), not a point of the plane.
- **1.2** all positive weights, also the critical one; a side is its whole ordered chain of components.
- **1.3** the statement that random walks on random triangulations have this limit is, as in the paper, not claimed.
- **1.4, 1.5, 1.16, 1.17** "determined" refers to ordered tuples, and the order of beads is part of the data.
- **1.9** a half is cut open along its banks; the curve in the past half is read backwards.
- **1.10** the whole range, also κ′ > 8.
- **1.11** the scale of the embedding is fixed (`item_1_11_scale`); `item_1_11_halves` is an addition.
- **1.12** the last sentence, on a theorem of another paper, is in work.
- **1.13** the range of γ is that of Section 1.4.2 of the paper.
- **1.14** two clauses are added which show that the definition does not depend on auxiliary data; the gluing is
  constructed, and the weight in the left and right statement is positive.
- **1.15** stated for 4 < κ′ < 8, with the two forested lines as an ordered pair.
- **1.16** the condition in parentheses on ρ₂ is stated for the wedge 𝒲₂.
- **1.18** invariance at each fixed time; "zipping" is made precise by clauses 6 to 10.
- **1.19** the value of the process at a jump is fixed by a convention.

## What is assumed

The Lean kernel, the three standard axioms, Mathlib and the libraries named under *What it builds on*. The definitions
used by the statements are part of what a reader has to check; [`MoT/Items.lean`](MoT/Items.lean) lists them.

## How to check

`./check.sh` fetches and builds (see [`MoT/README.md`](MoT/README.md)). After a build, for example:

```sh
./check.sh axioms MoT.ItemsA MoT.Items.item_1_1
./check.sh open        # compares the sorry's in MoT/ with OPEN.md
```

Neither a CI build nor a comparator audit (which checks the statements against the proofs independently) has run yet.

## The text

[`paper/proof.pdf`](paper/proof.pdf) (211 pages) and [`paper/proof.tex`](paper/proof.tex) are the common text of
both groups. It is version 27 of the proof, in the state of 15 December 2026, with the later corrections listed in
[`docs/CORRECTIONS.md`](docs/CORRECTIONS.md).

It has been checked by AI reviewers only. Where the formalization finds a gap or an error, the correction goes into
the text and into [`docs/CORRECTIONS.md`](docs/CORRECTIONS.md).

## Two statements of *Imaginary Geometry*

The folder [`MoTWeld/`](MoTWeld) has the proofs of two statements of *Imaginary Geometry* II to IV, 76.2 and 76.3, on the welding of quantum
surfaces along a whole-plane curve. They use this library, so they stand here; nothing in `MoT/` uses them.

## What it builds on

These libraries are imported. No file of them is copied here.

- *Imaginary Geometry* II to IV (the Lean library `IGBlueprint`)
- *Imaginary Geometry* I (`InteractingSLE`) and Sheffield's quantum zipper (`QuantumZipper`), both on which that library builds already

Earlier Lean on mating of trees is not used.

The commit of the first library is in `lakefile.lean`, the commit of the others in `check.sh`. Lean version: see `lean-toolchain`, the same as there.

What is in work, and where clauses of the text stand in further theorems, is in [`docs/SCOPE.md`](docs/SCOPE.md).
Who does what is in [`docs/TWO-GROUPS.md`](docs/TWO-GROUPS.md).

## License

Apache License 2.0, see [`LICENSE`](LICENSE).

## How this was built

The Lean code and the text of the proof were written with AI assistance, using models from Anthropic (Claude) and OpenAI
(GPT), under the direction of the people who run the two groups. Proofs counted as proved are checked by the Lean kernel.
The kernel does not check that a Lean statement says what the paper says, and it does not check the text in `paper/`,
which has been read by AI reviewers only.
