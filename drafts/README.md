# Drafts in Lean

Definitions and statements for reading. Only the files listed in [`docs/FROZEN.md`](../docs/FROZEN.md) are frozen. Nothing of the text is proved: the statements
have the body `sorry`, only the tests are proved. Each file has been compiled by group L against the libraries named in
its imports. When both groups agree to a statement, it moves out of this folder.

| Files | Content | Read by group A |
|---|---|---|
| `MoT/Top*.lean` | Section 1: 1.1, 1.2, 1.3 and items 1.6, 1.7, 1.8; tests; the 22 pieces of the proofs as statements ([plan](../docs/reading/section-01-lean.md)) | yes, frozen |
| `MoT/Lev*.lean` | the probabilistic part: 2.1 to 2.6, 4.1, 24.1, 24.2, 27.1, 27.2, 27.5 (stable process), 32.1, item 1.13; words for Lévy and stable processes, Poisson processes, looptrees; tests ([notes](../docs/reading/statements-probability.md)) | |
| `MoT/Srf*.lean` | the surfaces: change of chart, same surface, chains of beads, area and length, the laws of wedges, cones, disks and spheres (thick and thin), cutting by a curve, the fan of flow lines. `SrfOpen.lean`: 30 obligations about these words, unproved | |
| `MoT/Item11.lean` to `Item15.lean` | items 1.1 to 1.5 | |
| `MoT/Sfc*.lean` | the space-filling curve: its law, the walks, the lengths, the two halves; 17.1, 18.1, 19.1 to 19.3, 20.1, 23.3 and items 1.9 to 1.12 (without the last sentence of 1.12). `SfcOpen.lean`: 7 obligations, unproved | |

## The words for the surfaces: how the text was read

* A surface is a field with marked points modulo change of chart. A decorated thin surface is an ordered chain of beads. Laws are
  measures on fields in fixed charts; everything that depends on the chart is stated for all charts.
* 1.2: all W₁, W₂ > 0; the curves are independent *given the wedge*. 1.3: three statements (finitely many sectors; total weight and
  exponent; the comparison at k = 8/3). The exponent needs no assumption about scaling limits.
* 1.4: matching by length; recovery from the ordered pair; uniqueness of the realization, without a field; uniqueness of the field in
  the local space of order -1/8. 1.5: the same for the cone. In 1.4 the given disks fill *all* components beside the competing path.
* Area and length are limits along n = 2^j, so the proof of 3.1 needs L¹ convergence with a rate.
* `Measure.map` of a map that is not measurable is a point mass in Mathlib. So equalities of laws carry the measurability as a
  conclusion, and the obligations in `SrfOpen.lean` come first.
* `Srf*.lean` and items 1.1 to 1.5 have been read against the paper and the text by an independent reader of group L
  ([report](../docs/reading/surfaces-second.md)). Two repairs are made: disks of given perimeter need W < 2 + k/2 and spheres of given area
  W < 4 (else the biasing moment is infinite); in 1.4 and 1.5 the clause "the curve has no area" now says that the area exists.
* Without a second reader so far: items 1.9 to 1.12, 23.3, `lemma19_2_bead`, `SfcOpen.lean`.
