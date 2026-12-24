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
| `MoT/For*.lean` | forested lines and wedges, gluing of two forests at equal times, outer boundaries; 27.3, 27.4, 27.5 (surface part), 27.6, 28.1, 28.2 and items 1.14 to 1.17 (derived from them). `ForOpen.lean`: 11 obligations, unproved | |
| `MoT/Anc_3*`, `Anc_4*`, `Anc_5*` (words `Anc3Def`, `Anc4Def`, `Anc5Def`; tests `Anc3Test`, `Anc4Test`; 4.1 is in `LevDrift.lean`) | exact statements of 3.1, 3.2, 3.3; from the text of Section 3: the class of fields, splitting, comparison of Gaussian fields, the rooted formula; of Section 4: the charts by last zero and level, decay, insertions, excursions, tails, given sizes, subordinators, labels, pinches; of Section 5: observation, common arc, gauges, a chain as a record. **All of this is border** | |
| `MoT/Anc_6*` to `Anc_10_1` (words `Anc6Def`, `Anc6EDef`, `Anc7Def`, `Anc8Def`) | exact statements of 6.1, 6.2, 6.3, 7.1, 7.2, 8.1, 8.2, 9.1, 10.1 | |
| `MoT/Anc_11*`, `Anc_12*`, `Anc_13*` (words `Anc11Def`, `Anc11Slit`, `Anc12Def`, `Anc12Weld`, `Anc13Def`) | exact statements of 11.1 to 11.4, 11.6, 12.1, 12.2, 13.1 to 13.4; border statements 11.1, 11.6, 12.1. In place of 13.2: the fan in one half-plane wedge | |
| `MoT/AncAdd.lean` | two additions to 13.3 and to the kernel of Section 16, asked for by group A | |
| `MoT/Sec22G8*.lean`, `Sec02C9.lean` (words `S02C9Def`), `Sec02C8b.lean` | exact statements of 22.G8 and 2.C9 (both proved), and what 2.C9 uses of 2.C8b | |
| `MoT/SkB.lean`, `SkBa`, `SkBb`, `SkBc` (words `SkBDef`) | first exact forms of the pieces of Sections 17 to 21 and 23 which our proofs use; rows of group A, whose own forms may replace them. All bodies open | |
| `MoT/Sk24.lean`, `Sk24b`, `Sk24t`, `Sk24ta` (words `Sk24Def`, `Sk24tDef`, `Sk04bDef`, `S33P1M`), `Sk25.lean`, `Sk25a` (words `Sk25Def`), words `Sk22Def` | exact statements of the pieces of Sections 24 and 25, among them those of group A (24.N3, N4, N8, N14; 25.Fl2). The proofs of ours are not here yet | |
| `MoT/Anc_15*`, `Anc_16*` (words `Anc15Def`, `Anc16Def`, `AncLen`) | exact statements of 15.1 (first half), 15.4, 16.1, 16.2 and of the passages which other sections use. `AncItems.lean` proves items 1.2, 1.4, 1.5 from them | |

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

## Forested surfaces: how the text was read

* A forest is a record: the path, and for each jump time a disk with one boundary mark. A surface forgets contour, time, order and line;
  "determines" is stated for the surface.
* 1.15: 4 < K < 8. 1.16: the second parenthesis concerns W₂. 27.4 is stated for two forests only at positive weight.
* The gluing is the explicit structure `Welding` (`ForCut.lean`). **Nothing in Lean shows yet that its clauses, and those of `IsWall` and
  `IsConeWall`, can hold together.** This is the first thing to look at when reading.

## Sections 11 to 16: where the statement is not the text's sentence

* 13.2 is replaced by the fan in one half-plane wedge ([second reading](../docs/reading/sections-11-13-second.md)); 15.1 chooses the
  contact by the local time of the driver, so the force at -1 is k - w ([second reading](../docs/reading/sections-15-16-second.md)).
* 11.2 to 11.4 are stated for the whole forward chord, stopped when the gap is 1. Its equality in law with the reverse flow is a separate
  step, not yet in the table.
* 12.1 is the strong form (the comparison map is only continuous). 16.1 is stated for the inward and for the outward law.
* "Null" always contains "the area (the length) exists as a limit". 14.4 is not stated, nothing on the chosen route uses it.
* Four independent readers of group L are reading the statements of Sections 3 to 16 now.
