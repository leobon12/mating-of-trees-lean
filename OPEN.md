# What is still open

This list is written by a program. In this tree the word `sorry` stands only at the statements of this list, once at each. Everything
else is proved from them.

**35 open statements.** Of 153 numbered statements 100 are proved completely, 53 rest on open ones.

"Id" is the number of the piece in the table of the whole proof (`docs/map.tsv`), or the number in the text. "Above" is the number of the
numbered statements which rest on the open one (a numbered statement which is open itself counts too).

| Above | Id | Lean name | File | What it says |
|---|---|---|---|---|
| 31 | 24.N8 | `MoT.Sec24N8.n8_bead` | `MoT/Sec24N8.lean` | 24.N8 (c), for the bead (Lemma 24.4). Almost every bead has finite bank lengths and finite area, without atoms and with full support. |
| 30 | 19.N19.3 | `MoT.Sfc.prop19_1` | `MoT/SfcCone.lean` | Proposition 19.1. At a fixed quantum time the intrinsic past and the intrinsic future, both directed outwards, are independent with this law. Physical projection is part of `IsHalf`. |
| 29 | 17.N6 | `MoT.S17.n17_6_flow` | `MoT/Sec17N6.lean` | The pair again, jointly in the time: one scale for each time, and the family of maps is measurable in time and pair together. |
| 29 | 17.N17.6 | `MoT.S17.n17_6_pair` | `MoT/Sec17N6.lean` | 17.N17.6 for the pair. Re-rooting at the quantum time `t`, followed by a normalising dilation `a > 0`, preserves the law of (field, contour in quantum clock). |
| 29 | 19.N3 | `MoT.S19.n19_3_blocks` | `MoT/Sec19N3.lean` | At a fixed quantum time, in both halves: every block is filled in one interval and the blocks one after the other, in the order of their labels; the times in a block have length equal to its area; almost every time is in some block. |
| 29 | 19.N19.7 | `MoT.Sfc.thm19_3` | `MoT/SfcCone.lean` | Theorem 19.3. The increments of length have a continuous version, a two-sided Brownian motion with covariance `σ² ((1, r), (r, 1))`, `σ > 0`, `-1 < r < 1`, where `σ` and `r` depend on `γ` only. |
| 28 | 2.C8b | `MoT.Sec2.gapMeasure` | `MoT/Sec02C8b.lean` | 2.C8b (b), (c), last clause of (e). The measure `n` of the gaps from Lemma 2.2: `β = p/2`; Brownian scaling by `c` multiplies `n` by `c^p`; the end point of a gap has on both axes the density `H (p/π) r^{-p-1} dr`, with one `H`. |
| 28 | 20.N20.5 | `MoT.Sfc.n20_5` | `MoT/Sec20N5.lean` | 20.N20.5, the coded tree: almost surely, for both colours, the coordinate `Z^i` is continuous and unbounded below on both sides; tree distances and net lengths between marked times are read from `Z^i`; times identified in its tree have the same image; the rootward walks are the rays of the tree. |
| 28 | 21.H1 | `MoT.Sec21H.h21_1` | `MoT/Sec21H1.lean` | 21.H1. Two times of one half which are linked in one colour give the same point of the intrinsic half. |
| 28 | 21.H2 | `MoT.Sec21H.h21_2_onto` | `MoT/Sec21H1.lean` | 21.H2, continuous and onto the bank. On each bank of each block the length from `0` is finite, continuous and strictly increasing (so the point at a given length is a continuous function of the length), and each of its points is reached at a record time of its colour, at the level given by that length. |
| 28 | 21.H2 | `MoT.Sec21H.h21_2_record` | `MoT/Sec21H1.lean` | 21.H2, where a record is. Every block has a chart; for every choice `F` of charts, at a record time `τ` of colour `i` at level `-x`: (a) if `τ` is inside the traversal of a block `V`, the curve is on the bank of colour `i` of its chart, and `x` is the total bank length of the earlier blocks plus the length of the bank from `0` … |
| 27 | 27.L1 | `MoT.For.aemeasurable_toForest` | `MoT/ForOpenDef.lean` | The record of a forested line (path and disks at its jumps) is a measurable function of the sample from which it is made. |
| 25 | 2.C8b.x | `MoT.Sk02x.n2_C8b_x` | `MoT/Sk02x.lean` | 2.C8b (e): the joint law, under the measure of the gaps, of the end point and of the path during an interval of ages: entrance density, killed Brownian motion, exit density at the end point. |
| 24 | 18.N18.7 | `MoT.Sfc.lemma18_1` | `MoT/SfcCone.lean` | Lemma 18.1: for a countable list `z` of prescribed points, a countable list `T` of deterministic quantum times, and Lebesgue almost every further finite tuple of times, all together on one event. |
| 24 | 21.H3 | `MoT.SkB.n21_H3` | `MoT/SkBa.lean` | 21.H3, Theorem 21.2 in a half. For each `γ` one number `M`: at a fixed `a`, almost surely, for both sides and every timed list, two times of the half have the same point of the intrinsic half exactly when they are joined by a chain of links with all times on that side of `a`; at most `M` links are needed. |
| 23 | 17.W | `MoT.Sec17N17W.ac_shift` | `MoT/Sec17W.lean` | Absolute continuity of the shifted law, if the circle averages of the bump are not positive inside the unit disc. |
| 23 | 17.W | `MoT.Sec17N17W.clock_withDensity` | `MoT/Sec17W.lean` | The clock of `h + f`. If `a` is parametrized by `μ`, then parametrizing by `e^{γ f} μ` is the change of time `t ↦ T(t) = ∫_0^t e^{γ f(a(v))} dv` of `a`. |
| 23 | 17.W | `MoT.Sec17N17W.planeArea_add` | `MoT/Sec17W.lean` | The area of `h + f` is `e^{γ f}` times the area of `h`. |
| 23 | 17.W | `MoT.Sec17N17W.tv_shift` | `MoT/Sec17W.lean` | Small bumps change the law of the cone field little in total variation. |
| 23 | 17.N17.7 | `MoT.SkB.n17_7` | `MoT/SkB.lean` | 17.N17.7, the scaling behind "typical times". Adding the number `b x`, independent of field and curve, to the field multiplies the quantum clock by `e^{γ b}`, and gives a similarity of the pair of a new coupling, independent of `b`. |
| 23 | 21.F4 | `MoT.SkB.n21_F4` | `MoT/SkBa.lean` | 21.F4, Theorem 21.2 in the plane. For each `γ` one number `M`: almost surely two times have the same image exactly when they are joined by a finite chain of links, at most `M`; and no point has more than `M` visits. |
| 23 | 26.Tr7 | `MoT.Sk26.n26_Tr7` | `MoT/Sk26a.lean` | 26.Tr7, the rooted disk is a function of the gap (`39-transfer` 26, 270-304). |
| 23 | 26.Tr11 | `MoT.Sk26t.n26_Tr11a` | `MoT/Sk26ta.lean` | 26.Tr11, the curves (text 385-476). On the coupling the curve of the tagged bead, in its centred chart with root `1` and in the time of `e_n`, converges to the curve of the selected component uniformly on `[0,ζ]`, in probability. |
| 23 | 26.Tr11 | `MoT.Sk26t.n26_Tr11b` | `MoT/Sk26ta.lean` | 26.Tr11, the boundary lengths (text 410-425, 441-466). The boundary length of the tagged bead in units of `R_n`, in the same chart, converges weakly to the boundary length of the selected component, in probability; and the total length of the latter is the size `l` of the jump. |
| 23 | 26.Tr12 | `MoT.Sk26t.n26_Tr12` | `MoT/Sk26t.lean` | 26.Tr12 (text 468-476). Under `ℚ_{m,1}` the pair (size `l` of the selected jump, its rooted disk) has the law `(p-1) l^{-p} dl` on `l > 1` and, given `l`, the disk of perimeter `l` with one uniform root. |
| 22 | 23.T10 | `MoT.Sfc.T10_half_decoder` | `MoT/Sec23.lean` | 23.T10: one Borel function for each side, for all times and all couplings. |
| 22 | 27.U2 | `MoT.Sk27.n27_U2` | `MoT/Sk27a.lean` | 27.U2, the path from the forests and the loops (`41-unforest` 57-67, 165-182). |
| 2 | 17.1 | `MoT.Sfc.thm17_1` | `MoT/SfcCone.lean` | Theorem 17.1, (1.10) of the paper: the law of the path-decorated surface is invariant under a shift by the deterministic time `t` of the quantum clock and re-rooting there. |
| 1 | item 1.11 | `MoT.Sfc.item1_11` | `MoT/SfcItems.lean` | Item 1.11 (Theorem): in the setting of 1.9 the pair `(L, R)` determines the curve and the field up to a rotation about the origin, when the scale of the embedding is fixed. |
| 1 | item 1.11 | `MoT.Sfc.item1_11_scale` | `MoT/SfcItems.lean` | The qualification in 1.11 is needed: after an independent dilation by `1` or `2` the pair is unchanged, and it no longer determines the curve up to a rotation. |
| 1 | item 1.12 | `MoT.Sfc.item1_12_mesh` | `MoT/SfcItems.lean` | Item 1.12 (Remark), without its last sentence on the Euclidean analogue: the observations of `(L, R)` at the times `j/n` are enough in the limit. |
| 1 | 19.N19.5 | `MoT.Sfc.lemma19_2` | `MoT/SfcCone.lean` | Lemma 19.2. For fixed `a` and fixed `t` in one half at `a`, this intrinsic half determines the two increments of length between `a` and `t`. |
| 1 | 19.N19.5 | `MoT.SkB.n19_5` | `MoT/SkBc.lean` | 19.N19.5. For each side one Borel function `g` of a decorated bead and a local time, chosen before the coupling (it is the length of the arc `α i` minus the bank length up to the extreme point). At every fixed `a`, almost surely: (a) for all beads at once and almost every pair of times inside the bead the increment is a … |
| 1 | 20.1 | `MoT.Sfc.thm20_1` | `MoT/SfcInverse.lean` | Theorem 20.1, with the last sentence before (1.9) of the paper for all times at once: on one event, for both colours, the coordinate `Z^i` is the contour of the completed tree of the rays of a dense list of marks, and at every time the two rootward walks are the common boundary of past and future. |
| 1 | 23.3 | `MoT.Sfc.thm23_3` | `MoT/SfcInverse.lean` | Theorem 23.3, item 1.11 with the convention on the scale. The path `Z` alone determines, by one Borel function, (i) field and curve in the embedding of `coneField`, whose scale is read from the field, up to a rotation; hence in every embedding up to a similarity fixing `0` and `∞`; (ii) the same after the scaling which gives … |

## The numbered statements

| Lean name | File | State |
|---|---|---|
| `MoT.item1_1` | `MoT/Item11.lean` | proved |
| `MoT.Top.prop_1_1` | `MoT/TopStatements.lean` | proved |
| `MoT.Top.lemma_1_2` | `MoT/TopStatements.lean` | proved |
| `MoT.item1_2` | `MoT/Item12.lean` | proved |
| `MoT.Top.theorem_1_3` | `MoT/TopStatements.lean` | proved |
| `MoT.item1_3` | `MoT/Item13.lean` | proved |
| `MoT.item1_3_exponent` | `MoT/Item13.lean` | proved |
| `MoT.item1_3_kpz` | `MoT/Item13.lean` | proved |
| `MoT.item1_4` | `MoT/Item14.lean` | proved |
| `MoT.item1_5` | `MoT/Item15.lean` | proved |
| `MoT.Top.item_1_6` | `MoT/TopStatements.lean` | proved |
| `MoT.Top.item_1_7` | `MoT/TopStatements.lean` | proved |
| `MoT.Top.item_1_8` | `MoT/TopStatements.lean` | proved |
| `MoT.Sfc.item1_9` | `MoT/SfcItemsB.lean` | rests on 17.1, 17.N6, 17.N17.6, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1, 21.H2 |
| `MoT.Sfc.item1_10` | `MoT/SfcItemsB.lean` | rests on 17.N6, 17.N17.6, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1, 21.H2 |
| `MoT.Sfc.item1_11` | `MoT/SfcItems.lean` | open itself |
| `MoT.Sfc.item1_11_scale` | `MoT/SfcItems.lean` | open itself |
| `MoT.Sfc.item1_12_mesh` | `MoT/SfcItems.lean` | open itself |
| `MoT.Lev.item_1_13` | `MoT/LevCone.lean` | rests on 2.C8b |
| `MoT.For.item1_14` | `MoT/ForItems.lean` | rests on 24.N8, 27.L1 |
| `MoT.For.item1_15` | `MoT/ForItems.lean` | rests on 2.C8b.x, 2.C8b, 17.W, 17.N6, 17.N17.6, 17.N17.7, 18.N18.7, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1 and 10 more |
| `MoT.For.item1_16` | `MoT/ForItems.lean` | rests on 2.C8b.x, 2.C8b, 17.W, 17.N6, 17.N17.6, 17.N17.7, 18.N18.7, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1 and 10 more |
| `MoT.For.item1_17` | `MoT/ForItems.lean` | rests on 2.C8b.x, 2.C8b, 17.W, 17.N6, 17.N17.6, 17.N17.7, 18.N18.7, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1 and 10 more |
| `MoT.Zip.item1_18` | `MoT/ZipItems.lean` | rests on 2.C8b.x, 2.C8b, 17.W, 17.N6, 17.N17.6, 17.N17.7, 18.N18.7, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1 and 10 more |
| `MoT.Zip.item1_19` | `MoT/ZipItems.lean` | rests on 2.C8b.x, 2.C8b, 17.W, 17.N6, 17.N17.6, 17.N17.7, 18.N18.7, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1 and 10 more |
| `MoT.Lev.lemma_2_1` | `MoT/LevRegen.lean` | proved |
| `MoT.Lev.lemma_2_2` | `MoT/LevRegen.lean` | proved |
| `MoT.Lev.lemma_2_2_cadlag` | `MoT/LevGood.lean` | proved |
| `MoT.Lev.lemma_2_2_cadlagPath` | `MoT/Sec02.lean` | proved |
| `MoT.Lev.lemma_2_3` | `MoT/LevCone.lean` | proved |
| `MoT.Lev.lemma_2_3_gap` | `MoT/LevCone.lean` | proved |
| `MoT.Lev.theorem_2_4` | `MoT/LevCone.lean` | rests on 2.C8b |
| `MoT.Lev.theorem_2_4_le` | `MoT/LevCone.lean` | rests on 2.C8b |
| `MoT.Lev.lemma_2_5` | `MoT/LevCone.lean` | proved |
| `MoT.Lev.lemma_2_6` | `MoT/LevCone.lean` | rests on 2.C8b, 2.C8b.x |
| `MoT.Anc.anc_3_text_campbell` | `MoT/Anc_3_text.lean` | proved |
| `MoT.Anc.anc_3_text_closed` | `MoT/Anc_3_text.lean` | proved |
| `MoT.Anc.anc_3_text_equiv` | `MoT/Anc_3_text.lean` | proved |
| `MoT.Anc.anc_3_text_fields` | `MoT/Anc_3_text.lean` | proved |
| `MoT.Anc.anc_3_text_modes` | `MoT/Anc_3_text2.lean` | proved |
| `MoT.Anc.anc_3_text_negLength` | `MoT/Anc_3_text.lean` | proved |
| `MoT.Anc.anc_3_text_radial` | `MoT/Anc_3_text2.lean` | proved |
| `MoT.Anc.anc_3_text_shift` | `MoT/Anc_3_text.lean` | proved |
| `MoT.Anc.anc_3_text_split` | `MoT/Anc_3_text.lean` | proved |
| `MoT.Anc.anc_3_text_split_edge` | `MoT/Anc_3_text.lean` | proved |
| `MoT.Anc.anc_3_text_symm` | `MoT/Anc_3_text2.lean` | proved |
| `MoT.Anc.anc_3_1` | `MoT/Anc_3_1.lean` | proved |
| `MoT.Anc.anc_3_2` | `MoT/Anc_3_2.lean` | proved |
| `MoT.Anc.anc_3_3` | `MoT/Anc_3_3.lean` | proved |
| `MoT.Anc.anc_4_text_ambient` | `MoT/Anc_4_text.lean` | proved |
| `MoT.Anc.anc_4_text_beadSymm` | `MoT/Anc_4_text2.lean` | proved |
| `MoT.Anc.anc_4_text_decay` | `MoT/Anc_4_text.lean` | proved |
| `MoT.Anc.anc_4_text_disk` | `MoT/Anc_4_text2.lean` | proved |
| `MoT.Anc.anc_4_text_excursion` | `MoT/Anc_4_text2.lean` | proved |
| `MoT.Anc.anc_4_text_insertion` | `MoT/Anc_4_text.lean` | proved |
| `MoT.Anc.anc_4_text_labels` | `MoT/Anc_4_text3.lean` | proved |
| `MoT.Anc.anc_4_text_lastZero` | `MoT/Anc_4_text.lean` | proved |
| `MoT.Anc.anc_4_text_level` | `MoT/Anc_4_text.lean` | proved |
| `MoT.Anc.anc_4_text_pinch` | `MoT/Anc_4_text3.lean` | proved |
| `MoT.Anc.anc_4_text_poisaction` | `MoT/Anc_4_text3.lean` | proved |
| `MoT.Anc.anc_4_text_sphere` | `MoT/Anc_4_text2.lean` | proved |
| `MoT.Anc.anc_4_text_subord` | `MoT/Anc_4_text3.lean` | proved |
| `MoT.Anc.anc_4_text_tails` | `MoT/Anc_4_text2.lean` | proved |
| `MoT.Lev.lemma_4_1_last` | `MoT/LevDrift.lean` | proved |
| `MoT.Lev.lemma_4_1_zero` | `MoT/LevDrift.lean` | proved |
| `MoT.Anc.anc_5_text_arc` | `MoT/Anc_5_text.lean` | proved |
| `MoT.Anc.anc_5_text_gauge` | `MoT/Anc_5_text.lean` | proved |
| `MoT.Anc.anc_5_text_jordan` | `MoT/Anc_5_text.lean` | proved |
| `MoT.Anc.anc_5_text_record` | `MoT/Anc_5_text.lean` | proved |
| `MoT.Anc.anc_5_text_soft` | `MoT/Anc_5_text.lean` | proved |
| `MoT.Anc.anc_5_text_spaces` | `MoT/Anc_5_text.lean` | proved |
| `MoT.Anc.anc_6_1` | `MoT/Anc_6_1.lean` | proved |
| `MoT.Anc.anc_6_2` | `MoT/Anc_6_2.lean` | proved |
| `MoT.Anc.anc_6_3` | `MoT/Anc_6_3.lean` | proved |
| `MoT.Anc.anc_7_1` | `MoT/Anc_7_1.lean` | proved |
| `MoT.Anc.anc_7_2` | `MoT/Anc_7_2.lean` | proved |
| `MoT.Anc.anc_8_1` | `MoT/Anc_8_1.lean` | proved |
| `MoT.Anc.anc_8_2` | `MoT/Anc_8_2.lean` | proved |
| `MoT.Anc.anc_9_1` | `MoT/Anc_9_1.lean` | proved |
| `MoT.Anc.anc_10_1` | `MoT/Anc_10_1.lean` | proved |
| `MoT.Anc.anc_11_text_germ` | `MoT/Anc_11_text.lean` | proved |
| `MoT.Anc.anc_11_text_zoom_plane` | `MoT/Anc_11_text.lean` | proved |
| `MoT.Anc.anc_11_1` | `MoT/Anc_11_1.lean` | proved |
| `MoT.Anc.anc_11_2` | `MoT/Anc_11_2.lean` | proved |
| `MoT.Anc.anc_11_3` | `MoT/Anc_11_3.lean` | proved |
| `MoT.Anc.anc_11_4` | `MoT/Anc_11_4.lean` | proved |
| `MoT.Anc.anc_11_6` | `MoT/Anc_11_6.lean` | proved |
| `MoT.Anc.anc_12_1` | `MoT/Anc_12_1.lean` | proved |
| `MoT.Anc.anc_12_2` | `MoT/Anc_12_2.lean` | proved |
| `MoT.Anc.anc_13_1` | `MoT/Anc_13_1.lean` | proved |
| `MoT.Anc.anc_13_2` | `MoT/Anc_13_2.lean` | proved |
| `MoT.Anc.anc_13_3` | `MoT/Anc_13_3.lean` | proved |
| `MoT.Anc.anc_13_4` | `MoT/Anc_13_4.lean` | proved |
| `MoT.Anc.anc_15_text_fan` | `MoT/Anc_15_text.lean` | proved |
| `MoT.Anc.anc_15_text_kernel` | `MoT/Anc_15_text.lean` | proved |
| `MoT.Anc.anc_15_text_pieces` | `MoT/Anc_15_text.lean` | proved |
| `MoT.Anc.anc_15_1` | `MoT/Anc_15_1.lean` | proved |
| `MoT.Anc.anc_15_4` | `MoT/Anc_15_4.lean` | proved |
| `MoT.Anc.anc_16_text_extension` | `MoT/Anc_16_text.lean` | proved |
| `MoT.Anc.anc_16_text_field` | `MoT/Anc_16_text.lean` | proved |
| `MoT.Anc.anc_16_text_kernel` | `MoT/Anc_16_text.lean` | proved |
| `MoT.Anc.anc_16_text_quotient` | `MoT/Anc_16_text.lean` | proved |
| `MoT.Anc.anc_16_text_weyl` | `MoT/Anc_16_text.lean` | proved |
| `MoT.Anc.anc_16_1` | `MoT/Anc_16_1.lean` | proved |
| `MoT.Anc.anc_16_2` | `MoT/Anc_16_2.lean` | proved |
| `MoT.Sfc.thm17_1` | `MoT/SfcCone.lean` | open itself |
| `MoT.Sfc.lemma18_1` | `MoT/SfcCone.lean` | open itself |
| `MoT.Sfc.prop19_1` | `MoT/SfcCone.lean` | open itself |
| `MoT.Sfc.lemma19_2` | `MoT/SfcCone.lean` | open itself |
| `MoT.Sfc.lemma19_2_bead` | `MoT/SfcConeB.lean` | rests on 19.N19.5 |
| `MoT.Sfc.thm19_3` | `MoT/SfcCone.lean` | open itself |
| `MoT.Sfc.thm20_1` | `MoT/SfcInverse.lean` | open itself |
| `MoT.Sk22.thm22_1` | `MoT/Sk22Join.lean` | proved |
| `MoT.Sk22.thm22_2` | `MoT/Sk22Join.lean` | rests on 17.N6, 17.N17.6, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1, 21.H2 |
| `MoT.Sfc.thm23_3` | `MoT/SfcInverse.lean` | open itself |
| `MoT.Lev.lemma_24_1` | `MoT/LevRecord.lean` | proved |
| `MoT.Lev.lemma_24_2` | `MoT/LevRecord.lean` | rests on 2.C8b, 2.C8b.x |
| `MoT.Sk24.thm24_3` | `MoT/Sk24Join.lean` | rests on 17.N6, 17.N17.6, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1, 21.H2 |
| `MoT.Sk24t.thm24_4` | `MoT/Sk24tJoin.lean` | rests on 24.N8 |
| `MoT.S33P1.prop24_5` | `MoT/S33P1N245.lean` | rests on 24.N8 |
| `MoT.Sk24t.thm24_6` | `MoT/Sk24tJoin.lean` | rests on 24.N8 |
| `MoT.Sk25.thm25_1` | `MoT/Sk25Join.lean` | rests on 17.N6, 17.N17.6, 19.N3, 19.N19.3 |
| `MoT.Sk25.thm25_2` | `MoT/Sk25JoinB.lean` | rests on 17.N6, 17.N17.6, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1, 21.H2, 21.H3 |
| `MoT.Sk26t.thm26_1` | `MoT/Sk26tJoin.lean` | rests on 2.C8b.x, 2.C8b, 17.W, 17.N6, 17.N17.6, 17.N17.7, 18.N18.7, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1 and 7 more |
| `MoT.Sk26.thm26_2` | `MoT/Sk26Join.lean` | proved |
| `MoT.Lev.lemma_27_1` | `MoT/LevTree.lean` | proved |
| `MoT.Lev.lemma_27_2` | `MoT/LevTree.lean` | proved |
| `MoT.Lev.lemma_27_2_time` | `MoT/LevTree.lean` | proved |
| `MoT.For.prop27_3` | `MoT/ForItems.lean` | rests on 2.C8b.x, 2.C8b, 17.W, 17.N6, 17.N17.6, 17.N17.7, 18.N18.7, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1 and 10 more |
| `MoT.For.lemma27_4` | `MoT/ForItems.lean` | rests on 24.N8, 27.L1 |
| `MoT.For.lemma27_4_double` | `MoT/ForItems.lean` | rests on 24.N8, 27.L1 |
| `MoT.For.lemma27_4_wedge` | `MoT/ForItems.lean` | rests on 24.N8, 27.L1 |
| `MoT.For.lemma27_5` | `MoT/ForItems.lean` | rests on 24.N8, 27.L1 |
| `MoT.Lev.lemma_27_5_stable` | `MoT/LevTree.lean` | proved |
| `MoT.For.thm27_6` | `MoT/ForItems.lean` | rests on 2.C8b.x, 2.C8b, 17.W, 17.N6, 17.N17.6, 17.N17.7, 18.N18.7, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1 and 10 more |
| `MoT.For.thm28_1` | `MoT/ForItems.lean` | proved |
| `MoT.For.thm28_1_forest` | `MoT/ForItems.lean` | rests on 2.C8b.x, 2.C8b, 17.W, 17.N6, 17.N17.6, 17.N17.7, 18.N18.7, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1 and 10 more |
| `MoT.For.thm28_2` | `MoT/ForItems.lean` | rests on 2.C8b.x, 2.C8b, 17.W, 17.N6, 17.N17.6, 17.N17.7, 18.N18.7, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1 and 10 more |
| `MoT.Zip.lemma29_1` | `MoT/ZipSweep.lean` | rests on 2.C8b.x, 2.C8b, 17.W, 17.N6, 17.N17.6, 17.N17.7, 18.N18.7, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1 and 10 more |
| `MoT.Zip.lemma29_2_perimeter` | `MoT/ZipSweep.lean` | rests on 2.C8b.x, 2.C8b, 17.W, 17.N6, 17.N17.6, 17.N17.7, 18.N18.7, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1 and 10 more |
| `MoT.Zip.thm31_1` | `MoT/ZipSweep.lean` | rests on 2.C8b.x, 2.C8b, 17.W, 17.N6, 17.N17.6, 17.N17.7, 18.N18.7, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1 and 10 more |
| `MoT.Zip.thm31_1_sides` | `MoT/ZipItemsBase.lean` | rests on 2.C8b.x, 2.C8b, 17.W, 17.N6, 17.N17.6, 17.N17.7, 18.N18.7, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1 and 10 more |
| `MoT.Lev.lemma_32_1` | `MoT/LevLadder.lean` | proved |
| `MoT.Zip.lemma33_1` | `MoT/ZipSweep.lean` | proved |
| `MoT.Zip.prop33_2` | `MoT/ZipSweep.lean` | rests on 2.C8b.x, 2.C8b, 17.W, 17.N6, 17.N17.6, 17.N17.7, 18.N18.7, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1 and 10 more |
| `MoT.Zip.lemma34_1` | `MoT/ZipSlide.lean` | rests on 2.C8b.x, 2.C8b, 17.W, 17.N6, 17.N17.6, 17.N17.7, 18.N18.7, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1 and 10 more |
| `MoT.Zip.lemma34_1_arcs` | `MoT/ZipSlide.lean` | rests on 2.C8b.x, 2.C8b, 17.W, 17.N6, 17.N17.6, 17.N17.7, 18.N18.7, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1 and 10 more |
| `MoT.Zip.prop34_2` | `MoT/ZipSlide.lean` | rests on 2.C8b.x, 2.C8b, 17.W, 17.N6, 17.N17.6, 17.N17.7, 18.N18.7, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1 and 10 more |
| `MoT.Zip.lemma35_1` | `MoT/ZipSlide.lean` | rests on 2.C8b.x, 2.C8b, 17.W, 17.N6, 17.N17.6, 17.N17.7, 18.N18.7, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1 and 10 more |
| `MoT.Zip.thm35_2_law` | `MoT/ZipSlide.lean` | rests on 2.C8b.x, 2.C8b, 17.W, 17.N6, 17.N17.6, 17.N17.7, 18.N18.7, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1 and 10 more |
| `MoT.Zip.thm35_2_lengths` | `MoT/ZipSlide.lean` | rests on 2.C8b.x, 2.C8b, 17.W, 17.N6, 17.N17.6, 17.N17.7, 18.N18.7, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1 and 10 more |
| `MoT.Zip.thm35_2_unzip` | `MoT/ZipSlide.lean` | rests on 2.C8b.x, 2.C8b, 17.W, 17.N6, 17.N17.6, 17.N17.7, 18.N18.7, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1 and 10 more |
| `MoT.Zip.thm35_2_zip` | `MoT/ZipSlide.lean` | rests on 2.C8b.x, 2.C8b, 17.W, 17.N6, 17.N17.6, 17.N17.7, 18.N18.7, 19.N3, 19.N19.3, 19.N19.7, 20.N20.5, 21.H1 and 10 more |

## Further theorems

Fuller wordings of numbered statements, and theorems which no numbered statement needs. The number is that of the open statements below.

| Lean name | File | State |
|---|---|---|
| `MoT.SADD.cut_total` | `MoT/SADD.lean` | proved |
| `MoT.SADD.kernel_all` | `MoT/SADD.lean` | proved |
| `MoT.Full.ae_good_dilation` | `MoT/FullVD.lean` | proved |
| `MoT.Full.compare_nonvacuous` | `MoT/FullVD.lean` | proved |
| `MoT.Full.exists_good_dilation` | `MoT/FullVD.lean` | proved |
| `MoT.Full.exists_normalized` | `MoT/FullVD.lean` | proved |
| `MoT.Full.item1_10_any` | `MoT/FullEF.lean` | rests on 15 open statements |
| `MoT.Full.item1_11` | `MoT/FullC.lean` | rests on 1 open statement |
| `MoT.Full.item1_11_any` | `MoT/FullEJ.lean` | rests on 8 open statements |
| `MoT.Full.item1_12_any` | `MoT/FullEJ.lean` | rests on 9 open statements |
| `MoT.Full.item1_12_mesh` | `MoT/FullC.lean` | rests on 3 open statements |
| `MoT.Full.item1_13` | `MoT/FullD.lean` | rests on 1 open statement |
| `MoT.Full.item1_14` | `MoT/FullE.lean` | rests on 2 open statements |
| `MoT.Full.item1_15_every` | `MoT/FullE.lean` | rests on 27 open statements |
| `MoT.Full.item1_16` | `MoT/FullE.lean` | rests on 27 open statements |
| `MoT.Full.item1_16_all` | `MoT/FullE.lean` | proved |
| `MoT.Full.item1_16_any` | `MoT/FullEQ.lean` | rests on 27 open statements |
| `MoT.Full.item1_16_chain` | `MoT/FullEP.lean` | rests on 27 open statements |
| `MoT.Full.item1_17` | `MoT/FullE.lean` | rests on 27 open statements |
| `MoT.Full.item1_17_all` | `MoT/FullE.lean` | proved |
| `MoT.Full.item1_17_any` | `MoT/FullEU.lean` | rests on 27 open statements |
| `MoT.Full.item1_18` | `MoT/FullZD.lean` | rests on 27 open statements |
| `MoT.Full.item1_18_any` | `MoT/FullZD.lean` | rests on 27 open statements |
| `MoT.Full.item1_19` | `MoT/FullZD.lean` | rests on 27 open statements |
| `MoT.Full.item1_19_any` | `MoT/FullZD.lean` | rests on 27 open statements |
| `MoT.Full.item1_2` | `MoT/FullA.lean` | proved |
| `MoT.Full.item1_2_every` | `MoT/FullA.lean` | proved |
| `MoT.Full.item1_3` | `MoT/FullA.lean` | proved |
| `MoT.Full.item1_3_every` | `MoT/FullA.lean` | proved |
| `MoT.Full.item1_4_every` | `MoT/FullA.lean` | proved |
| `MoT.Full.item1_5` | `MoT/FullA.lean` | proved |
| `MoT.Full.item1_5_every` | `MoT/FullA.lean` | proved |
| `MoT.Full.item1_9` | `MoT/FullC.lean` | rests on 11 open statements |
| `MoT.Full.item1_9_all_times` | `MoT/FullC.lean` | rests on 1 open statement |
| `MoT.Full.item1_9_any` | `MoT/FullEI.lean` | rests on 16 open statements |
| `MoT.Full.item1_9_clock` | `MoT/FullC.lean` | proved |
| `MoT.Full.lemma19_2` | `MoT/FullC.lean` | rests on 1 open statement |
| `MoT.Full.lemma_2_3_whitened` | `MoT/FullP.lean` | proved |
| `MoT.Full.lemma_32_1_cadlagPath` | `MoT/FullVB.lean` | proved |
| `MoT.Full.lemma33_1_disks` | `MoT/FullZE.lean` | rests on 1 open statement |
| `MoT.Full.locRemHomeo_dilate` | `MoT/FullVC.lean` | proved |
| `MoT.Full.measurableSet_cadlag` | `MoT/FullVF.lean` | proved |
| `MoT.Full.measurable_toCode` | `MoT/FullVF.lean` | proved |
| `MoT.Full.prop24_5_given_disk` | `MoT/FullP.lean` | rests on 1 open statement |
| `MoT.Full.prop24_5_total_length` | `MoT/FullP.lean` | proved |
| `MoT.Full.prop27_3` | `MoT/FullG.lean` | rests on 24 open statements |
| `MoT.Full.thm19_3_half` | `MoT/FullC.lean` | rests on 1 open statement |
| `MoT.Full.thm22_2` | `MoT/FullD.lean` | rests on 11 open statements |
| `MoT.Full.thm23_3` | `MoT/FullC.lean` | rests on 1 open statement |
| `MoT.Full.thm25_1` | `MoT/FullF.lean` | rests on 4 open statements |
| `MoT.Full.thm27_6` | `MoT/FullG.lean` | rests on 27 open statements |
| `MoT.Full.thm35_2_law` | `MoT/FullVF.lean` | rests on 27 open statements |
| `MoT.Full.weldable_dilate` | `MoT/FullVC.lean` | proved |
| `MoT.S02CL.coneExc_limit` | `MoT/S02CL.lean` | proved |
| `MoT.S02CL.coneExc_spec` | `MoT/S02CL.lean` | proved |
| `MoT.S02CL.existsUnique_coneExc` | `MoT/S02CL.lean` | proved |
| `MoT.S24ADD.tag_cond` | `MoT/S24ADDB.lean` | rests on 1 open statement |
| `MoT.S24ADD.tag_sizes` | `MoT/S24ADDB.lean` | proved |
| `MoT.S24ADD.thm24_4_image` | `MoT/S24ADDC.lean` | proved |
| `MoT.S24ADD.thm24_4_measures` | `MoT/S24ADDA.lean` | rests on 1 open statement |
| `MoT.S24ADD.thm24_6_finite` | `MoT/S24ADDA.lean` | rests on 1 open statement |

Left out: `MoT.Anc.anc_4_text_cont` (not needed: its only use, the continuity at the critical weight, is proved directly (13.W)).
