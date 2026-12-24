# What is still open

This list is written by a program. In this tree the word `sorry` stands only at the statements of this list, once at each. Everything
else is proved from them.

**14 open statements.** Of 153 numbered statements 114 are proved completely, 39 rest on open ones.

"Id" is the number of the piece in the table of the whole proof (`docs/map.tsv`), or the number in the text. "Above" is the number of the
numbered statements which rest on the open one (a numbered statement which is open itself counts too).

| Above | Id | Lean name | File | What it says |
|---|---|---|---|---|
| 34 | 18._N4o | `MoT.Pf.S18_N4.walks_at_marks` | `MoT/Pf/S18_N4o.lean` | The walks from the first visits of deterministic points. |
| 34 | 18.5 | `MoT.n18_5` | `MoT/Sec18N5.lean` | N18.5. Almost surely, for almost every tuple of times, at all these times and at the visits of the prescribed points: repeated visits of a walk have no length, neither have its visits to a walk of the other colour, nor its visits before the merger to another walk of the same colour. |
| 34 | 18.N18.6 | `MoT.Sfc.n18_6` | `MoT/Sec18N6.lean` | 18.N18.6. |
| 32 | 19.N19.3 | `MoT.S19.n19_3_order` | `MoT/Sec19N3.lean` | 19.N19.3, the order of the chain. The order of the blocks by the time along the left wall of the half (the order of `CutData.Of` for one bead, hence of `halfChain` of N19.1) is the order in which the outward curve opens them. The walls `fun s => walk (γ ^ 2) η t (e.select s.opp s)` are `halfWalls e` of N19.1: the future keeps … |
| 31 | 19.N19.7 | `MoT.Sfc.thm19_3` | `MoT/SfcConeDef.lean` | Theorem 19.3. The increments of length have a continuous version, a two-sided Brownian motion with covariance `σ² ((1, r), (r, 1))`, `σ > 0`, `-1 < r < 1`, where `σ` and `r` depend on `γ` only. |
| 29 | 21._H2o | `MoT.Sec21H.h21_2_banks` | `MoT/Pf/S21_H2o.lean` | The banks at a time. Every block has a chart; for every choice of charts and both colours, every block is as in `BankChart`, and the banks leave no length of the walk. |
| 24 | 19._N5ro | `MoT.Pf.S19_N5ro.n19_5_arco` | `MoT/Pf/S19_N5ro.lean` |  |
| 24 | 19._N5ro | `MoT.Pf.S19_N5ro.n19_5_banko` | `MoT/Pf/S19_N5ro.lean` |  |
| 24 | 19._N5ro | `MoT.Pf.S19_N5ro.n19_5_lengtho` | `MoT/Pf/S19_N5ro.lean` |  |
| 22 | 23.T9 | `MoT.Sec23.t23_9` | `MoT/Sec23T9.lean` | Part (i): the pair turned so that `η(1) > 0` is one Borel function of the pair of lengths. |
| 1 | item 1.11 | `MoT.Sfc.item1_11` | `MoT/SfcItems.lean` | Item 1.11 (Theorem): in the setting of 1.9 the pair `(L, R)` determines the curve and the field up to a rotation about the origin, when the scale of the embedding is fixed. |
| 1 | item 1.11 | `MoT.Sfc.item1_11_scale` | `MoT/SfcItems.lean` | The qualification in 1.11 is needed: after an independent dilation by `1` or `2` the pair is unchanged, and it no longer determines the curve up to a rotation. |
| 1 | item 1.12 | `MoT.Sfc.item1_12_mesh` | `MoT/SfcItems.lean` | Item 1.12 (Remark), without its last sentence on the Euclidean analogue: the observations of `(L, R)` at the times `j/n` are enough in the limit. |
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
| `MoT.Sfc.item1_9` | `MoT/SfcItemsB.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19.N19.3, 19.N19.7, 21._H2o |
| `MoT.Sfc.item1_10` | `MoT/SfcItemsB.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19.N19.3, 19.N19.7, 21._H2o |
| `MoT.Sfc.item1_11` | `MoT/SfcItems.lean` | open itself |
| `MoT.Sfc.item1_11_scale` | `MoT/SfcItems.lean` | open itself |
| `MoT.Sfc.item1_12_mesh` | `MoT/SfcItems.lean` | open itself |
| `MoT.Lev.item_1_13` | `MoT/LevCone.lean` | proved |
| `MoT.For.item1_14` | `MoT/ForItems.lean` | proved |
| `MoT.For.item1_15` | `MoT/ForItems.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19._N5ro, 19.N19.3, 19.N19.7, 21._H2o, 23.T9 |
| `MoT.For.item1_16` | `MoT/ForItems.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19._N5ro, 19.N19.3, 19.N19.7, 21._H2o, 23.T9 |
| `MoT.For.item1_17` | `MoT/ForItems.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19._N5ro, 19.N19.3, 19.N19.7, 21._H2o, 23.T9 |
| `MoT.Zip.item1_18` | `MoT/ZipItems.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19._N5ro, 19.N19.3, 19.N19.7, 21._H2o, 23.T9 |
| `MoT.Zip.item1_19` | `MoT/ZipItems.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19._N5ro, 19.N19.3, 19.N19.7, 21._H2o, 23.T9 |
| `MoT.Lev.lemma_2_1` | `MoT/LevRegen.lean` | proved |
| `MoT.Lev.lemma_2_2` | `MoT/LevRegen.lean` | proved |
| `MoT.Lev.lemma_2_2_cadlag` | `MoT/LevGood.lean` | proved |
| `MoT.Lev.lemma_2_2_cadlagPath` | `MoT/Sec02.lean` | proved |
| `MoT.Lev.lemma_2_3` | `MoT/LevCone.lean` | proved |
| `MoT.Lev.lemma_2_3_gap` | `MoT/LevCone.lean` | proved |
| `MoT.Lev.theorem_2_4` | `MoT/LevCone.lean` | proved |
| `MoT.Lev.theorem_2_4_le` | `MoT/LevCone.lean` | proved |
| `MoT.Lev.lemma_2_5` | `MoT/LevCone.lean` | proved |
| `MoT.Lev.lemma_2_6` | `MoT/LevCone.lean` | proved |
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
| `MoT.Sfc.thm17_1` | `MoT/SfcCone.lean` | proved |
| `MoT.Sfc.lemma18_1` | `MoT/SfcCone.lean` | rests on 18._N4o, 18.5, 18.N18.6 |
| `MoT.Sfc.prop19_1` | `MoT/SfcCone.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19.N19.3 |
| `MoT.Sfc.lemma19_2` | `MoT/SfcCone.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19._N5ro, 19.N19.3, 19.N19.7, 21._H2o |
| `MoT.Sfc.lemma19_2_bead` | `MoT/SfcCone.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19._N5ro, 19.N19.3 |
| `MoT.Sfc.thm19_3` | `MoT/SfcConeDef.lean` | open itself |
| `MoT.Sfc.thm20_1` | `MoT/SfcInverse.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19.N19.7 |
| `MoT.Sk22.thm22_1` | `MoT/Sk22Join.lean` | proved |
| `MoT.Sk22.thm22_2` | `MoT/Sk22Join.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19.N19.3, 19.N19.7, 21._H2o |
| `MoT.Sfc.thm23_3` | `MoT/SfcInverse.lean` | open itself |
| `MoT.Lev.lemma_24_1` | `MoT/LevRecord.lean` | proved |
| `MoT.Lev.lemma_24_2` | `MoT/LevRecord.lean` | proved |
| `MoT.Sk24.thm24_3` | `MoT/Sk24Join.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19.N19.3, 19.N19.7, 21._H2o |
| `MoT.Sk24t.thm24_4` | `MoT/Sk24tJoin.lean` | proved |
| `MoT.S33P1.prop24_5` | `MoT/S33P1N245.lean` | proved |
| `MoT.Sk24t.thm24_6` | `MoT/Sk24tJoin.lean` | proved |
| `MoT.Sk25.thm25_1` | `MoT/Sk25Join.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19.N19.3 |
| `MoT.Sk25.thm25_2` | `MoT/Sk25JoinB.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19.N19.3, 19.N19.7, 21._H2o |
| `MoT.Sk26t.thm26_1` | `MoT/Sk26tJoin.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19.N19.3, 19.N19.7, 21._H2o |
| `MoT.Sk26.thm26_2` | `MoT/Sk26Join.lean` | proved |
| `MoT.Lev.lemma_27_1` | `MoT/LevTree.lean` | proved |
| `MoT.Lev.lemma_27_2` | `MoT/LevTree.lean` | proved |
| `MoT.Lev.lemma_27_2_time` | `MoT/LevTree.lean` | proved |
| `MoT.For.prop27_3` | `MoT/ForItems.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19._N5ro, 19.N19.3, 19.N19.7, 21._H2o, 23.T9 |
| `MoT.For.lemma27_4` | `MoT/ForItems.lean` | proved |
| `MoT.For.lemma27_4_double` | `MoT/ForItems.lean` | proved |
| `MoT.For.lemma27_4_wedge` | `MoT/ForItems.lean` | proved |
| `MoT.For.lemma27_5` | `MoT/ForItems.lean` | proved |
| `MoT.Lev.lemma_27_5_stable` | `MoT/LevTree.lean` | proved |
| `MoT.For.thm27_6` | `MoT/ForItems.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19._N5ro, 19.N19.3, 19.N19.7, 21._H2o, 23.T9 |
| `MoT.For.thm28_1` | `MoT/ForItems.lean` | proved |
| `MoT.For.thm28_1_forest` | `MoT/ForItems.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19._N5ro, 19.N19.3, 19.N19.7, 21._H2o, 23.T9 |
| `MoT.For.thm28_2` | `MoT/ForItems.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19._N5ro, 19.N19.3, 19.N19.7, 21._H2o, 23.T9 |
| `MoT.Zip.lemma29_1` | `MoT/ZipSweep.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19._N5ro, 19.N19.3, 19.N19.7, 21._H2o, 23.T9 |
| `MoT.Zip.lemma29_2_perimeter` | `MoT/ZipSweep.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19._N5ro, 19.N19.3, 19.N19.7, 21._H2o, 23.T9 |
| `MoT.Zip.thm31_1` | `MoT/ZipSweep.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19._N5ro, 19.N19.3, 19.N19.7, 21._H2o, 23.T9 |
| `MoT.Zip.thm31_1_sides` | `MoT/ZipItemsBase.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19._N5ro, 19.N19.3, 19.N19.7, 21._H2o, 23.T9 |
| `MoT.Lev.lemma_32_1` | `MoT/LevLadder.lean` | proved |
| `MoT.Zip.lemma33_1` | `MoT/ZipSweep.lean` | proved |
| `MoT.Zip.prop33_2` | `MoT/ZipSweep.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19._N5ro, 19.N19.3, 19.N19.7, 21._H2o, 23.T9 |
| `MoT.Zip.lemma34_1` | `MoT/ZipSlide.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19._N5ro, 19.N19.3, 19.N19.7, 21._H2o, 23.T9 |
| `MoT.Zip.lemma34_1_arcs` | `MoT/ZipSlide.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19._N5ro, 19.N19.3, 19.N19.7, 21._H2o, 23.T9 |
| `MoT.Zip.prop34_2` | `MoT/ZipSlide.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19._N5ro, 19.N19.3, 19.N19.7, 21._H2o, 23.T9 |
| `MoT.Zip.lemma35_1` | `MoT/ZipSlide.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19._N5ro, 19.N19.3, 19.N19.7, 21._H2o, 23.T9 |
| `MoT.Zip.thm35_2_law` | `MoT/ZipSlide.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19._N5ro, 19.N19.3, 19.N19.7, 21._H2o, 23.T9 |
| `MoT.Zip.thm35_2_lengths` | `MoT/ZipSlide.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19._N5ro, 19.N19.3, 19.N19.7, 21._H2o, 23.T9 |
| `MoT.Zip.thm35_2_unzip` | `MoT/ZipSlide.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19._N5ro, 19.N19.3, 19.N19.7, 21._H2o, 23.T9 |
| `MoT.Zip.thm35_2_zip` | `MoT/ZipSlide.lean` | rests on 18._N4o, 18.5, 18.N18.6, 19._N5ro, 19.N19.3, 19.N19.7, 21._H2o, 23.T9 |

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
| `MoT.Full.item1_10_any` | `MoT/FullEF.lean` | rests on 6 open statements |
| `MoT.Full.item1_11` | `MoT/FullC.lean` | rests on 1 open statement |
| `MoT.Full.item1_11_any` | `MoT/FullEJ.lean` | rests on 5 open statements |
| `MoT.Full.item1_12_any` | `MoT/FullEJ.lean` | rests on 5 open statements |
| `MoT.Full.item1_12_mesh` | `MoT/FullC.lean` | rests on 2 open statements |
| `MoT.Full.item1_13` | `MoT/FullD.lean` | proved |
| `MoT.Full.item1_14` | `MoT/FullE.lean` | proved |
| `MoT.Full.item1_15_every` | `MoT/FullE.lean` | rests on 10 open statements |
| `MoT.Full.item1_16` | `MoT/FullE.lean` | rests on 10 open statements |
| `MoT.Full.item1_16_all` | `MoT/FullE.lean` | proved |
| `MoT.Full.item1_16_any` | `MoT/FullEQ.lean` | rests on 10 open statements |
| `MoT.Full.item1_16_chain` | `MoT/FullEP.lean` | rests on 10 open statements |
| `MoT.Full.item1_17` | `MoT/FullE.lean` | rests on 10 open statements |
| `MoT.Full.item1_17_all` | `MoT/FullE.lean` | proved |
| `MoT.Full.item1_17_any` | `MoT/FullEU.lean` | rests on 10 open statements |
| `MoT.Full.item1_18` | `MoT/FullZD.lean` | rests on 10 open statements |
| `MoT.Full.item1_18_any` | `MoT/FullZD.lean` | rests on 10 open statements |
| `MoT.Full.item1_19` | `MoT/FullZD.lean` | rests on 10 open statements |
| `MoT.Full.item1_19_any` | `MoT/FullZD.lean` | rests on 10 open statements |
| `MoT.Full.item1_2` | `MoT/FullA.lean` | proved |
| `MoT.Full.item1_2_every` | `MoT/FullA.lean` | proved |
| `MoT.Full.item1_3` | `MoT/FullA.lean` | proved |
| `MoT.Full.item1_3_every` | `MoT/FullA.lean` | proved |
| `MoT.Full.item1_4_every` | `MoT/FullA.lean` | proved |
| `MoT.Full.item1_5` | `MoT/FullA.lean` | proved |
| `MoT.Full.item1_5_every` | `MoT/FullA.lean` | proved |
| `MoT.Full.item1_9` | `MoT/FullC.lean` | rests on 6 open statements |
| `MoT.Full.item1_9_all_times` | `MoT/FullC.lean` | rests on 4 open statements |
| `MoT.Full.item1_9_any` | `MoT/FullEI.lean` | rests on 6 open statements |
| `MoT.Full.item1_9_clock` | `MoT/FullC.lean` | proved |
| `MoT.Full.lemma19_2` | `MoT/FullC.lean` | rests on 9 open statements |
| `MoT.Full.lemma_2_3_whitened` | `MoT/FullP.lean` | proved |
| `MoT.Full.lemma_32_1_cadlagPath` | `MoT/FullVB.lean` | proved |
| `MoT.Full.lemma33_1_disks` | `MoT/FullZE.lean` | proved |
| `MoT.Full.locRemHomeo_dilate` | `MoT/FullVC.lean` | proved |
| `MoT.Full.measurableSet_cadlag` | `MoT/FullVF.lean` | proved |
| `MoT.Full.measurable_toCode` | `MoT/FullVF.lean` | proved |
| `MoT.Full.prop24_5_given_disk` | `MoT/FullP.lean` | proved |
| `MoT.Full.prop24_5_total_length` | `MoT/FullP.lean` | proved |
| `MoT.Full.prop27_3` | `MoT/FullG.lean` | rests on 6 open statements |
| `MoT.Full.thm19_3_half` | `MoT/FullC.lean` | rests on 1 open statement |
| `MoT.Full.thm22_2` | `MoT/FullD.lean` | rests on 6 open statements |
| `MoT.Full.thm23_3` | `MoT/FullC.lean` | rests on 1 open statement |
| `MoT.Full.thm25_1` | `MoT/FullF.lean` | rests on 4 open statements |
| `MoT.Full.thm27_6` | `MoT/FullG.lean` | rests on 10 open statements |
| `MoT.Full.thm35_2_law` | `MoT/FullVF.lean` | rests on 10 open statements |
| `MoT.Full.weldable_dilate` | `MoT/FullVC.lean` | proved |
| `MoT.S02CL.coneExc_limit` | `MoT/S02CL.lean` | proved |
| `MoT.S02CL.coneExc_spec` | `MoT/S02CL.lean` | proved |
| `MoT.S02CL.existsUnique_coneExc` | `MoT/S02CL.lean` | proved |
| `MoT.S24ADD.tag_cond` | `MoT/S24ADDB.lean` | proved |
| `MoT.S24ADD.tag_sizes` | `MoT/S24ADDB.lean` | proved |
| `MoT.S24ADD.thm24_4_image` | `MoT/S24ADDC.lean` | proved |
| `MoT.S24ADD.thm24_4_measures` | `MoT/S24ADDA.lean` | proved |
| `MoT.S24ADD.thm24_6_finite` | `MoT/S24ADDA.lean` | proved |
| `MoT.Items.item_1_1` | `MoT/ItemsA.lean` | proved |
| `MoT.Items.item_1_2` | `MoT/ItemsA.lean` | proved |
| `MoT.Items.item_1_3` | `MoT/ItemsA.lean` | proved |
| `MoT.Items.item_1_3_exponent` | `MoT/ItemsA.lean` | proved |
| `MoT.Items.item_1_4` | `MoT/ItemsA.lean` | proved |
| `MoT.Items.item_1_5` | `MoT/ItemsA.lean` | proved |
| `MoT.Items.item_1_6` | `MoT/ItemsA.lean` | proved |
| `MoT.Items.item_1_7` | `MoT/ItemsA.lean` | proved |
| `MoT.Items.item_1_8` | `MoT/ItemsA.lean` | proved |
| `MoT.Items.item_1_9` | `MoT/ItemsB.lean` | rests on 6 open statements |
| `MoT.Items.item_1_10` | `MoT/ItemsB.lean` | rests on 6 open statements |
| `MoT.Items.item_1_11` | `MoT/ItemsB.lean` | rests on 5 open statements |
| `MoT.Items.item_1_11_halves` | `MoT/ItemsB.lean` | rests on 6 open statements |
| `MoT.Items.item_1_11_scale` | `MoT/ItemsB.lean` | rests on 1 open statement |
| `MoT.Items.item_1_12` | `MoT/ItemsB.lean` | rests on 5 open statements |
| `MoT.Items.item_1_13` | `MoT/ItemsB.lean` | rests on 6 open statements |
| `MoT.Items.item_1_13_brownian` | `MoT/ItemsB.lean` | proved |
| `MoT.Items.item_1_14` | `MoT/ItemsC.lean` | proved |
| `MoT.Items.item_1_14_quotient` | `MoT/ItemsC.lean` | proved |
| `MoT.Items.item_1_14_sides` | `MoT/ItemsC.lean` | proved |
| `MoT.Items.item_1_15` | `MoT/ItemsC.lean` | rests on 10 open statements |
| `MoT.Items.item_1_16` | `MoT/ItemsC.lean` | rests on 10 open statements |
| `MoT.Items.item_1_17` | `MoT/ItemsC.lean` | rests on 10 open statements |
| `MoT.Items.item_1_18` | `MoT/ItemsD.lean` | rests on 10 open statements |
| `MoT.Items.item_1_19` | `MoT/ItemsD.lean` | rests on 10 open statements |
| `MoT.Pf.S01_E3.IsBrownianExcursion.reverse` | `MoT/Pf/S01_E3.lean` | proved |
| `MoT.Pf.S02_B6b.localTime_perfect` | `MoT/Pf/S02_B6b.lean` | proved |
| `MoT.Pf.S27_F1.recovery` | `MoT/Pf/S27_F1e.lean` | proved |
| `MoT.Pf.S27_F3.f3_density` | `MoT/Pf/S27_F3l.lean` | proved |
| `MoT.Pf.S27_F3.f3_lineTime_pure_jump` | `MoT/Pf/S27_F3k.lean` | proved |
| `MoT.Pf.S27_F3.f3_strong_markov` | `MoT/Pf/S27_F3.lean` | proved |
| `MoT.Pf.S27_F5.f5_intervals_order` | `MoT/Pf/S27_F5.lean` | proved |
| `MoT.S02BS.gapMeasure` | `MoT/S02BS.lean` | proved |
| `MoT.S02BS.n2_C8b_x` | `MoT/S02BS.lean` | proved |
| `MoT.S02C9.sampled_compensated` | `MoT/S02C9.lean` | proved |
| `MoT.S02C9.sampled_moments` | `MoT/S02C9.lean` | proved |
| `MoT.S02C9.sampled_same_sigma` | `MoT/S02C9.lean` | proved |
| `MoT.S03TW.f1_translate` | `MoT/S03TW.lean` | proved |
| `MoT.S03TW.f3_split` | `MoT/S03TW.lean` | proved |
| `MoT.S03TWN.n7_bead` | `MoT/S03TWN.lean` | proved |
| `MoT.S03TWN.n7Split` | `MoT/S03TWN.lean` | proved |
| `MoT.S06P4B.packing` | `MoT/S06P4B.lean` | proved |
| `MoT.S06P8.lists` | `MoT/S06P8.lean` | proved |
| `MoT.S08F.chart_of_driver_chord` | `MoT/S08F.lean` | proved |
| `MoT.S08F.chart_of_driver_disk` | `MoT/S08F.lean` | proved |
| `MoT.S08I.n8i1` | `MoT/S08IH.lean` | proved |
| `MoT.S08K.n8k1` | `MoT/S08K.lean` | proved |
| `MoT.S11C1.coupling'` | `MoT/S11C1B.lean` | proved |
| `MoT.S13S2R.inner_ray` | `MoT/S13S2R.lean` | proved |
| `MoT.S16C2L.n16_C2c` | `MoT/S16C2L.lean` | proved |
| `MoT.S16C2L.n16_C2l` | `MoT/S16C2L.lean` | proved |
| `MoT.S16ON.chords` | `MoT/S16ONC.lean` | proved |
| `MoT.S16ON.n16_C2c_on` | `MoT/S16ON.lean` | proved |
| `MoT.S16ON.pair_of_rays_on` | `MoT/S16ON.lean` | proved |
| `MoT.S16ON.pieces_on` | `MoT/S16ON.lean` | proved |
| `MoT.S17BS.n17_7` | `MoT/S17BSB.lean` | proved |
| `MoT.S23BR.n23_T2_labels` | `MoT/S23BR.lean` | proved |
| `MoT.S24J.n24_J2` | `MoT/S24J.lean` | proved |
| `MoT.S24N8B.n8_rootedField` | `MoT/S24N8B.lean` | proved |
| `MoT.S25FL6.n25_Fl6` | `MoT/S25FL6A.lean` | proved |
| `MoT.S25FL6.n25_Fl6_area` | `MoT/S25FL6B.lean` | proved |
| `MoT.S26F.n26_F` | `MoT/S26F.lean` | rests on 4 open statements |
| `MoT.S26J2.n26_J2` | `MoT/S26J2.lean` | rests on 5 open statements |
| `MoT.S26QA.area_borel` | `MoT/S26QA.lean` | proved |
| `MoT.S26QA.area_moment` | `MoT/S26QA.lean` | rests on 6 open statements |
| `MoT.S26TR16.n26_Tr16` | `MoT/S26TR16.lean` | rests on 6 open statements |
| `MoT.S26TR16.n26_Tr16b` | `MoT/S26TR16.lean` | rests on 6 open statements |
| `MoT.S26TR2.n26_Tr2` | `MoT/S26TR2.lean` | proved |
| `MoT.S26TR4.n26_Tr4` | `MoT/S26TR4.lean` | proved |
| `MoT.S26TRA.n26_Tr1` | `MoT/S26TRA.lean` | rests on 5 open statements |
| `MoT.S26TRH.n26_TrH` | `MoT/S26TRH.lean` | rests on 6 open statements |
| `MoT.S27O3.bandJump_bij` | `MoT/S27O3P.lean` | proved |
| `MoT.S27OA.n27_O1` | `MoT/S27OA.lean` | proved |
| `MoT.S27UA.n27_U1` | `MoT/S27UA.lean` | rests on 6 open statements |
| `MoT.S32L6C.n32_L6c` | `MoT/S32L6C.lean` | proved |
| `MoT.Sk27.g2_chord` | `MoT/Sk27JoinC.lean` | proved |
| `MoT.Sk27.rootLen_chart` | `MoT/Sk27JoinD.lean` | proved |
| `MoT.Sk31.infSet_regen` | `MoT/Sk31Join.lean` | proved |
| `MoT.S35TP.full_topology` | `MoT/S35TP.lean` | rests on 10 open statements |
| `MoT.S35TP.determined` | `MoT/S35TP.lean` | proved |
| `MoT.S14HS.line_quotient` | `MoT/S14HS.lean` | proved |
| `MoT.S14HS.zero_is_quotient` | `MoT/S14HS.lean` | proved |
| `MoT.S14HS.singly_quotient` | `MoT/S14HS.lean` | proved |
| `MoT.S14HS.doubly_quotient` | `MoT/S14HS.lean` | proved |
| `MoT.S14HS.glued_is_quotient` | `MoT/S14HS.lean` | proved |
| `MoT.S14HS.record_is_quotient` | `MoT/S14HS.lean` | proved |
| `MoT.S14HS.ae_forestedWedge` | `MoT/S14HS.lean` | proved |
| `MoT.S14HS.ae_doublyForestedWedge` | `MoT/S14HS.lean` | proved |
| `MoT.S29AR.lemma29_2` | `MoT/S29AR.lean` | rests on 10 open statements |
| `MoT.S29AR.lemma29_2_area` | `MoT/S29AR.lean` | rests on 10 open statements |
| `MoT.S29AR.lemma29_2_interior` | `MoT/S29AR.lean` | rests on 10 open statements |
| `MoT.S25LK.flats_of_text` | `MoT/S25LK.lean` | rests on 6 open statements |
| `MoT.S25LK.flats_link` | `MoT/S25LK.lean` | rests on 6 open statements |
| `MoT.S25LK.link` | `MoT/S25LKC.lean` | proved |
| `MoT.S27IS.lemma27_4_line` | `MoT/S27IS.lean` | proved |
| `MoT.S27IS.lemma27_4_presented` | `MoT/S27IS.lean` | proved |
| `MoT.S27IS.lemma27_4_wedges` | `MoT/S27IS.lean` | proved |
| `MoT.S27IS.lemma27_5_line` | `MoT/S27IS.lean` | proved |
| `MoT.S27IS.lemma27_5_every` | `MoT/S27IS.lean` | proved |
| `MoT.S14LR.distinguishable` | `MoT/S14LR.lean` | proved |
| `MoT.S14LR.mutuallySingular` | `MoT/S14LR.lean` | proved |
| `MoT.S14LR.space_tells_side` | `MoT/S14LR.lean` | proved |
| `MoT.S14LR.reflection_of_records` | `MoT/S14LR.lean` | proved |
| `MoT.S14LR.reflection` | `MoT/S14LR.lean` | proved |
| `MoT.S14LR.reflection_exchanges` | `MoT/S14LR.lean` | proved |

Left out: `MoT.Anc.anc_4_text_cont` (not needed: its only use, the continuity at the critical weight, is proved directly (13.W)).
