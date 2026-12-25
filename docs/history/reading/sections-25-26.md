# Sections 25 and 26

> **Working paper of 24 December 2026.** A reading of the text by an AI agent. It was written before the proofs. All 98 numbered statements are proved now: see [`SCOPE.md`](../../SCOPE.md) and [`OPEN.md`](../../../OPEN.md).

Reading by group L, 24 December 2026. The text is `paper/proof.tex`.

**Verdict.**
1. All six statements (25.1 to 25.4, 26.1, 26.2) and the running text are true as written, for 2 < k < 4. For k ≤ 2 the sections are empty; k = 4 is not included.
2. No error. Eleven gaps, all repaired below; none changes a statement that is used later. No open mathematical question.
3. The hard half of 25.1 is already in the IG library: the reversed filling *is* the critical chord with independent rooted fillings put in. **Tested in Lean** (a test file, no `sorry`, three standard axioms).
4. 25.2 should be proved in the closed bead, not with the plane components U_t. The identity between the two stands only inside the proof of node 48.4, and nothing else needs U_t.
5. **To leave out:** 25.3 and "Visits to a bank" (used by nothing); 25.4 (used once, replaced by a node on n60_4 and n64_1); the whole estimate `eq:terminal` (a uniform limit already does its work). Saves about 2,300 lines.
6. 26.1 is the main item: comparison of records, a coupling, and a subsequence argument. Every step holds.
7. Two things must become statements elsewhere: the decoder of an interval record from the increments (§23, the reading of Section 23 T8) for almost every *start*, and the existence of the beads of the past at rational times (§22).
8. Size: 25: 11 nodes, about 3,450 lines. 26: 16 nodes, about 6,550 lines. **Together 27 nodes, about 10,000 lines.** Optional: 25.3 (500), 25.4 (1,200).
9. Can begin now, waiting for no other section: Fl1, Fl11, Tr3, Tr8, Tr10.
10. Bottleneck: Tr9, Tr11, Tr13; they need the final forms of 24.2, 24.3, 24.6, 24.10.

*Method.* Every line was re-derived before `paper/whole-check.md` was opened; that file adds no objection here. The passages of the edition cited by these sections were compared with the Lean statements. Names marked ✓ were used in a file that Lean accepts; the other names were read in the sources. Line counts are estimates. In the table of `MAP.md` the descriptions of 26.1 and 26.2 are interchanged: 26.1 is the theorem, 26.2 the comparison lemma.

Notation: K = 16/k ∈ (4,8), `narrow K`; p = 4/k ∈ (1,2); δ_K = K/2 − 4 = `crit K` ∈ (−2,0); wedge weight of a half w = 2 − k/2.

---
## 1. Check, line by line

### Gaps and repairs

| | Place | Gap | Repair |
|---|---|---|---|
| **G1** | 25.1, proof, 1st and 2nd paragraph | "The paired filling is the splicing" is argued through seven passages of the edition. | It is a short chain of proved nodes: n48_5, n68_3, n51_3, n49_4 (node Fl1 ✓). |
| **G2** | 25.1, flats of U_t; 25.2 | The component at zero of ℂ∖F_t is identified with a component in the closed bead. This stands only in the *proof* of 48.4 (U_t ∩ C = V_t), in no statement. | Do not use U_t. Say 25.1 and 25.2 with V_t, the survivor in the bead (nodes Fl7 to Fl10). Only 25.3 mentions U_t. |
| G3 | 25.1, "independent rooted fillings, kernels use only root and side" | n49_4 gives the splicing for each field, not the conditional law given the chord. | Third clause of n51_1 (conditional product over the boundary tree) with n49_4, clause 3 (all boundary branches follow the chord) ✓. The side is part of `Fusion.code`, so it is fixed by the tree, also at K = 6. |
| G4 | 25.1, "prime-end disk" | 27.3 needs that the disk map of a component extends continuously to the closed disk, for all components at once (the reading of Sections 27 and 28, GapA). 25.1 does not say it. | `Fusion.marked` contains it (`Extended d.chart half d.cell`); `perimeterWord` even gives a Jordan disk and an injective chart. Put into Fl2. |
| G5 | 26, running text, "the main chord traces its boundary" | Needed: each boundary point of a component has a visit *at or after b'* (the reading of Sections 27 and 28, GapC). | Direct: `Curve.born` contains `frontier V ⊆ (c.part 0 t).trace`, i.e. the boundary is traced before the birth in inward order, so at retained times ≥ b'. Node Fl4. |
| G6 | 25.2, converse | Used without a source: distinct values of local minima; "goes lower immediately after b'"; the open past bead at a rational cut. | the reading of Sections 1 and 2 nodes A5 and C5(e); §22 for the half, reversed and moved to all rational times (the reading of Sections 27 and 28, GapD). |
| G7 | 25.2, first inclusion | "Thus U_T is in the first set": U_T is connected, but *which* of the two sets contains it needs a point. | The survivor accumulates at the opening of the bead, which is not in β([a,T]). Case a = opening excluded: one coordinate at b' would link b' to the opening, but the opening has one visit. |
| **G8** | 26, "first observation" | "A single Borel function gives X_I" for almost every start and *relative* labels. 23.3 does not state it; the argument is in its proof. | State it in §23 or as Tr1. |
| G9 | 26.1, `eq:window` | "Couple by equality on the common part", then "disintegrate", for all n over one sample. | Abstract lemma Tr8. |
| G10 | 26.1, "Identifying all possible limits" | Curves are only tight, the data converge in law; the text treats both by one compact set and quotes three theorems of Billingsley. | Abstract lemma Tr10 with a tight part and a convergent part. |
| G11 | 26.1, "the actual field has ordinary boundary length l" | The rule for the length is argued in "either chart" and with resampled marks. | In the limit law the length is a Borel function of the *centred* area, almost surely. Put this in the definition of the good set G. The actual disk then has perimeter l because its centred area is that of a point of G. |

### What was verified

**25.1.** `ordinaryprojection` is n34_4 and n34_5; `lowerblock` n48_1; `lowerchord` n48_3; `loweroccupied` n48_4; `loweralltargets` n48_5; `rootedfilling` n49_2; `subcriticalbubbles` n49_4; `lowcellpast` n67_2; `mixedstoppedorder` n68_3; all proved. δ_K > −2 iff K > 4, and δ_K < K/2 − 2 always, so the chord meets both banks; "visits the entire original boundary" is `frontier half ⊆ c.trace`. Direction: the filling of a future bead runs from its opening (inner) to its closing (outer end); reversed, it starts at the outer end, as `pairedFill` starts at 0 and ends at `pole`. Intervals have positive length since each component has positive area. Distinct components are swallowed at distinct chord times (`singleBirths`). The bead decomposition and the quantum clock do not disturb the orders.

**Spatial coordinates and visit times.** Correct, and a needed warning. The argument that a continuous surjection of an interval onto the closed disk cannot have unique times over the open disk is right (properness gives a continuous inverse; the punctured disk is connected, the punctured interval is not). Uniqueness of times holds for *prescribed* points, for countable prescribed lists, and for almost every point of a measure fixed beforehand. Reading a filling at all times that map into V needs no uniqueness.

**25.2.** Both inclusions re-derived; with G2, G6, G7 the proof is complete. Checked separately: a chain of links with all times < T cannot pass over a strict ancestor a of T; at a > opening the next return gives η(a) ∈ η([T,∞)); the two cases a < s and a = s; compactness of the bad set for weak ancestors in [0,v] when t_n ↑ t; density of the good times (local time diffuse, full support in F, countably many gap ends).

**25.3.** True. The example was rebuilt: a gap (a,b') of L, a simultaneous record w just after b', the last visit t of the level Z^L_w before b', the last visit s of Z^R_w before a; then t ~_L w ~_R s. Used by nothing.

**Visits to a bank.** True, same example seen from a rational q ∈ (s,a). Used by nothing.

**25.4.** True. Orientation: a right passive force leaves the component on the *left* of the inward chord; the chord then runs counterclockwise round it and the inserted loop clockwise. First hits: for almost every x no link to another time, because levels of simultaneous records from rational cuts are null.

**26, before the theorem.** Intensity c l^{−1−p}; weighted by l and normalized on (1,∞) it is (p−1) l^{−p}, a probability since p > 1. The change of weight affects l only.

**26.2.** True. Three hypotheses are not needed: that the ends of β agree, that the occupation is diffuse, that it has full support. Needed: β maps onto the closed disk (automatic), its ends lie on the circle (automatic), β(t) ∈ 𝔻 for a dense set of t.

**`eq:terminal`.** True: the h-transform, the comparison with distance to one side and the three-dimensional Bessel motion are right. It is not needed (point 2).

**Suffix minimum < l.** True; needed here and in 27.3. At b' both coordinates would be simultaneous minima from a rational q, one of them at a depth known at q; such depths form a null set.

**26.1.** *ℚ_m:* absolutely continuous with respect to the sample because ∫_1^∞ l·l^{−1−p}dl < ∞ and the clock label is bounded. *Two samples given (e,ζ):* records agree on the grid, 26.2 for a constant sequence gives the automorphism, equal roots fix it after centring. *Reversal:* the reversed order at scale c₁ has path c₁𝔰Z_{−t/c₁²}, with 𝔰 the exchange of colours; hence e_n(u) = R_n^{−1}𝔰(Z_{T−R_n²u} − Z_T). *Windows:* left end u_n, right ends in a mesh below u_n/2; if ζ lies between two of them, equality on the window below ζ covers [u_n, ζ−u_n]. *Offsets:* one uniform Δ, drawn after the coupling; starts a+Δ+q and −T/R_n²+Δ+q avoid null sets because the ambient laws are absolutely continuous. *Limits:* the occupation of β is the limit area, so β(t) ∈ 𝔻 for almost every t and 26.2 applies. *Bank:* right bank of the tagged bead in the prefix direction, remaining length h plus o(1); the point at clockwise distance h from the root for j = L. *Side:* checked in a second way (point 2): the inward chord visits the points in increasing h, clockwise, so the component is on its right. *All jumps:* lengths 1/δ, areas 1/δ², labels δ^{−p}. *Product:* 2.6 is about marks given the sampled path; the output is a function of its own mark. The warning that T must not be added to the conditioning is right: T reveals the areas.

**Order of `l`-labels.** In the deleted interval the heights increase; the outer contour later follows them by decreasing height, so counterclockwise on L and clockwise on R. Correct, and used in 27 and 40b.

**Area at perimeter l.** With A the whitening map and p = π/θ: density |A(0,l)|^{2p} t^{−p−1} e^{−|A(0,l)|²/2t} / (2^pΓ(p)); i.e. |A(0,l)|²/(2G_p). The moment of order p/2 is finite because E G_p^{−p/2} < ∞.

---
## 2. The shortest valid way

- **25.1:** no new argument in the half-plane (Fl1 ✓). What is left is the transport to the beads.
- **U_t dropped** (G2). Everything later is said in the closed bead or in the closed disk of a component.
- **25.3 and "Visits to a bank" left out.** With them goes the only use of Lemma 2.5 (the reading of Sections 1 and 2 says the same).
- **25.4 left out.** It serves one clause, "j = L is the right side of the inward chord". Instead: Fl11 reads the side from the order in which the *chord* visits the boundary, a library fact; Tr14 finds this order from Z. No uniqueness on the banks of a filling, no survivor blocks. If Fl11 should fail, 25.4 is the fallback, 1,200 lines.
- **`eq:terminal` left out.** Let r_n(h) be the last time e_n^L = h. Uniform convergence sends β_n on [0,u_n] and on [ζ−u_n,ζ] to the root. But β_n(r_n(h)) cuts off boundary length tending to h ∈ (0,l), so it stays away from the root. Hence r_n(h) ∈ [u_n,ζ−u_n] for large n, where e_n = e, and r_n(h) = r(h) as soon as r(h) ≤ ζ−u_n. The last line of `eq:window` is dropped, and with it the use of 24.1 in §26. Saves about 600 lines. (24.2 itself may still need 24.1.)
- **G11:** no comparison of charts; the length is a function of the centred area.
- **Weaker statements suffice.** For the 19 items, 26.1 is needed for the actual jumps of the actual sample only. "Kernels for every perimeter" is the scaling definition of `diskAt`, no proof.
- **From the libraries** (names from `the library map`): Montel `QZ.CA.montel`, automorphisms of the disk `IS.exists_eqOn_mul_diskMobius_of_isConformalBijection`, Prokhorov `IS.Prokhorov.exists_subseq_tendsto_of_isTightMeasureSet`. Missing and small: maximal coupling (Tr8).
- **For the 19 items** needed: Fl1 to Fl11, Tr1 to Tr16. They serve items 1.13 to 1.15 through §27, and §§28, 29, 35.

### What later sections take from here

| Later | Takes | Node |
|---|---|---|
| 27.3 | closed-disk map of each component; links inside a gap are equalities in this disk; suffix minimum at height in (0,l); position of r(h); gaps = erased intervals; ∂D visited after b' | Fl2, Fl4, Fl10, Tr5, Tr13 |
| 27.6 | law of the insertions given the chord depends on root and side only, side = colour; reading a filling at all times mapping into V | Fl2, Fl5, Tr14 |
| 28.1 | 25.1 with weights and sides | Fl2 |
| 29, 35 | area = l²V, V independent of l, moments; conditional area not constant | Tr16 |
| 40b | outer contour counterclockwise on L, clockwise on R | Tr13, Tr14 |

---
## 3. Node texts for Lean

Difficulty: 1 routine, 2 careful, 3 hard. Common setting: 2 < k < 4, K = 16/k, h the cone field, η the plane curve in quantum time, Z its path, F the ancestor-free set with gaps (a,b'), all from the earlier sections. "IG" = `IGBlueprint`. In the half-plane model the *outer* end of a bead (its closing) is the point 0, the *inner* end (its opening) is `pole`; so the direction of `pairedFill` is the inward one.

### Section 25

**Fl1. The splice in the half-plane** (diff. 1, 60 lines; done as a test, a test file ✓).
*Statement.* Let `narrow K` and w = `criticalPair K`. (a) w has the profiles `filling K`, `twoEnded K`, `stoppedProfile K`, `branching K`. (b) `pairedFill K =ᵐ[w.field K] insertedFill K w`. (c) For every list z with `inHalf z`, for almost every g: `chordInsertions K w g z (pairedFill K g)`. (d) For every good `BoundaryList` e the fields of the cells of `boundaryTree K w e` are, given the tree, independent with the law `rootLaw` of root and side. (e) For v ∈ `frontier half`, almost surely `targetBranch K w v g = (graphPath K w g).through {v}`.
*Uses:* `n48_5`, `n68_3`, `n51_3`, `n49_4`, `n51_1`, `Lib.N7_1.legal_adj`, `cum_adj_left`, `cum_adj_right` ✓.

**Fl2. The chord and its insertions in the beads (25.1)** (diff. 2, 700 lines; cut: one bead, then the chain).
*Statement.* In the future half at 0, given the wedge (chain of beads with field), choose for each bead the chart (ℍ; closing 0, opening ∞). Let A_D be the filling of bead D read inwards, without its clock. Then given the wedge the A_D are independent with the law of `pairedFill K` under w.field K. Hence there are chords Γ_D, given the wedge independent of law `adjLaw K (crit K) (crit K)`, with, almost surely for all D:
(i) A_D collapses to Γ_D by a monotone map T_D (`collapse half pole`); Γ_D contains the boundary of D; each component V of the complement of Γ_D has one birth (`singleBirths`);
(ii) for each V the nondegenerate block of A_D over the birth is a closed interval [c_V,d_V] of outward time, both ends at the root of V;
(iii) V has a chart from the closed half-plane onto its closure in D, continuous and injective, root ↦ `pole`; the block is the image of `rootFill K side` of the field of V;
(iv) given wedge and all Γ_D, the blocks in these charts are independent, the kernel depends only on root and side, and root and side are functions of Γ_D.
*Proof.* 19.1: given the wedge the bead fillings are independent unweighted chordal fillings; n48_5 turns the reversed ones into `pairedFill`. The law of the filling is invariant under dilations, so the choice of chart does not matter. Apply Fl1 in each bead with an independent field; the splice is a function of the pair (chord, blocks), so the law statement transfers to any sample of the filling (`condDistrib`). (iv): Fl1(d) for a boundary list which reaches all components; by Fl1(e) its tree is generated by the chord.
*Uses:* Fl1, 19.1, `n48_3`, `n60_3` (`perimeterWord`: Jordan disk, injective chart), `n36_2`, `N36_2FinScl`.
*Remark.* The field of the IG model is an auxiliary variable, not the quantum field.

**Fl3. The chord is null and the clock** (diff. 1, 200 lines).
*Statement.* Almost surely for all D: the quantum area of Γ_D is 0; d_V − c_V is the quantum area of V, positive; the occupation of the block is the quantum area on V.
*Proof.* `n35_4`: a prescribed point is avoided (K < 8). Chord and field are independent given the bead; Tonelli against the fixed area measure. Then the occupation formula of 17.1 on the bead. V is open, not empty, and the area has full support.
*Uses:* Fl2, 17.1, 3.1.

**Fl4. Who visits a component** (diff. 2, 250 lines).
*Statement.* Almost surely, for all D and V: (a) A_D(t) ∈ V implies t ∈ (c_V,d_V); (b) the closure of V in D is the image of [c_V,d_V]; (c) every point of ∂V has a visit at a time in [d_V,∞) which lies in no (c_W,d_W); (d) V is open in ℂ after the projection of the bead, the projection is injective on V, and η(t) ∈ V implies t ∈ (c_V,d_V).
*Proof.* (a), (b) from `singleBlock` and `inserted`. (c) `Curve.born`: ∂V lies in the chord before the birth; inward before means outward after. (d) the open bead injects into the plane, and the past and the other beads miss it (22, 19.1).
*Uses:* Fl2, 19.1, §22. *Repairs* the reading of Sections 27 and 28, GapC.

**Fl5. Reading a filling at all times** (diff. 1, 120 lines).
*Statement (deterministic).* g : closed disk → X continuous, X Hausdorff, g injective on 𝔻 with g(𝔻) = V open, g^{-1} continuous on V, g(∂𝔻) ∩ V = ∅; B : [c,d] → closed disk continuous, and {t : B(t) ∈ 𝔻} dense. Then B(t) = g^{-1}(g(B(t))) whenever g(B(t)) ∈ V, and g∘B determines B. The rule is Borel in (g, g∘B).
*Uses:* nothing. Used in 27.6.

**Fl6. Prescribed points are visited once** (diff. 2, 250 lines).
*Statement.* For a prescribed countable list in the open half-plane, `pairedFill K` visits each point once almost surely; the same for `rootFill K s`. For a finite measure m on V, fixed before the filling, almost every point is visited once; in particular for the quantum area given wedge and chord.
*Proof.* `denseVisits z` holds in the statement of n49_2 for each prescribed list; for the two-ended filling `physicalFilling` (n36_2). Then Tonelli; the set of points visited once is Borel by compactness.
*Uses:* `n36_2`, `n49_2`, Fl2.

**Fl7. Every time outside F is in a filling interval** (diff. 2, 400 lines).
*Statement.* Almost surely every t > 0 with t ∉ F lies in some (c_V,d_V).
*Proof.* First, t is not the end of a bead: these ends are simultaneous records and have no ancestor. Let t lie in the open interval (o,e) of bead D and a < t be a strict ancestor through some T > t, in D. The case a < o is excluded, since Z_o would be above Z_a in both coordinates while o is a simultaneous record. In the same way the exit b(a) is ≤ e. If a = o, the coordinate that returns at b(a) links o to b(a); the opening of a bead has one visit and differs from the closing; excluded. So a > o. Let β be the curve in closed D and V_s the component of D ∖ β([s,e]) which accumulates at the opening. Put R = β([T,e]). By the next return after T, β(a) ∈ R. The sets β([o,a]) ∖ R and β([a,T]) ∖ R are relatively closed, they cover D ∖ R, and they are disjoint: a common point gives a chain of links (21.2 for the half) from a time ≤ a to a time ≥ a. If one of its times is ≥ T, the point is in R. If one is a, the same. Otherwise a link passes over a, while both coordinates on (a,T) are above their values at a; excluded. V_T is connected, and near the opening it is not in β([a,T]), since the opening has one visit. So V_T ∩ β([a,T]) = ∅, hence V_a = V_T, and the inward chord does not move on [a,T]. So [a,T] lies in one interval of constancy, which is nondegenerate, hence it is a block [c_V,d_V] (n48_3, `fillsBefore`; a nondegenerate block contains a visit of the dense list). As t ∈ (a,T), t ∈ (c_V,d_V).
*Uses:* Fl2, 21.2 (half), §22, the reading of Sections 1 and 2 C4, C5.

**Fl8. No weak ancestor at a retained time** (diff. 2, 450 lines).
*Statement.* s is a *weak ancestor* of t if s < t and Z^i_s = min_{[s,t]} Z^i for i = L, R. (a) Almost surely, if t ∈ F, t > 0, and t is not the right end of a gap, then t has no weak ancestor in [0,t). (b) (every continuous path) If t has no weak ancestor in [0,v], v < t, and t_n ↑ t, then for large n t_n has none in [0,v]. (c) Almost surely such t are dense in F.
*Proof.* (a) s = 0 is excluded by oscillation. By distinct local minima each coordinate returns at most once to its value at s inside (s,t), so s is a strict ancestor on some (s,s+ε); s lies in a [a,b') of a gap with b' ≤ t. If a < s, the returning coordinate satisfies Z^i_{b'} = Z^i_a < Z^i_s; contradiction. If a = s, then b' < t as t is not a gap end, and Z^i goes below Z^i_{b'} = Z^i_s immediately after b'. (b) Limits of weak ancestors are weak ancestors. (c) The local time is diffuse with support F; gap ends are countable.
*Uses:* the reading of Sections 1 and 2 A5, C4, C5(e), B6.

**Fl9. Retained times are in no filling interval** (diff. 3, 450 lines).
*Statement.* Almost surely (c_V,d_V) ∩ F = ∅ for all V.
*Proof.* If not, by Fl8(c) there is t ∈ F ∩ (c_V,d_V) as in Fl8(a). Take a time v ∈ (c_V,t) of the dense list (rational times; each has a point visited once) with η(v) ∈ V. Take rationals t_n ↑ t, t_n > v. For large n t_n has no weak ancestor in [0,v]. By §22 for the past at t_n (reversal, colours exchanged) there is no residual time of the past in [0,v]; so 0 and v lie in the open traversal interval of one bead E of the past at t_n. Points visited once lie in the open bead, so η(0), η(v) ∈ E, E is open and connected in ℂ and misses η([t_n,∞)). But η(0) ∉ V, by Fl4(d). A path in E from η(v) to η(0) meets ∂V, and ∂V ⊂ η([d_V,∞)) ⊂ η([t_n,∞)) by Fl4(c). Contradiction.
*Uses:* Fl4, Fl6, Fl8, §22 at all rational times (the reading of Sections 27 and 28 GapD), 17.1.

**Fl10. Proposition 25.2** (diff. 1, 150 lines).
*Statement.* Almost surely the family of the intervals (c_V,d_V) equals the family of the gaps (a,b') of F. The chord Γ_D read outwards is the curve t ↦ β_D(t), t ∈ F, with the two ends of each gap identified. The ends of the beads lie in F.
*Proof.* Fl7 and Fl9: the two open sets are equal; two intervals (c_V,d_V) are disjoint, and so are gaps, so the components agree. T_D is constant exactly on the blocks.
*Uses:* Fl2, Fl7, Fl9. Used in 26.1, 27.3, 27.6.

**Fl11. The side from the order of the chord** (diff. 2, 400 lines).
*Statement.* Let `narrow K`, w = `criticalPair K`, u in the open half-plane. For almost every g, with d = `fusedAt K w g u`: if x < y are real, and `d.chart (realPt x)`, `d.chart (realPt y)` are each visited once by `d.past`, then: d.side = right implies that x is visited before y; d.side = left implies y before x. With Fl2: the same for all components of all beads.
*Proof.* n60_4 gives s, I, T with `oldLap s I T`; n64_1 gives d.side = s. By definition I projects to `d.perimeter s`, which runs through the real points from +∞ to −∞ for s = right and from −∞ to +∞ for s = left. I is an initial piece of `oldBanks s`, and `oldShape` contains `encloses`, hence `ordered`, hence `BackwardsOn d.old (oldBanks s)`: the lifted chord visits the points of I in the opposite order. `d.old` projects to `d.past`, so points visited once have the projected order. All components: a dense list of u.
*Uses:* `n60_4`, `n64_1` (IG); definitions in `S60LapData.lean`, `RadialCover.lean`, `RoundBands.lean`, `CounterBands.lean`.
*Check of the orientation.* Right: x increases, that is counterclockwise round the component, so the component is on the left of the inward chord, as the text says.

*Optional.* **Fl12 = 25.3** (500 lines; needs also U_t = V_t, n48_4 with its proof, and Lemma 2.5). **Fl13 = 25.4** (1,200 lines; two-ended fillings by first hits, then survivor blocks; needs the law of the field in the survivor at `rootCut`, which is in `Lib/N49_2FinDefs.lean`, not in the statement of n49_2).

### Section 26

**Tr1. The decoder for almost every start** (diff. 2, 500 lines; best placed in §23).
*Statement.* recAt(s,d) = record of η on [s,s+d] with the labels s+q, q ∈ ℚ ∩ (0,d), together with the increments. There are Borel maps Φ_d, d ∈ ℚ, d > 0, such that almost surely for Lebesgue-almost every s ∈ ℝ, for all d: recAt(s,d) = Φ_d((Z_{s+u} − Z_s)_{0≤u≤d}). The same Φ_d serves: every law absolutely continuous with respect to the plane law; the sample rescaled by c in length and c² in time; the reversed order with colours exchanged. If a random time σ is given and Δ is uniform on [0,1], independent of the sample and σ, then almost surely the identity holds at all s = σ + Δ + q, q ∈ ℚ.
*Proof.* 23.3 on [0,d] (its proof gives bounded intervals); stationarity up to similarity; the record does not change under similarities; Fubini.
*Uses:* 23.3 and the reading of Section 23 T8, 17.1, 19.3.

**Tr2. Records seen in the disk** (diff. 2, 300 lines).
*Statement.* Let O be a component V as in Fl4, or an open bead of the past at a rational time, with traversal interval (c,d), closed-disk curve β and disk map g. For [s,t] ⊂ (c,d): the interior of η([s,t]) used in the record is contained in O and is g of the interior in 𝔻 of β([s,t]) ∩ 𝔻. So the record of η on [s,t] equals the record of β on [s,t].
*Proof.* Points of ∂O have a visit outside (c,d) (Fl4(c); for a bead §22), so they are not in the interior used, by the definition in §23 with the two closed exterior images. In O the map g is a homeomorphism and conformal; only times in (c,d) visit O.
*Uses:* Fl4, §22, §23 (the reading of Section 23 T2).

**Tr3. Equal records give equal curves (26.2)** (diff. 2, 600 lines; deterministic).
*Statement.* α, β, β_n : [0,ζ] → closed disk continuous. α and all β_n are onto; α(0) = α(ζ) ∈ ∂𝔻; |β_n(0)| = |β_n(ζ)| = 1; β_n → β uniformly; {α ∈ 𝔻} and {β ∈ 𝔻} are dense; Q ⊂ (0,ζ) countable dense. Suppose for all c < d in Q, for large n, the records of α and β_n on [c,d], labels Q ∩ (c,d), agree. Then there is one Möbius map m of the disk with β = m ∘ α on [0,ζ].
*Proof.* β is onto with ends on the circle. The two sets in the hypothesis are open and dense, so there are t₀, t₁ ∈ Q with all four values in 𝔻 and α(t₀) ≠ α(t₁). Let r < 1 be large. For c near 0 and d near ζ the omitted ends of α and of β_n (large n) miss the disk of radius r' ∈ (r,1); so its interior lies in β_n([c,d]), and the same for α. Let U, U_n be the components of the interiors that contain r𝔻. The records with base labels t₀, t₁ give a conformal bijection G_n : U → U_n with G_n(α(q)) = β_n(q) for q ∈ Q ∩ (c,d), α(q) ∈ U, hence for all such times by continuity. Diagonal choice of r, c, d, n; Montel for G_n and G_n^{-1}. The limit G satisfies G(α(t)) = β(t) if α(t) ∈ 𝔻, so G(α(t₀)) = β(t₀) ∈ 𝔻; by the maximum principle G(𝔻) ⊂ 𝔻. The same for the inverse; G is an automorphism. β = G∘α on a dense set, so everywhere.
*Note.* If α(t₀) = α(t₁) for the first choice, change t₁; possible since α is onto.
*Uses:* `QZ.CA.montel`, `IS.exists_eqOn_mul_diskMobius_of_isConformalBijection`, the definition of the record.

**Tr4. Centred data** (diff. 2, 400 lines).
*Statement.* For a finite measure μ ≠ 0 on the closed disk carried by 𝔻, without atoms, and a root x ∈ ∂𝔻, let N(μ,x) be the image of μ under the unique automorphism that puts the area centre (24.5) at 0 and x at 1. N is Borel and invariant under automorphisms. If μ_n → μ weakly, x_n → x, μ and all μ_n as above, then N(μ_n,x_n) → N(μ,x).
*Proof.* A compact disk has more than ¾ of the mass for all large n, so the centres stay in a compact set; the integrals that define the centre converge locally uniformly; uniqueness.
*Uses:* 24.5.

**Tr5. The suffix minimum is below l** (diff. 2, 250 lines).
*Statement.* Almost surely, for every gap (a,b') with jumping colour j and l = Z^j_{b'} − Z^j_a, and every t ∈ (a,b'): min_{[t,b']} Z^j < Z^j_{b'}. So r(h) = max{u : e^j(u) = h}, 0 < h < l, lies in (0,ζ), is strictly increasing in h, and e^j > h after it.
*Proof.* If equality holds at t, take a rational q ∈ (t,b'). Both coordinates have at b' their minimum over [q,b']. The returning one has depth Z^i_q − Z^i_a, known at q since the opening a is known at q (C4). The depths of simultaneous records after q in one coordinate form a null set (ranges of stable subordinators of index < 1, §22), are independent of the past, and by scaling miss each fixed positive number.
*Uses:* the reading of Sections 1 and 2 C4, C5, C7, §22. Used in 27.3.

**Tr6. The selected jump** (diff. 2, 350 lines).
*Statement.* For m ∈ ℕ, δ > 0 let ℚ_{m,δ} be the probability on pairs (sample, gap) with density proportional to l on the L gaps with l > δ and label ≤ m. Then: the sample has an absolutely continuous law; almost sure statements about all gaps hold ℚ-almost surely, and what holds ℚ_{m,δ}-almost surely for all m and δ = 1/n holds for all L gaps; the law of (l,e,ζ) does not depend on m; for δ = 1 l has density (p−1)l^{−p} on (1,∞), and (l,e,ζ) has the limit law of 24.2 (colours exchanged).
*Proof.* Mecke formula for the gaps in local time (B1b, C9, C10); scaling.
*Uses:* 2.4, 2.6, 24.2.

**Tr7. The rooted disk is a function of the gap** (diff. 3, 500 lines).
*Statement.* There is a Borel map Ψ such that almost surely for every L gap Ψ(e,ζ) is the rooted disk of its component with its timed filling: the centred area, the field and the curve in the centred chart, root at 1.
*Proof.* Under ℚ_m take two samples independent given (e,ζ), with one offset Δ. On all grid intervals inside (0,ζ) both records are the same Φ_d of the same increments (Tr1), and they are the records of the closed-disk curves (Tr2). Tr3 with β_n = β gives an automorphism m with α' = m∘α. The areas are the occupations, so they correspond under m, and so do the centred data. The field is a Borel function of the area in the chart (3.3 in the form after 24.5; the components are chosen from the plane order, which is independent of the field). Two conditionally independent copies that agree are a function of (e,ζ). The maps for different m, δ agree almost everywhere on overlaps.
*Uses:* Fl2, Fl3, Fl10, Tr1, Tr2, Tr3, Tr4, Tr6, 3.3, 24.5.

**Tr8. Coupling over one sample** (diff. 2, 300 lines; pure measure theory).
*Statement.* S, S_n standard Borel; P on S, P_n on S_n probabilities; f_n : S → E_n, g_n : S_n → E_n Borel, E_n standard Borel; Σ_n TV(f_n P, g_n P_n) < ∞. Then there is a probability on S × ∏ S_n with marginals P, P_n such that almost surely f_n(s) = g_n(s_n) for all large n.
*Proof.* For two laws λ, λ_n on E_n let ν be the common part with densities min; the kernel "stay at x with probability dν/dλ(x), otherwise draw from the normalized λ_n − ν" couples them with error TV. Compose with the conditional law of s_n given g_n. Product of the kernels over n; Borel–Cantelli.
*Uses:* Mathlib `condDistrib`, `Measure.compProd`, product of countably many kernels.

**Tr9. The coupled experiments** (diff. 3, 600 lines).
*Statement.* There are R_n → ∞, u_n ↓ 0 and one probability space with: the actual sample with its selected gap (law ℚ_1), experiment n of law ℙ°( · | Y > R_n) with the tag of 24.3, and Δ uniform, independent of all. Put e_n(u) = R_n^{−1}𝔰(Z_{T−R_n²u} − Z_T). Almost surely, for large n: T_n' = ζ, Y_n/R_n = l, e_n = e on [u_n, ζ−u_n]; the scaled lengths and durations of the untagged beads of the prefix sum to at most ε_n → 0. For every grid interval [c,d] ⊂ (0,ζ), for large n, the records of the actual closed-disk curve α and of the tagged closed-disk curve β_n (read backwards, extended by constants to [0,ζ]) agree.
*Proof.* 24.2 gives convergence in total variation of (T',Y/R, path on [u,v]) for fixed 0 < u < v on {v < T'}. Choose u_n with 2u_n < ζ < M_n up to probability 2^{−n}, a mesh below u_n/2 up to M_n, and R_n so large that the error of the finite collection is ≤ 2^{−n}. Tr8. Untagged beads: 24.2, 24.3, again by choice of R_n. Records: Tr1 on both sides (absolutely continuous laws, reversal, scaling, offsets), Tr2, and the grid interval lies in the tagged bead for large n.
*Uses:* 24.2, 24.3, Tr1, Tr2, Tr6, Tr8.

**Tr10. Subsequences in good sets** (diff. 1, 200 lines; pure).
*Statement.* E, E' Polish; Z_n → λ in law in E, G ⊂ E Borel, λ(G) = 1; Y_n tight in E'. For ε > 0 there are events A_n, P(A_n) ≥ 1−ε, such that for each ω and each infinite set of n with ω ∈ A_n there is a subsequence on which (Y_n(ω),Z_n(ω)) converges, and the limit of Z_n(ω) is in G. Moreover: if W_n are random variables in a metric space, W another, and for each ε and almost every ω every such subsequence has a further one with W_n(ω) → W(ω), then W_n → W in probability.
*Proof.* Compact C ⊂ G with λ(C) > 1−ε/4, compact C' for the Y_n. For each δ the open δ-neighbourhood of C has probability > 1−ε/2 for large n; let δ_n ↓ 0 slowly. A_n = {Y_n ∈ C', dist(Z_n,C) < δ_n}, the whole space for the first few n. Second part: on almost every ω, 1_{A_n}·1{dist(W_n,W) > θ} → 0; dominated convergence.
*Uses:* Mathlib (portmanteau, inner regularity).

**Tr11. The limits are the actual disk** (diff. 3, 600 lines; cut: definition of G, then the argument).
*Statement.* In the coupling of Tr9 let μ_n, ν_n be the area and length of the scaled tagged bead in the chart of 24.6, x_n, x_n' its marks. For ε > 0 there are events A_n, P(A_n) ≥ 1−ε, such that almost surely along any subsequence with ω ∈ A_n a further one satisfies: β_n → β uniformly, (μ_n,ν_n,x_n,x_n',Y/R_n) → (μ,ν,x,x,l), and β = m∘α for an automorphism m, m(root) = x, m_*(area of α) = μ. Hence (N(μ_n,x_n), Y/R_n) → (N(μ_α,root), l) in probability.
*Proof.* Tr10 with Y_n = (β_n, duration), tight by 24.10, and Z_n the data, converging by 24.6. G: both marks equal; μ without atoms, of full support and carried by 𝔻; ν without atoms, of full support, of total mass the last variable; field and length are the fixed Borel functions of N(μ,x), the rules of 3.1, 3.3. The occupation of β_n is μ_n up to ε_n, so that of β is μ; so β ∈ 𝔻 for almost every time, thus on a dense set. Tr3. Then Tr4 and the second part of Tr10.
*Uses:* Tr3, Tr4, Tr9, Tr10, 24.6, 24.10, 3.1, 3.3.

**Tr12. The law of the rooted disk** (diff. 2, 300 lines).
*Statement.* Under ℚ_1 the pair (l, rooted disk of the selected component) has the law (p−1)l^{−p}dl ⊗ `diskAt γ 2 l` with one uniform root. In particular the boundary length of the component is l.
*Proof.* Limit in law of (N(μ_n,x_n),Y/R_n) by 24.6 and by Tr11; both limits agree. Field and length are functions of the centred area on G. In 24.6 the tag is forgotten.
*Uses:* Tr11, 24.6.

**Tr13. Links and the position of the visits** (diff. 3, 600 lines; cut: links, position).
*Statement.* Almost surely for every L gap, with closed-disk curve α : [0,ζ] → closed disk and length ν: (a) α(0) = α(ζ) = root; (b) if 0 < s < t < ζ and e^i(s) = e^i(t) = min_{[s,t]} e^i for a colour i, then α(s) = α(t); (c) for 0 < h < l α(r(h)) is the point of ∂𝔻 at clockwise length h from the root; (d) the same for every u ∈ (0,ζ) with e^L(u) = h = min_{[u,ζ]} e^L. For R gaps: counterclockwise.
*Proof.* On a subsequence of Tr11 (almost every ω has one: P(ω ∈ A_n infinitely often) ≥ 1−ε). (b) s, t ∈ [u_n,ζ−u_n] for large n, so it is a link of e_n; 21.2 in the half gives β_n(s) = β_n(t). (c) Let r_n(h) be the last time e_n^L = h. By §22 β_n(r_n(h)) is on the right bank of the tagged bead, at remaining length h − o(1). The bank runs counterclockwise from opening to closing. If r_n(h) came within u_n of 0 or ζ infinitely often, β_n(r_n(h)) would tend to the root, but its arc has mass → h ∈ (0,l) and ν has no atoms. So r_n(h) ∈ [u_n,ζ−u_n], e_n = e there, and r_n(h) = r(h) once r(h) ≤ ζ−u_n. Now β_n(r(h)) → β(r(h)); arc masses converge. (d) by (b), since such u is linked to r(h). R: reflection and exchange of colours.
*Uses:* Tr5, Tr9, Tr11, 21.2, §22.

**Tr14. The side is the colour** (diff. 2, 350 lines).
*Statement.* Almost surely for every gap: if j = L, the component lies on the right of the inward chord and `side = left`; if j = R, on the left and `side = right`.
*Proof.* j = L; Z relative to a. Let τ(h) be the first time after b' at which Z^L goes below level h, 0 < h < l. Then r(h) ~_L τ(h), so β(τ(h)) = p(h), the point at clockwise length h (Tr13). τ(h) ∈ F: an ancestor s ≥ b' would have Z^L_s below the value at τ(h), against first passage; an ancestor s < b' would also be one of b' ∈ F. For almost every h the only times linked to τ(h) by a chain are τ(h) and r(h), so p(h) has exactly one retained visit. Reasons, each for almost every level and all rational cuts q: at τ(h), a first passage from q, there is no forward link (strong Markov) and no backward R link (else τ(h) is a simultaneous record from a cut; such levels are null); a backward L link leads only into the gap, and there only to r(h) (distinct local minima); r(h) is a first passage for the path read backwards from a cut q ∈ (r(h),b'), so the same two arguments exclude its R links. τ is decreasing in h, so the *inward* chord visits p(h) in the order of increasing h, clockwise. Two such h and Fl11: x > y visited in the order x, then y; so side = left. R by reflection.
*Uses:* Fl10, Fl11, Tr13, the reading of Sections 1 and 2 A5, C5, C7, 21.2.
*Note.* Exceptional levels are controlled for almost every h only; two values suffice. Joint choice for all gaps by rational cuts.

**Tr15. All jumps (26.1)** (diff. 2, 500 lines).
*Statement.* Let 𝒮 = σ(Z_{T_v} : v ≥ 0). Given 𝒮, the rooted disks of all gaps, with their sides, are independent; the one at a jump of size l has the law `diskAt γ 2 l` with one uniform root (R jumps: the reflected statement). Each with its filling is Ψ(e,ζ), Ψ(𝔰e,ζ) reflected for R. And (a) to (d) of Tr13.
*Proof.* Tr12 for δ = 1; scaling 1/δ, 1/δ², δ^{−p} for all δ = 1/n: so for almost every l the image under Ψ of the excursion law at size l is `diskAt γ 2 l`; the excursion laws and `diskAt` scale in the same way, so this holds at every l up to the choice of Ψ. Given 𝒮 the marks (e,ζ) are independent with these laws (2.6, C10).
*Uses:* Tr7, Tr12, 2.6, scaling of `diskAt`.
*Warning.* Condition on 𝒮 only, never on T: T gives the areas.

**Tr16. The area at given perimeter** (diff. 1, 200 lines).
*Statement.* Under `diskAt γ 2 l` the area has density |A(0,l)|^{2p}/(2^pΓ(p))·t^{−p−1}e^{−|A(0,l)|²/2t} on t > 0; it is l²V, V of the law |A(0,1)|²/(2G_p). E V^q < ∞ for all q < p, in particular q = p/2; the law of V is not a point mass. In Tr15, given 𝒮, the variables V are independent and identically distributed.
*Proof.* The area is ζ (Fl3); density of ζ given l from C8b(e), or 24.2.
*Uses:* Fl3, Tr15, the reading of Sections 1 and 2 C10.

### Sum and order

| Node | Lines | Needs | | Node | Lines | Needs |
|---|---:|---|---|---|---:|---|
| Fl1 | 60 | IG only ✓ | | Tr4 | 400 | 24.5 |
| Fl2 | 700 | Fl1, 19.1 | | Tr5 | 250 | 2.x, 22 |
| Fl3 | 200 | Fl2 | | Tr6 | 350 | 2.4, 2.6 |
| Fl4 | 250 | Fl2 | | Tr7 | 500 | Tr1–Tr4, Tr6, Fl10 |
| Fl5 | 120 | – | | Tr8 | 300 | – |
| Fl6 | 250 | Fl2 | | Tr9 | 600 | Tr1, Tr2, Tr6, Tr8, 24.2, 24.3 |
| Fl7 | 400 | Fl2, 21.2, 22 | | Tr10 | 200 | – |
| Fl8 | 450 | 2.x | | Tr11 | 600 | Tr3, Tr4, Tr9, Tr10, 24.6, 24.10 |
| Fl9 | 450 | Fl4, Fl6, Fl8, 22 | | Tr12 | 300 | Tr11 |
| Fl10 | 150 | Fl7, Fl9 | | Tr13 | 600 | Tr5, Tr11, 21.2 |
| Fl11 | 400 | IG only | | Tr14 | 350 | Fl10, Fl11, Tr13 |
| Tr1 | 500 | 23.3 | | Tr15 | 500 | Tr7, Tr12, 2.6 |
| Tr2 | 300 | Fl4, 22, 23 | | Tr16 | 200 | Tr15 |
| Tr3 | 600 | record word | | **27 nodes** | **9,980** | |

No node uses the open passages 69.2–69.4, 70.1, 76.2–76.5.

### What is needed from Imaginary Geometry, in the form used

| Fact | Name | Form used |
|---|---|---|
| law of the signed field | `(criticalPair K).field K` | the auxiliary field; `narrow K`; all statements "for almost every g" |
| reversed filling = filling of the other field | `n48_5` | equality of laws of curves in one bead |
| paired filling = chord with insertions | `n68_3`, `n51_3`, `n49_4` | equality for almost every g |
| splice: single births, boundary traced, cells with chart, root, side | `n49_4` (`chordInsertions`), `n60_3` (`perimeterWord`) | for a prescribed list of seeds; every component contains a seed |
| cells independent given the tree | `n51_1`, clause 3 | for good boundary lists |
| rooted filling: law, prescribed points visited once, invariance | `n49_2` | for each side |
| chord avoids a prescribed point, has area zero | `n35_4` | for K < 8 |
| side and turn | `n60_4`, `n64_1` | Fl11 |

Through other sections: the plane contour (17.1, 19.1, 21.2, 23.3). Nothing about interior flow lines is used here directly.

---
## 4. Words

Following the draft of the surfaces and the reading of Section 23, point 4.

1. **Inward, outward.** The filling η runs outwards from 0 to ∞. Γ and `pairedFill` run inwards. Every order statement must name one.
2. **Bead chart:** (ℍ; closing = 0, opening = `pole`), up to dilations. It fits `pairedFill`. (A bead read outwards has the two marks interchanged.)
3. **Component** V of a bead: an element of `faces` of Γ_D; subset of the open bead, open in ℂ after projection. Its closure is taken in the closed bead, not in ℂ.
4. **Filling interval** [c_V,d_V]: the times of the block, outward; open filling interval (c_V,d_V).
5. **Root** of V: the common value of the block at c_V and d_V, an access; in the chart of the closed component the point `pole` (half-plane) or 1 (centred disk).
6. **Side** of V: `Fusion.side`, the side of the passive force. right ⇔ V on the LEFT of the inward chord ⇔ the chord goes counterclockwise round V ⇔ j = R. State this table once, as a lemma.
7. **Gap** (a,b'), ζ = b' − a, e(u) = Z_{a+u} − Z_a; **jumping colour** j: e^j(ζ) = l > 0; **returning colour** i: e^i(ζ) = 0; **label** of the gap: its local time.
8. **r(h)** = max{u : e^j(u) = h}, relative to a; **τ(h)** = first time after b' with Z^j < Z^j_a + h (absolute).
9. **Clockwise length** from the root, in a closed disk with a measure ν without atoms on the circle: ν of the open arc run clockwise from the root to the point.
10. **Rooted disk with filling** 𝔛: field on 𝔻, area measure, curve [0,ζ] → closed disk, in the centred chart (area centre 0, root 1). A standard Borel space without quotient; also a representative of `Srf 1` with a curve.
11. **recAt(s,d)**: record with relative labels (Tr1). Not the same word as `rec I` of §23 with absolute rational labels.
12. **diskAt γ 2 l**, *normalized* law at perimeter l; the root is one uniform point. The text calls it by its equation number `diskexact`, although the display there is only the density of the perimeter.
13. **𝒮** = σ(Z_{T_v} : v ≥ 0): the path sampled at local time, without T.
14. **𝔰**(x,y) = (y,x); reflection of a rooted disk: z ↦ z̄ in the centred chart, exchanges clockwise and counterclockwise and the sides.

*Silent changes of words in the text.* "Component at zero" is a component of ℂ∖F_t in 25.1 and the survivor in the resolved bead in the proof. η is the plane curve and also its lift to the closed bead. F_t is a set of points, F a set of times. Γ is the whole ordered chain and also one chord. "Visit" is a time in 25.2 and a place in 26. "Loop", "component", "block" and "disk" are used for one object. "Record" is a data record (X_I) and also a running minimum. "Unweighted" means: law of the filling given the wedge, without the area bias. μ_n is an area measure in 26, l a jump, a perimeter and a last real variable. e_n is already reversed and has its colours exchanged; E' and Y are not. In 26 "either chart" means the maximum chart and the centred chart.
