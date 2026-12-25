# Section 23

> **Working paper of 24 December 2026.** A reading of the text by an AI agent. It was written before the proofs. All 98 numbered statements are proved now: see [`SCOPE.md`](../../SCOPE.md) and [`OPEN.md`](../../../OPEN.md).

Reading by group L, 24 December 2026. The text is `paper/proof.tex`.

**Verdict.**
1. All six statements 23.1 to 23.6 are true as written, for all 0 < k < 4 (K > 4). No range is special: k = 2, k = 8/3, K = 8 cause nothing in this section.
2. No error. Eight gaps, all repaired below; none touches a statement. Two matter for the plan: G1 and G2.
3. **23.1 does not need 20.1, nor any quantum field.** Its one appeal to 20.1 has a short proof inside imaginary geometry (node P2). So the packing lemma can begin at once; it needs only the IG library and Gaussian estimates.
4. **Local removability of the whole-plane frontiers (12.1) is NOT in our libraries.** The text takes it from edition 52158–52241, which lies in node 76.4 (open, must not be used). 23.3 cannot do without it. Whoever has 12.1 must prove it.
5. 23.3 (DMS 1.11) also needs 19.1, 19.2, 21.2, 3.3. The needed form of 19.1 + 19.2 is weak: independence of two families of interval records (interface I1).
6. 23.4 to 23.6 (560 lines of proof) are used by nothing. DMS 1.12 is a remark; what it says about 1.11 is node T11. The rest reports a theorem of Holden and Sun.
7. 23.5 and 23.6 rest on the paper of Lawler and Rezaei (Minkowski content of SLE). Nothing of it is in a library, so under our rules it would have to be proved: the most expensive item of the section by far. **The user should decide whether it is wanted;** I recommend leaving it out, and 23.4 as an option.
8. Size, needed part: 24 nodes, about 13,000 lines (P: 4,700; C: 1,850; T: 6,500). Line numbers are estimates from the length of the arguments, not counts.
9. Optional: 23.4 in 8 nodes, about 4,200 lines. 23.5 and 23.6: 7,500 lines and in addition Lawler–Rezaei, my rough guess 10,000 to 20,000.
10. Can begin without waiting for any other section: P1 to P7, C1, T6, T7, E6, and T2 for the Euclidean clock.

Method: every line re-derived before `paper/whole-check.md` was opened; that file found nothing here that I had not, and does not mention G1. Lawler–Rezaei 1.1, 3.3, 3.5, (30) and Holden–Sun 1.3, 1.4, (8), (13), 4.2 were compared with `paper/refs`. The library names below were looked up in the sources; those marked ✓ were also resolved by Lean (a test file).

---
## 1. Check, line by line

### Gaps and repairs (line numbers of the part files)

| | Place | Gap | Repair |
|---|---|---|---|
| **G1** | 32, l. 41–46 | "Both joining arcs are inside the interval image, by Theorem 20.1. That is a property of IG alone." True, but it proves an IG fact through the quantum lengths and makes 23.1 wait for §§18 to 20. | Node P2: if p = L_a(u) lies before the merger and off L_b ∪ R_b, then p ∈ P_a ⊂ P_b, and p ∉ ∂P_b = L_b ∪ R_b gives p ∉ F_b; since p ∈ F_a = ξ([a,b]) ∪ F_b, p ∈ ξ([a,b]). Such u are dense, because no nondegenerate piece of the premerger arc lies in the trace of L_b or R_b. The image is closed. |
| **G2** | 33, l. 108–112; 23, "locally removable" | Removability of the frontiers is the only analytic input, and it is not in the library (see verdict 4). Besides, a *finite union* minus the changed cell is needed, and the tips. | Induction: a homeomorphism on an open Ω, conformal off closed A₁ ∪ … ∪ A_n, is conformal on Ω \ (A₂ ∪ … ∪ A_n) by A₁, and so on. Tips: a point is removable for a continuous map. State 12.1 in the *local* form (every open patch). `QuantumZipper.IsConformallyRemovable` ✓ is global, for compact sets and maps of the whole plane, and is not enough. |
| G3 | 32, l. 82–87 | "This law is equivalent to the plane restriction. This proves p_b → 0." Equivalence transports null sets, not bounds. | The tests T_b decrease as b ↓ 0, and ⋂ T_b is null for the plane, so null for the Dirichlet law; continuity from above. Choose the Borel versions decreasing (replace T_b by the intersection over rational b' ≥ b). |
| G4 | 32, l. 64–66 and 140 | Similarity invariance of the test uses equivariance of the *contour* for each scale s = a/b and all centres. The library has only the order under z ↦ 2z. | Take b = 2^{-n}, a dyadic: then s is dyadic. Translations and powers of 2 suffice (node P1). The constant χ log s disappears in the uniform phase modulo P. |
| G5 | 33, l. 39–47 | "The complement of the open interior is P_a ∪ F_b": only one inclusion is argued. | int η(I) ∩ P_a = ∅: P_a is the closure of its interior, so otherwise int P_a would meet int η(I); the interiors are disjoint. The same for F_b. |
| G6 | 33, l. 193–197 | The replaced list must be a list of an *actual* sample, with the outputs as functions of the lists. | As said there, but in this order: (i) records determine η̂ (node T5b), (ii) both lists have the same law, (iii) couple through the kernel of the sample given its list. (i) uses removability already. |
| G7 | 33, l. 246 | The similarity U is random, so field recovery is needed in all similarity charts at once. | 3.3 is stated so. `n76_1` ✓ gives the simultaneous rule for the area on a Dirichlet patch, not the recovery of the field. |
| G8 | 33a, l. 59–64 and 95–99 | E = E(ξ) is a version. Its invariance under θ_t at a fixed time, under the dilations and under z ↦ z + b at a fixed mark is used, each on its own null set. | Prove it at fixed spatial marks; pass to fixed times through the displayed average. The later proof uses only invariance of *laws* and countably many a, b. |

### What was verified
**23.1.** *Test event:* all intervals with image in B₃ lie in a compact time window (properness), have duration ≥ δ, so contain one of finitely many intervals, each with a disk. *Locality:* I ⊂ B₃ forces both joins inside B₃ (G1), so a common piece is visible before the exits; a shared directed piece persists; I is the closure of the region of nonzero winding because the walk has empty interior. *Separated disks:* with q = 1/(1−ζ), E[Z^q]^{1/q} = exp(ζ‖f‖²/(2(1−ζ))). The centre value is reduced below P by the invariance modulo P; the energy of cutoff·u is ≤ C(1+E). Trace ≤ C₃m, norm ≤ 1, and −½ log(1−2tλ) ≤ 2tλ for t ≤ 1/4, λ ≤ 1. *Crossing:* a visit is within 0.71 s of the centre; diameter ≥ a^{4/5} > 4s forces a point at distance ≥ 2s; the piece has diameter ≥ 1.29 s > s/2. Colouring modulo 13: centres of one colour are ≥ 13 s apart, more than 2·6 s. Failure at scale a: ≤ C s^{-2}2^{-n} with n of order a^{-1/5}. For D > 2^{-4j₀/5}, a = 2^{-j₀} ≥ D^{5/4}2^{-j₀}/4^{5/4}, since D ≤ 4.

**23.2.** *R → 0:* η(J) ⊂ closed B_{2R} since η(0) = 0; its area is 2T; the exponent −pγd + p²γ²/2 is negative for small p (d = Q − γ > 0 for all γ < 2). *R → ∞:* the image reaches radius R/2; the crossing of [R/4, R/2] contains a disk of radius c R^{1−ε}, so a disk of a net of C R^{2ε}; radial part ≥ (d/2) log R; first negative moment of the lateral area; total exponent (2+D)ε − γd/2 < 0. *Sum:* disjoint interiors give Σ(diam/A_*)^{5/2} ≤ C C_m²; Cauchy–Schwarz over the bins; the ratios are bounded and tend to 0.

**23.3.** *Conditional product:* (B_I)_I and B_J determine each other, so given 𝒢 = σ(Y,B_J) the X_I are independent with laws given B_I; 𝒢 does not depend on the partition. *Coupling:* equal Z, hence equal fibres (21.2), hence the homeomorphism U; U is conformal on int η(I) if X_I agrees, because the two disk maps agree at a dense set of times. *Expansion:* U∘F = F̃ (the rotation is fixed by the mark), hence V(z) = z + O(1/z). *Cost:* inside O(q²), outside ∫ q²(r^{-1}+r^{-2}) = O(q²(1+log⁺(1/q))), squared ≤ C q³. *Efron–Stein:* correct (even with a factor ½ to spare). *Recovery of η̂:* the difference of the pasts at u < t < v has positive area and lies in η̂([u,v]). *Removal of Y:* Y is independent of (X_J,B_J). *Exhaustion, scale and halves:* correct. The counterexample after the theorem is correct: DMS 1.11 needs the circle-average chart (or another rule of scale). The mesh statement (DMS 1.12) is correct without monotone σ-algebras.

**23.4.** All formulas verified, among them (1/πR²)E∫1{ξ(s)∈B_R}f(θ_sU)ds; the mean over s ∈ [−M,M] for fixed spatial displacement; ξ(−t) ∈ ξ([0,1]) − [0,b] in line 177, with area ≤ π(D₀+|b|)²; equality in the triangle inequality gives a linear φ; φφᵀ = I needs only the two marginal limits. The step excluding reflections is correct: for almost every R both Rξ̃ and (Rφ)ξ are typical.

**23.5.** aQ = d + b/2 (both 1 + k/4); b < d for k < 8; error O(ε^{p−b}); invariance of 𝒲₂ under moving the mark; new weight-four cut by 11.6 at w = 2 (allowed, as 2 > k/2). Equality of the fields across the chord: O(r^{-d}) squares, each O(r^{2−δ}). Strict convexity of e^{-x} needs no moments. Triviality of the joint germ gives a constant.

**23.6.** Mean factor |z−z₀|^{-k/2}, multiplier |·−z|^{-k/2} integrable; domination by 4 sup_{|u|≤A_n}|Z_u| (integrable under the joint law, then finite conditional mean for almost every ξ). The warning about raw contents of Borel sets is correct. At fixed t: finite augmentation of the dense list, then Fubini.

---
## 2. The shortest valid way

- **23.1:** drop 20.1 (G1). No comparison of two completions: the event is *defined* by the stopped rays, and `IGBlueprint.Lib.N28_4Fin.ae_plane_local` ✓ says that these read the field modulo P on a larger window. Saves lines 34–66.
- **Exponent.** Any p < 2 in place of 5/4 serves 23.2 (Σq^{2p} is bounded and the cost is q⁴log²q). The proof does not become shorter; keep 5/4. All positive moments are used in 23.4 only; 23.2 uses the fourth moment and P(C_m > R^ε) = O(R^{-1}), i.e. moments of order 1/ε.
- **Exact constants are not needed.** (30.x) |a| ≤ diam A ≤ 4|a|, |b−v| ≤ 2|a| and the area theorem enter only up to constants. The weak forms `QuantumZipper.CA.Koebe.ball_subset_image_koebe` ✓ and `mul_norm_deriv2_le` ✓ give everything (nodes C1, T6). The area theorem in an older library is not needed.
- **Records** as countable lists of numbers instead of enumerated components with disk maps (word `rec` below): no choice of components, no space of maps.
- **23.4, mixing:** lines 204–228 are `n24_4` ✓ with the dilation of the contour (P1).
- **23.5, stationarity:** lines 140–191 are Sheffield's Theorem 1.8: `QuantumZipper.theorem1_8_proved` ✓. There α = γ − 2/γ, thus W = k+2−γα = 4 and κ = k, and the law of (wedge, driver) is invariant under unzipping by quantum length t. Caution: the proved form compares fields *off* the curve, so lines 193–208 (no distribution carried by the chord) stay.
- **For the 19 items:** needed are 23.1, 23.2, 23.3 and T11. 23.4 to 23.6 serve only the last sentence of Remark 1.12.
- **Used by later sections:** §24 (24.9, 24.10) uses P3, P4 as a method; if the replacement proposed in the reading of Section 24 holds, only 23.1 itself or nothing. §26 uses the word `rec`, T8 for *every* interval (duration d, almost every start), and T2 (which component contains an interval). 27.6 uses T10.

---
## 3. Nodes

Notation: §4 below. B_r = B(0,r). "Fixed" means deterministic. L = expected lines of Lean. Difficulty: 1 easy, 2 medium, 3 hard.

### 3.0 Interfaces: what the section takes from the others, in the weakest form

- **I1 (19.1 + 19.2).** For every fixed c ∈ ℝ, and countable families 𝒜 of intervals in (−∞,c], ℬ of intervals in [c,∞) with fixed ends: (X_I)_{I∈𝒜} and (X_I)_{I∈ℬ} are independent. *(No law of a wedge is needed in 23.3 except here; T10 needs the intrinsic half itself.)*
- **I2 (21.2).** There is a relation Fib(ζ) ⊂ ℝ² defined for every ζ ∈ C(ℝ,ℝ²) with: almost surely, for all s,t: η(s) = η(t) ⇔ (s,t) ∈ Fib(Z). *(Only this. The bound 6M on the fibres is not used.)* For T10 the version on [0,∞).
- **I3 (12.1 + §17).** For every fixed quantum time t, almost surely Γ_t := P_t ∩ F_t has area zero and Γ_t \ {η(t)} is locally removable in ℂ \ {η(t)}. For ξ the same at fixed spatial marks.
- **I4 (3.3).** A Borel map R from locally finite measures on ℂ \ {0} to `PlaneField` with, almost surely, for **all** a ∈ ℂ \ {0}: R((a·)_*μ_h) = h(a⁻¹·) − Q log|a|.
- **I5 (18.1, 17).** Almost surely for all rational q: η⁻¹(η(q)) = {q}. And η_*dt = μ_h, η proper and onto, Z continuous, Z₀ = 0.
- **I6 (3.1, 3.2, 4).** For the cone field in the last-zero chart: E μ_h(B_ρ)^p ≤ Cρ^{c} (0<ρ≤1, some p,c > 0). On the cylinder x > 0: h + Qx = 𝖱_x + Y with 𝖱 the norm of a 3-dimensional Brownian motion with drift of length d = Q−γ, Y lateral, independent of 𝖱, stationary, and E[μ_Y(B_r(w))⁻¹] ≤ C r^{−D} for small r, uniformly in w. (`LQGMetric.lintegral_qAreaMeasureOn_ball_rpow_lt_top_of_neg` ✓ and `LQGMetric.DG.negU_ball_neg_moment_exp` give the negative moments of the Dirichlet field.)

### 3.1 What is used of Imaginary Geometry

| Fact, in the form used | Range, field | Library | For |
|---|---|---|---|
| ξ proper, onto, area time, each member of a fixed countable dense list visited once; for a < b in it ξ([T_a,T_b]) is the closure of its interior, its frontier lies in the walk J_ab, and off J_ab: inside ⇔ index ≠ 0. Almost surely for all pairs. | 0<k<4, whole plane mod P | `n32_1` ✓, `n32_2` ✓ (`Contour.realizes` ✓) | P1–P3, T2, E1 |
| At a fixed z: frontier of past and of future = L_z ∪ R_z ∪ {∞} | same | `n32_3` ✓ | P2 |
| Two rays of one angle: first permanent merger exists and is attained; no crossing | same | `n28_4` ✓ | P2, P3 |
| A shared directed piece of two rays persists to ∞ | same | inside the proof of 28.4 (our own notes on the library: small bridge) | P3 |
| For fixed distinct seeds a,b, no nondegenerate piece of L_a before the merger with L_b lies in the trace of L_b or of R_b (nor of R_a); also with colours exchanged | same | same seed: `Lib.N29_1.ae_no_shared_and_no_runAlong` ✓; different seeds: from `n27_5`, `n28_2`: **bridge** | P2 |
| Fixed seed z, windows V ⋐ O: the ray up to its exit from z+V is a measurable function of the field mod P on z+O | same | `Lib.N28_4Fin.ae_plane_local` ✓ | P3 |
| Dilation by 2 is mixing for the field mod P | same | `n24_4` ✓; order under dilation `Lib.N32_2Fin.lt_dil` ✓ | P1, E7 |
| Whole-plane field = independent zero-boundary fields in finitely many disjoint disks + harmonic part | – | `LQGMetric.DG.L22.dg_lemma22` ✓ (U any bounded open set off the unit circle, so also a union of disks); `LQGMetric.DFGPS.markov_normAt` for another circle | P5 |

None of 69.2–69.4, 70.1, 76.2–76.5 is used. The text's own source for I3 (12.1) lies in the open node 76.4, so I3 must be proved in this project, not cited.

### 3.2 Packing (23.1)

**P1. The contour under translations and dyadic dilations.** *Fixed z₀ ∈ ℂ, n ∈ ℤ. H' := H(z₀ + 2ⁿ·) mod P has the law of H, and almost surely planeContour(H')(t) = 2^{−n}(ξ(T_{z₀} + 4ⁿt) − z₀) for all t.*
Proof. The law is invariant modulo constants and the phase is uniform. The rays of H' from the seeds 2^{−n}(z−z₀) are the images of those of H, so the orders agree (as in `lt_dil`). The right side is ordered by this list, is in area time and is centered; the clause `uniqueExtension` of `n32_2` gives equality. Uses n32_2, n28_4. Difficulty 2. L 500. (Also needed for 17.1; for 23.4 add rotations and the reflection.)

**P2. The joining walk lies in the interval image.** *Almost surely, for all seeds a before b: trace J_ab ⊂ ξ([T_a,T_b]).*
Proof. As in G1; the four arcs in the same way (for the arcs of b exchange past and future). Density: if a relatively open piece of the arc lay in L_b ∪ R_b, then by Baire a nondegenerate piece would lie in one of them. Uses n32_3 and row 5 of the table. Difficulty 2–3 (the bridge). L 550.

**P3. The local test.** *For rational β > 0 there is a Borel set 𝒯_β of fields mod P on B₄, decreasing as β ↓ 0, such that almost surely H|_{B₄} ∈ 𝒯_β ⇔ there are seeds a,b ∈ ℚ² for which the closed interval image I between their visits satisfies I ⊂ B₃, diam I ≥ 1/2, and contains no open disk of radius β.*
Proof. Fix a,b ∈ B₃ and a window V, B₃ ⊂ V ⋐ B₄. Let G_ab: the prefixes of L_a, L_b up to exit from V contain a common directed piece, the same for R_a, R_b, and the walk J made of the prefixes up to the first such common points lies in B₃. By ae_plane_local, G_ab and J are functions of H|_{B₄}. On G_ab a common piece persists, so J = J_ab and I = closure{w ∉ J : index ≠ 0}, a compact subset of B₃ (the index vanishes off B₃). Conversely I ⊂ B₃ gives J_ab ⊂ B₃ by P2; both mergers are in B₃, and the common pieces go on inside V. The tests on I are Borel: the largest inscribed radius is a supremum over rational disks. Uses P2, n28_4, n32_2, ae_plane_local. Difficulty 3. L 950.

**P4. Smallness.** *Let D be the zero-boundary field on B₆ and p_β := P(D|_{B₄} mod P ∈ 𝒯_β). Then p_β → 0 as β ↓ 0.*
Proof. For almost every ξ no small β succeeds: the intervals with image in B₃ and diameter ≥ 1/2 lie in a compact time window, have duration ≥ δ, and one of finitely many intervals of length δ/2 lies in each; every one of these images contains a disk. So ⋂𝒯_β is null for the plane. On B₆, H = D + u with u harmonic and independent of D; given u, the shift by a cutoff of u is an equivalent change of law; hence ⋂𝒯_β is null for D. Continuity from above. Uses n32_2, Cameron–Martin. Difficulty 2. L 300.

**P5a. Energy of the harmonic parts.** *Let B(z_j,6s), j ≤ m, be disjoint and H(z_j + s·) = D_j + u_j on B₆. Put E_j := (2π)⁻¹∫_{B₅}|∇u_j|². There is an absolute C₃ with E exp(tΣ_jE_j) ≤ exp(2C₃tm) for 0 ≤ t ≤ 1/4; the D_j are independent, and independent of (u_j).*
Proof. u_j = Re Σ_n c_{j,n}z^n; the functions Re z^n, Im z^n, n ≥ 1, are orthogonal for the energy on B₅, so ΣE_j is the square norm of a centered Gaussian sequence ξ. Its covariance has norm ≤ 1: a finite combination Σa·ξ is the pairing of the field with an element of the energy space which is the projection of a field supported in the disjoint disks B₅ of norm |a|. The trace per disk is Σ_n C(5/6)^{2n}, since the modes of the whole-plane kernel on a circle of radius 6 have variance of order 6^{−2n}/n. For finitely many coordinates diagonalize: ∏(1−2tλ)^{−1/2} ≤ exp(2tΣλ). Monotone convergence. Uses dg_lemma22 or markov_normAt. Difficulty 3. L 900.

**P5b. Separated tests.** *There are C₁ and ζ ∈ (0,1) such that for all β, s, m and z_j as in P5a: P(H(z_j+s·)|_{B₄} ∈ 𝒯_β for all j) ≤ (C₁p_β^ζ)^m.*
Proof. Condition on (u_j). Subtract a multiple of P so that |u_j(0)| ≤ P; f_j := χ·u_j with a cutoff χ = 1 on B₄, supported in B₅; ‖f_j‖² ≤ C₂(1+E_j) by Poincaré. Given u the tests are independent; for each one Hölder with the shift density gives p_β^ζ exp(ζ‖f_j‖²/(2(1−ζ))). Multiply, choose ζ with ζC₂/(2(1−ζ)) ≤ 1/4, use P5a. Difficulty 2. L 500.

**P6. Crossings (deterministic).** *Let c : ℝ → ℂ be continuous, 0 < s, 0 < β, a = βs, σ < τ, c([σ,τ]) ⊂ closed B₂ of diameter ≥ Δ > 4s, containing no open disk of radius a. Let 𝒮 be a dense set of times. Then there are n ≥ c₀Δ/s − 1 distinct squares of the lattice sℤ², all meeting closed B₂, consecutive ones neighbours (8 neighbours), such that for the centre z of each there are times in 𝒮 whose closed interval image lies in B(z,3s), has diameter ≥ s/2 and contains no open disk of radius a. Among n distinct squares at least n/169 have centres with disjoint disks of radius 6s.*
Proof. Text, l. 141–163. Uses: a finite closed cover of a connected set has a connected intersection graph. Difficulty 2. L 600.

**P7. Statement 23.1.** *There is a Borel C ≥ 1 of the contour with E C^p < ∞ for all p < ∞ such that almost surely, for all σ < τ with ξ([σ,τ]) ⊂ closed B₂ and D := diam ξ([σ,τ]) > 0, the image contains an open disk of radius D^{5/4}/C. For m ∈ ℤ put C_m := C(2^{−m}ξ(4^m·)): the same law, and if ξ([σ,τ]) ⊂ closed B_{2·2^m}, the image contains a disk of radius 2^m(D/2^m)^{5/4}/C_m.*
Proof. β = 2^{−n₀} with 8(C₁p_β^ζ)^{1/169} < 1/2; for a = 2^{−j}: s = a/β, Δ = a^{4/5}; the union bound over ≤ Cs^{−2}8^n paths gives failure ≤ Cs^{−2}2^{−n}, n ≥ c a^{−1/5}. All tests are read simultaneously by P1 (countably many z and s). End as in the text, l. 173–179. Uses P1–P6. Difficulty 2. L 400.

### 3.3 The sum of cubes (23.2)

**C1. Capacity and diameter.** *There is an absolute c₁ ≥ 1: for a compact connected K ⊂ ℂ with more than one point and F conformal from {|w|>1} onto the unbounded component of ℂ\K, F(w) = Aw+B+O(1/w), A ≠ 0: |A| ≤ c₁ diam K, diam K ≤ c₁|A|, |v−B| ≤ c₁|A| for v ∈ K. F exists; it is unique up to w ↦ uw, |u| = 1.*
Proof. For v ∈ K let f(ζ) := 1/(F(1/ζ)−v) on 𝔻, f(0)=0: injective, f'(0) = 1/A, f''(0)/2 = (v−B)/A². The weak second-coefficient bound gives |v−B| ≤ c|A|. The weak covering theorem gives f(𝔻) ⊃ B(0,c/|A|), so K ⊂ B(v,|A|/c). Schwarz for the inverse on |z−v| > diam K gives |A| ≤ diam K. Existence: Riemann map after inversion. Uses ball_subset_image_koebe ✓, mul_norm_deriv2_le ✓, riemann_mapping_of_hasHoloSqrt ✓, hasHoloSqrt_of_isSimplyConnected ✓. Difficulty 2. L 500. (The exact constants 1, 4, 2 are wanted in §22, not here.)

**C2. Small windows.** *Fixed T. P(diam η([−T,T]) ≤ ρ) ≤ Cρ^c for 0 < ρ ≤ 1.* Proof. η(0)=0, so closed B_ρ has area ≥ 2T; Markov with I6. Difficulty 1. L 300.

**C3. Large windows.** *P(diam η([−T,T]) ≥ R) ≤ CR^{−c} for R ≥ 1.* Proof. Text, l. 212–243, with P7 at the scale 2^m ≤ R < 2^{m+1}. Uses P7, I6, the exponential chart of the area. Difficulty 2–3. L 700.

**C4. Statement 23.2.** *Fixed T; A_* := |A| for K = η([−T,T]). For finite partitions 𝓘_n of [−T,T] of mesh → 0: E Σ_{I∈𝓘_n}(diam η(I)/A_*)³ → 0.* Proof. Text, l. 245–259. Disjoint interiors from T2. Uses P7, C1–C3, T2. Difficulty 2. L 350.

### 3.4 The Brownian path determines field and curve (23.3)

**T1. The record is Borel.** *For fixed a < b the map η ↦ rec [a,b] η on C(ℝ,ℂ) is Borel.*
Proof. "η(p), η(q), η(r) in one component of int η([a,b])" is a condition on finite chains of rational disks, and on closed disks inside a compact image. On this Borel set the pairs (η,φ), φ holomorphic and injective on 𝔻, φ(𝔻) = U, φ(0) = η(p), φ⁻¹(η(q)) > 0, form a Borel set with one φ over each η; use Mathlib's `MeasurableSet.image_of_measurable_injOn`. Then evaluate φ⁻¹(η(r)). The library has the Borel set of conformal maps (`Lib/N29_8PlaneMeas`, `measurableSet_conf`). Difficulty 2–3. L 900.

**T2. Topology of the intervals.** *Almost surely, for all a < b: η([a,b]), P_a, F_b are closures of their interiors; int P_a, int η([a,b]), int F_b are disjoint and int η([a,b]) = ℂ \ (P_a ∪ F_b); each component of int η([a,b]) is simply connected and ≠ ℂ; the points η(q), q ∈ ℚ∩(a,b), lie in int η([a,b]) and are dense there; int P_a = ⋃_n int η([a−n,a]).*
Proof. Closure of the interior: the ball property of n32_2. Disjoint: an open set in two of them would contain a seed with two visits. The rest as in G5 and in the text, l. 39–49 and 104–108; I5 for the rationals. L 450. Difficulty 2.

**T3. The conditional product.** *Fixed t₀ < … < t_n, I_i := [t_{i−1},t_i], J := [t₀,t_n], Y := the two exterior records of J, 𝒢 := σ(Y,B_J). Then (X_{I_1},…,X_{I_n},Y) are independent (Y as one pair of independent records), and given 𝒢 the X_{I_i} are independent, each with its conditional law given B_{I_i}.*
Proof. I1 at t₁, t₂, … successively. B_J and (B_{I_i})_i are functions of each other. For independent pairs (X_i,B_i) the conditional law of (X_i)_i given (B_i)_i is the product; Y is independent of all. Uses I1, T1. Difficulty 2. L 500.

**T4. Comparing two curves (deterministic).** *Let η, η̃ ∈ C(ℝ,ℂ) be proper, onto, with the properties of T2 and unique visits at rational times, and η(s)=η(t) ⇔ η̃(s)=η̃(t). Let −∞ = t₋₁ < t₀ < … < t_n < t_{n+1} = ∞ and let the records (exterior ones included) agree on all intervals of the partition except those in a set 𝒩. Let Γ_{t_i}(η)\{η(t_i)} be locally removable. Then there is a homeomorphism U of ℂ with U∘η = η̃, holomorphic on ℂ \ ⋃_{I∈𝒩}η(I). For 𝒩 = ∅: U(z) = cz + d.*
Proof. η is a closed map, so U exists. U maps int η(I) onto int η̃(I), components to components, and the component of η(q) to that of η̃(q). If rec I agrees, φ̃⁻¹∘U∘φ is the identity on a dense set. Points in no such interior lie on some Γ_{t_i}; G2. Injective entire functions are affine. Difficulty 2. L 750.

**T5a. Expansion (deterministic).** *In T4 let 𝒩 = {I}, I ⊂ J := [t₀,t_n], and N, Ñ the normalizations of η, η̃ for J (word 7). Then V := Ñ∘U∘N⁻¹ is a homeomorphism, holomorphic off Nη(I), and z(V(z) − z) is bounded near ∞; V(N P_t) = Ñ P̃_t for all t. If 𝒩 = ∅: Nη = Ñη̃.* Proof. U maps K_J onto K̃_J and preserves "first rational time outside", so U∘F = F̃. Compare the expansions. Uses C1, T4. Difficulty 2. L 350.

**T5b. η̂ is a function of the records.** *For fixed J and each partition of J, η̂ is almost surely a Borel function of (X_{I_1},…,X_{I_n},Y).* Proof. A, B, q* are Borel functions of η (method of T1). Two samples independent given the records agree in η̂, by T5a and I2 (Z is a function of the records). Then the lemma on conditional copies. Uses I2, I3, T1–T5a. Difficulty 2–3. L 550.

**T6. The cost (deterministic).** *For ψ ∈ C¹_c(ℂ) and M there is C: if E ⊂ closed B(z₀,q), |z₀| ≤ M, 0 < q ≤ M, V a homeomorphism of ℂ, holomorphic off E, z(V(z)−z) bounded near ∞, then for every Borel set S: |∫_{V(S)}ψ − ∫_Sψ|² ≤ Cq³.*
Proof. g(w) := (V(z₀+qw)−z₀)/q is injective and holomorphic on |w| > 1, g(w) − w = O(1/w) at ∞. C1 applied to g (A = 1, B = 0) bounds the omitted set, so |g(w)| ≤ C on |w| = 2, where the omitted set is enclosed; the maximum principle for w(g(w)−w) on |w| ≥ 2 gives |g(w)−w| ≤ C/|w|, and Cauchy |g'(w)−1| ≤ C/|w|². Then the text, l. 169–187. No area theorem. Uses C1, change of variables. Difficulty 2–3 (inside of a Jordan curve: use that V is a homeomorphism). L 600.

**T7. Efron–Stein (abstract).** *X₁,…,X_n independent given 𝒢 with laws κ_i, W = w(X₁,…,X_n,G) bounded; W^{(i)}: the i-th entry replaced by an independent draw from κ_i. Then E Var(W|𝒢) ≤ Σ_iE|W−W^{(i)}|².* Proof. Text, l. 202–208. Nothing in our index under this name; Mathlib has `ProbabilityTheory.condVar`. Difficulty 1–2. L 350.

**T8. The record of an interval is a function of its increments.** *For fixed a < b, X_{[a,b]} is almost surely a Borel function of B_{[a,b]}.* (§26 uses it for all rational durations and almost every start: 17.1 and Fubini.)
Proof. J = [a,b]; by 17.1 take J = [−T,T]. For rational t and ψ in a countable dense family W := ∫_{N P_t}ψ. T3, T7, T5a, T6 (constants from C1) and C4 give E Var(W|𝒢) = 0, since 𝒢 does not depend on the partition; the two lists have the same law and are completed to samples (G6). So the sets N P_t are 𝒢-measurable; for u < t < v the set N P_v \ N P_u has positive area and lies in η̂([u,v]); its centroid tends to η̂(t). Hence η̂, and X_J = (rec J η̂, B_J), are 𝒢-measurable. As Y is independent of (X_J,B_J), X_J is a function of B_J. Uses T3–T7, C4, 17.1. Difficulty 2. L 700.

**T9. Statement 23.3, first part (DMS 1.11).** *There is a Borel Φ with, almost surely, (uη, h(u⁻¹·)) = Φ(Z), u = conj η(1)/|η(1)|, h in the circle-average chart. Likewise after dilation to cap η([−1,1]) = 1.*
Proof. Two samples independent given Z. By T8 all X_{[−T,T]}, T ∈ ℕ, agree; T4's argument makes U holomorphic on ⋃int η([−T,T]) = ℂ, so U(z) = cz. μ_{h̃} = U_*μ_h by I5; I4 gives h̃ = h(c⁻¹·) − Q log|c|; the last zero of the radial part is at radius 1 in both, so |c| = 1. Uses T4, T8, I4, I5. Difficulty 2. L 650.

**T10. Statement 23.3, halves (used in 27.6).** *For fixed t the intrinsic future half at t (19.1, all its decoration) is almost surely a Borel function of (Z_{t+s}−Z_t)_{s≥0}; the past half of (Z_{t−s}−Z_t)_{s≥0}.* Proof. The half is a Borel function of the decorated cone, invariant under similarities, hence of Z by T9. It and its own path are independent of the other path. Uses T9, 17.1, 19.1, 19.2. Difficulty 2 (depends on the word for the intrinsic half). L 450.

**T11. DMS 1.12.** *For every bounded Borel f of the pair in T9: E Var(f | σ(Z_{j/n} : j ∈ ℤ)) → 0 as n → ∞.* Proof. f = g(Z) by T9; bounded continuous functions of finitely many Z_t are dense in L²; replace t by ⌊nt⌋/n; the conditional expectation is the best approximation. Uses T9. Difficulty 1. L 250.

### 3.5 Optional: Euclidean area time (23.4)

- **E1. E_L, E_R are functions of ξ.** *Two cones independent given ξ give the same (E_L,E_R); E_i is closed.* Projections to the finite trees of 20.1. Uses 20.1, 18.1. L 700, difficulty 3.
- **E2. Equivariance** under recentring at a fixed mark, dilation by fixed a, a fixed rotation, reflection (labels exchanged). Uses E1, P1 extended. L 500, 2.
- **E3. Invariance of X = (ξ,ξ̃,E)** (ξ̃ an independent copy given E) under θ_t for fixed t, under dilations, and under θ_{T_b} for fixed b. Text, l. 94–149. L 700, 2.
- **E4. A_i** (statement about arctan): the common minimizer from the proof of 20.1. L 300, 2.
- **E5. φ exists, preserves area, E|φ(b)| ≤ πE[D̃₀(D₀+|b|)²] < ∞.** Uses 21.2, P7, E3. L 450, 2.
- **E6. Rigidity (deterministic).** *A homeomorphism φ of ℂ, φ(0)=0, with |φ(a+2b)−φ(a)| = |φ(a+2b)−φ(a+b)| + |φ(a+b)−φ(a)| for all a,b is real linear.* L 450, 2.
- **E7. φ is orthogonal.** n^{-1}ΣV_jV_jᵀ → cI₂ in L² for V_j = 2^jξ(4^{−j}), from `n24_4` ✓. L 450, 2.
- **E8. φ is a rotation; statement 23.4.** E_L ≠ E_R, since a compact interval image contains a disk and a real tree contains no circle; Fubini over rotations. L 650, 2.

Total about 4,200.

### 3.6 Optional: Minkowski lengths (23.5, 23.6)

- **M0. Lawler–Rezaei**: Theorem 1.1, (30), Lemma 3.5 for chordal SLE_k, k < 4. No library has it. 10,000 to 20,000 (a guess, not a count). Difficulty 3.
- **M1. Chaos on the natural measure** (L² bound, chart rule, insertion). 2,000. Needs the *method* of n76_1, with base measure m.
- **M2. Statement 23.5**: stationarity from `QuantumZipper.theorem1_8_proved` ✓, no distribution on the chord, strict convexity, germ. 1,500.
- **M3. Content on the rays, null contacts, content of differences.** 1,500. **M4. Comparison (23.x, minkcomp).** 1,000. **M5. Continuity, contours, fixed times; statement 23.6.** 1,500.

### 3.7 Coverage and order

23.1 = P1–P7. 23.2 = C1–C4. 23.3 = T1–T10, and the text after it = T11; the counterexample with the factor 2 and the comparison with SLE₄ need no node. 23.4 = E1–E8, 23.5 = M0–M2, 23.6 = M3–M5.
At once: P1, P2, P6, C1, T7, E6, and T2 for the Euclidean clock (the quantum clock only adds unique visits at rational times, I5); then P3 (after P2), T6 (after C1), P4 and P5 (statement of P3 suffices), P7. After the words: T1, T4, T5a. After §4: C2, C3. After 17.1, 19.1, 19.2, 21.2, 12.1 *as statements*: T3, T5b, T8–T11.
Lines: P 4,700; C 1,850; T 6,500; together about 13,000.

---
## 4. Words (used in the nodes of point 3)

Following the draft of the surfaces: `PlaneField`, `coneField γ (4-k)`, `qArea`. From the IG library: `Contour`, `planeContour k`, `contourLaw k`, `WPField (period k)`, `Contour.interval`, `Contour.through`, `Contour.realizes`.

1. **Ordinary contour ξ** := `planeContour k H`, H ~ `wpField (period k)`; Euclidean area time, first visit of 0 at time 0.
2. **Sample space of the section:** the cone field h in the *last-zero (circle-average) chart*, independent of H. **Quantum clock** τ: τ(t) = μ_h(ξ[0,t]) for t ≥ 0, −μ_h(ξ[t,0]) for t < 0; η := ξ∘τ⁻¹ ∈ C(ℝ,ℂ).
3. **Past, future:** P_t := η((−∞,t]), F_t := η([t,∞)), closed subsets of ℂ. *Physical* halves.
4. **Z** ∈ C(ℝ,ℝ²), Z₀ = 0: the continuous version from 19.3. **B_I** := (Z_t − Z_a)_{t∈I} for I = [a,b].
5. **Interval record** `rec I η : ℚ³ → ℂ ∪ {∗}`: for rational p,q,r ∈ (a,b) with η(p), η(q), η(r) in one component U of int η(I), η(p) ≠ η(q): rec(p,q,r) := φ⁻¹(η(r)), φ : 𝔻 → U the conformal bijection with φ(0) = η(p), φ⁻¹(η(q)) > 0. Otherwise ∗. **X_I := (rec I η, B_I)**. Product σ-algebra; standard Borel. By definition rec I (cη+d) = rec I η for c ≠ 0. For §26 the same with labels a + ℚ: a second word `recAt`, not the same one.
6. **Exterior record** of (−∞,a]: (X_{[a−n,a]})_{n≥1}; of [b,∞): (X_{[b,b+n]})_{n≥1}.
7. **Hull and normalization** for J = [−T,T]: K_J := complement of the unbounded component of ℂ \ η(J); F the conformal map of {|w|>1} onto ℂ \ K_J, F(w) = Aw + B + O(1/w), rotation fixed by F⁻¹(η(q*)) > 0, q* the first rational (fixed enumeration) with η(q*) ∉ K_J. cap η(J) := |A|; η̂ := (η−B)/A.
8. **"Determines"** := `IGBlueprint.Recovers P X Y` (a Borel function, almost surely). **"Up to rotation"** := the pair (uη, h(u⁻¹·)) with u = conj η(1)/|η(1)| is determined; η(1) ≠ 0 almost surely.
9. **Local removability** of a relatively closed A in an open O: for all open V ⊂ O and f continuous and injective on V, holomorphic on V \ A: f is holomorphic on V.
10. **Tree relations** E_L, E_R ⊂ ℝ² and θ_t: (θ_tξ)(s) = ξ(t+s) − ξ(t), θ_tE = E − (t,t).

*Silent changes of words in the text.* "Interval image" is always the closed image; "disk" in 23.1 is an open disk; "contains no disk" is a statement about the closed set. "Half" is the physical set P_t in the comparison but the intrinsic half (charts, prime ends) in "read from either half" and in the last claim of 23.3. "Record" is X_I, a sequence for exterior intervals, and in §26 has other time labels. C is the random constant of 23.1, C_m its copy at scale 2^m, and also a numerical constant. D is a diameter, D_* that of η(J), D_j a Dirichlet field, D the exponent of 3.2, D a disk in 33b, D_i(s,t) a length increment. b is a disk radius in 23.1, a translation in the capacity map and in 23.4, and γ²/4 in 33b; a is a radius, an interval end, a dilation and γ/2. "Rate" of time: Euclidean in 23.1 and 23.4 to 23.6, quantum in 23.2 and 23.3.

