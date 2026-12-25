# Sections 3 to 6

> **Working paper of 24 December 2026.** A reading of the text by an AI agent. It was written before the proofs. All 98 numbered statements are proved now: see [`SCOPE.md`](../../SCOPE.md) and [`OPEN.md`](../../../OPEN.md).

Reading by group L, 24 December 2026. The text is `paper/proof.tex`.

## Verdict

1. **True?** Yes. I re-derived every statement and every step of the five files; I found **no false statement** and no step that fails, for every k in (0,4), every weight w > 0, critical w = k/2 included. K = 8 plays no role here.
2. **Errors without repair:** none.
3. **Gaps:** 13 places are too short or imprecise for Lean (§1.2). All are repaired there. The largest: 3.1 and 3.3 do not say for which fields they hold; the word "conditioned to stay positive" is not defined at drift 0; 6.3 is stated with "an initial segment, with a choice at the atom".
4. **Main simplification (6.3).** The weak limit of couplings at the end of the proof can be dropped: append ONE fresh Poisson chain after the last real component and read the labels by counting (node P8). No tightness, no Polish structure on marks, no subsequence.
5. **Second simplification (6.2).** The mixed field is √2 times the even part of a zero boundary field in the doubled domain, so 6.2 follows from the Markov property of the whole-plane field. No theory of mixed fields on half-strips is needed (O4).
6. **Third simplification (4).** The excursion measure can be *defined* by its maximum description; the first-hit description becomes a theorem. The Bessel clock is needed by Section 7 only.
7. **Library.** Lemma 4.1, first half, is in QuantumZipper for d > 0 (`Williams.williamsDriftDecomposition_holds`); d = 0 has to be added. Much of 3.1 is there for the free field on ℍ, but not in simultaneous form.
8. **Imaginary Geometry:** Sections 3 to 6 need nothing of IG I to IV except background (Bessel paths, measurable Riemann maps, Markov property, curve space).
9. **Size:** 49 nodes, about 35,700 lines of Lean (a reader's estimate, ± 40 %; table at the end of §3). Hardest: A1; then A4, A10, L2, L3, B3, O2, O4, P5, P6, P7.
10. **Droppable:** about 1,300 of these lines (A7 and L5(d)) if disks are wanted only for 2 < k < 4 and if 11.8 is proved without continuity in the drift. Another 2,000 (B1, B3, B4) serve Section 7 only.

Method: own derivation first; library search and `whole-check.md` afterwards (it agrees with me on every computation; it does not mention the gaps G1, G4, G6, G8, G11). Library names marked ✓ were elaborated with `lean/tools/check` (a test file).

---

## 1. The check

### 1.1 What was recomputed, with the result

**Section 3**
- Kernels: −log|z| inverts −Δ/2π; the disk kernel has normal derivative −1 on the circle, constant, so invisible to neutral tests. Pinned kernels −log|z−w| + l(log⁺|z| + log⁺|w|), l = 1 plane, 2 half-plane. ✔
- Strip: radial energy ½∫u'², so variance rate 2; cylinder ∫u'², rate 1; mode energies ¼∫(u'²+n²u²) and ½∫(…), covariances (2/n)e^{−n|t|} and (1/n)e^{−n|t|}. Mixed half-strip: (2/n)(e^{−n|x−x'|} − e^{−n(x+x')}). ✔
- Mean ε^{k/2}E e^{γh_ε} → e^{kR/2}; edge ε^{k/4}E e^{γh_ε/2} → e^{kR/8} = e^{λ²R/2}. λQ = d + λ²l/2 in both cases. Chaos range: bulk k < 4; edge γ/√2 < √2, that is k < 4. ✔
- (3.3): exponent dp + (b/2)p(1−p) with b = λ²l. (1+p)-moment: annulus s gives s^{p(d−b(1+p)/2)}, summable for small p because b < 2d. ✔
- Edge exponent f(p) = (2−k/2)p + kp(1−p); f(p) − 1 = −(kp−2)(p−½), so f > 1 exactly for ½ < p < 2/k; the interval (½, min(1,2/k)) is never empty for k < 4. At k = 2 and beyond, the *mean* area near an edge is infinite, so the restriction q < min(1,2/k) is really needed. ✔
- Uniform test estimate O(r^{−1/2}): Fourier weights (1+|j|)^{−4} are summable over ℤ²; union bound r^{−2}·r^{m/2} is summable for m > 4. ✔ Conformal change of a radial test costs O(ε) in the rescaled C⁴ norm, so O(ε^{1/2}) in the field. The variable shift s ↦ s − log|f'(z)| costs only the end bands. ✔
- 3.2: the recursion F(t) ≤ Ce^{−ct²} + F(3t/4)² gives first a rate (start c' = 3/T, F(T) ≤ e^{−4}), then rates multiplied by 3/2. ✔
- 3.3: second moments of D_ε bounded, off-diagonal covariances → 0, so ∫φ(D_ε − E D_ε) → 0 in L². The Haar step needs only that null sets of the group are invariant under left translation. ✔
- Campbell formula: singularity γ in the bulk (λ=γ, l=1) and on the edge (λ=γ/2, l=2). ✔

**Section 4**
- s harmonic, u_t(y) = (y/t)g_t(y−dt), entrance density (2/v)u_t s, no-return probability s(y−b)/s(y), flux (v/2)·∂_y p·(…): the product at the last visit is exactly u_r(b). Last zero: density d·g_t(dt), total mass 1. ✔
- Weights: d = (W−k/2)/γ (wedge), W/(2γ) (cone); W = k+2−γα and k+4−2γα. Last-zero chart = DMS 4.5, 4.10 with x = −t. ✔
- Clock: U = e^{γX/2}, dτ = (kv/4)e^{γX}dx gives dimension 2 + 4d/(γv). ✔
- n(H ≥ r) = e^{−2cr/v}; tails z^{−c/λ_D}; (s,m) ↦ (e^{cb}s, S_b m) preserves ds n_w. Indices: area c/γ = a/2 < ½, length a = 1−2w/k in (0,1). Required moments a/2 < min(1,2/k) and a < 1 hold on the whole thin range. ✔
- Disk: c = 2/γ−γ/2, a = 4/k−1 < 4/k, moments q < 4/k (b = k/2, d = 1; b = k, d = 2). For 2 < k < 4 the disk measure is n_{k−2} up to a factor. ✔

**Section 5** All rules checked: the truncated variation is finite, continuous and strictly increasing across every non-constant interval; the logistic gauge is monotone and equivariant; the comparison of two charts along a common one-sided arc is Schwarz reflection. ✔

**Section 6**
- Distortion in the strip: 1−|ζ| ≍ e^{−|x|}δ, |ζ'| ≍ e^{−|x|}; the three displayed bounds follow. Increment variance ε(M+|log ε|) + e^{CM}ε^{−6}t with ε = t^{1/8}. Chaining from depth m₀ ≍ M gives E sup ≤ CM; Markov with M³ is summable over j. ✔
- 6.2: normal derivative on the circle (2−r)/(2γ) − α₀ = −Q, cancelled by Q|F'|; slope r/γ − Q = (w−k/2)/γ. ✔
- 6.3: success probability e^{−c(r−m)}; packing exponent −k−γQ = −2−3k/2, 11−4−3k/2 > 1; Harnack ratios 3 and 3/2; 2^{1/4}·3/4 = 0.892 < 1; error e(A,D) from Σ √n|a_n|e^{−nu} ≤ CAe^{−u} for u ≥ 1. ✔

### 1.2 Gaps, with repairs

| | Place | What is missing | Repair |
|---|---|---|---|
| G1 | 3.1, "Gaussian fields as above" | The list of fields is never given; the later sections use the lemma for wedge, bead, disk, mixed and component fields, none of which is "Gaussian as above" | State it for a class: `LocGood`: a.s. on each member of a countable cover by disks and flat half-disks the field is (zero boundary / mixed field) + continuous function. Everything except mean and moments is a statement on this class (A2, A4) |
| G2 | 3.1, "including random additions" | Must be one event, then all continuous u; not "for each u almost surely" | A2: the good event is on the Gaussian part alone |
| G3 | 05:186, 05:248 | Two definitions of the measures: circles (DMS) and averaged smooth tests. Equality only a.s. in each *fixed* chart | Keep the averaged rule as the definition; node A1 contains the equality with circles, needed only for the wording of item 1.1 |
| G4 | 3.3, statement | "every similarity chart of a given type" and "a single Borel rule" are not a formula; the marked point is part of the input | A10 (one chart) and A11 (abstract group statement) |
| G5 | 3.3, proof | Subtracting E γ^{−1}log μ(B_ε) needs E\|log μ(B_ε)\| < ∞ | From A5 (first moment) and A9 (inverse moment) |
| G6 | 4, first lines | "conditioned to stay positive, with entrance at zero" is a definition only for d > 0 | Definition for all d ≥ 0 at once: R^{v,d} = law of ‖√v W_t + d t e‖, W Brownian in ℝ³. For d > 0 equality with the part after the last zero is node L1 |
| G7 | 06:52, bridge | "given its duration, a Brownian bridge" is used only for: the reversed, negated bridge has the same law | L3 states exactly this; no bridge theory needed |
| G8 | 06:285–299 | The maximum description is obtained "for almost every m by differentiation"; later it is used for every m, and the measure n is not defined before | Define n by the maximum description (all m) and prove the first-hit description (B2) |
| G9 | 06:394–397 | "recovered simultaneously by counting": needs the uniform strong law on compact label intervals *and* distinct labels | C2(d): monotonicity in the label and rational labels |
| G10 | 06:491 | Conditional law "at every positive l" must be a kernel, not an a.e. class | C3: explicit formula: bias by D₀^a, add λ^{−1}log(l/D₀) |
| G11 | 6.2, "outside the right half-strip" | It is the *open* exterior of the closed half-strip, and the constant is that of a pin with support there. The log cutoffs at corners (08:166) are not needed: a function with zero trace on {x=0} is approximated by functions vanishing for x < ε | O4 |
| G12 | 6.3, "initial segment, with a choice at the atom" | Not a formula | P9: there are Π and Λ ∈ [0,∞] such that the actual marks are the points with label < Λ, or with label ≤ Λ |
| G13 | 6.3, last sentence | "whole Poisson sample if the total area is infinite" uses that Λ < ∞ gives finite area, a.s. for all Λ at once | From C2(b), integer labels |

Smaller remarks. (a) 05:314: Kahane is used for concave powers 0 < p < 1; the library theorem `LQGMetric.Kahane.kahane_convexity_rpow` ✓ covers only q ≤ 0 or q ≥ 1, but the general `kahane_convexity` ✓ applies to F(y) = −y^p. (b) 06:158: the unit intervals after the first hits of j may overlap; harmless, since one interval alone already has mass → ∞ in probability. (c) 6.3 gives the laws of area and lengths *as functions of the component field*; that the upper bank length is the length of the real interval of the ambient field is a separate assertion (11-geometry 72 to 80, by M4). (d) The whole-plane field is not used across the puncture in 3.2; circles are about a *deterministic* point.

---

## 2. The shortest valid way

**2.1 What the later sections really use** (read in their text)

| Used | Where | Exact form needed |
|---|---|---|
| Area and length rule, all conformal maps at once | 12a:183, 13:282, 22, 31, 33b:212, 35:205–215, 39:421, 45:138, 48:206 | The full simultaneous form (A4) IS needed: disk automorphisms and maps chosen from the field occur. Do not weaken |
| Weyl rule on one event | 12a, 19 (14.1), 22, 23.5 | A2 |
| 3.2 sections | §§8, 9, 13, 17, 23, 30 | for `LocGood` fields |
| 3.2 negative moments | 6.3 (first inverse moment), 3.3, §§22, 23 | all p > 0; §22 repeats the proof for *lengths*: prove both together (A9) |
| 3.3 | 13.1, 13.2, 16.2, 17.1, 23.3, disks | A10 + A11 |
| 4.1 | §7 (duration-marked reversal), 9.1, 11.1, §22 | (a) for d ≥ 0, (b) for d > 0 |
| Continuity in d | 11.8 only | drop if the monotone argument of the reading of Sections 11 to 13 replaces 11.7 and 11.8 |
| Bessel clock, 2.1 and 2.2 for Bessel | §7 case 2 and 9.1 (end) | B1, B3. In 9.1 only "durations of beads" are read; with a chain defined by the order of its beads this sentence is not needed |
| 6.1 | 6.2, 6.3, 9.1, §28 | as stated |
| 6.2 | 6.3, 9.1 | as O4 |
| 6.3 | 8.2, 14.1 | as P9 |
| Disk moments up to 4/k | §§24 to 35 only for 2 < k < 4, where a < 1 | the first moment is enough; A7 can be dropped unless the items want disks for k ≤ 2 |

**2.2 What the libraries replace** (✓ = name elaborated)
- `QuantumZipper.Williams.williamsDriftDecomposition_holds` ✓: for d > 0 the path "P^{−d} from b reversed from its first zero, then b + independent R" has the law of R. Since the glued path has its last visit to b at the gluing time, this gives 4.1(a) with duration and independence. `Williams.wedge_translation_uncond` ✓: level invariance for d > 0. `Williams.lintegral_shift_postLast` ✓: kernel identity useful for L1, L3.
- `CoordChangeArea.ae_map_qAreaMeasureOn_coordChange` ✓: coordinate change for one *fixed* map of ℍ into ℍ. Not simultaneous. `AreaOffsets.ae_isLQGGood` ✓: circles converge uniformly over radii a·2^{−k}, a in [1,2]. This does not give the simultaneous rule either (the radius |f'(z)|ε varies with z): the text's averaging over log scale is the right device.
- `WedgeCan.ae_sphere_null_uncond` ✓ (all circles about 0 null, free field on ℍ), `PositivityArea.ae_forall_pos_qAreaMeasure` ✓, `FracMom.lintegral_qBoundaryMeasure_rpow_le` ✓, `WedgeFinZero.lintegral_ball_rpow_le` ✓, `WedgeFinZero.ae_logSing_ball_lt_top` ✓ (finite area at a log point, α < Q), `WedgeInf.wedgeInfiniteTotal` ✓.
- `LQGMetric.lintegral_qAreaMeasureOn_ball_rpow_lt_top_of_neg` ✓: all negative moments, fixed ball, zero boundary field on the square.
- `CameronMartin.integral_mul_tiltDensity` ✓, `CameronMartin.abs_measureReal_shift_sub_le` ✓, Palm formulas in `PalmFormula`, `PalmArea`, `PalmFree`.
- `StrongMarkov.indepFun_smPath` ✓. `InteractingSLE.GFF.exists_markovMap` ✓ (Markov property, zero boundary). `LQGMetric` Field/MarkovExt.lean (`extVec`, `zbExt`) for the whole plane.
- `InteractingSLE.exists_measurable_normalizedRiemannMap`: measurable normalized Riemann maps; replaces 07:72–93. `QuantumZipper` Complex/KoebeDistortion.lean, BasicsReflection.lean, CaraExt.lean: distortion (with a worse exponent, which is enough in O1), reflection, boundary extension.
- `InteractingSLE.Bessel.*` (`IsBesselPath`, `ae_isBesselPath`, `ae_eq_besselProc_of_isBesselPath`): dimension δ = 1+2c > 1 through collisions; replaces edition 550–581.
- `InteractingSLE.Coupling.exists_subseq_tendsto_of_marginals` ✓ would do the weak limit of 6.3, but P8 makes it superfluous.
- `IGBlueprint.Curve` and its σ-algebra replace the parametrization by truncated variation (07:32–49).
- Not found in the allowed libraries: Poisson processes of marks (one exists in a library which this project does not use), lateral Ornstein–Uhlenbeck modes, fields on strip or cylinder, recovery of the field from its area, uniform test estimate.

**2.3 What can be left out for the 19 items**
05:28–38 (γ = 0), 05:54–67 (prime ends by nested sets), 06:244–254 and 06:404–431 (comments on DMS), 07:9–17 (H^{−3}: use Mathlib distributions with the cylinder σ-algebra), 07:32–49, 07:121–127 if section nullity is proved first (it is, by A8, for all fields in question), lifetime T among the masses D in (4.12).

**2.4 Fields through three models only.** Everything is transported from ℂ and ℍ: strip = ℍ by log, cylinder = ℂ∖0 by log, disk = ℍ by a Möbius map (free field modulo constants is invariant). A free field on ℍ is √2 times the even part of a whole-plane field (kernel −log|z−w| − log|z−w̄|). So one Markov property (whole plane) is enough.

---
## 3. Node texts

**Conventions.** γ ∈ (0,2), k = γ², Q = 2/γ+γ/2. Fields are Mathlib distributions (`Fld U` of the draft of the surfaces). `S = ℝ×(0,π)`, z = x+iy; S ↔ ℍ and the cylinder ↔ ℂ∖0 by exp. (λ,l,d₀) = (γ,1,2) for area, (γ/2,2,1) for length, b = λ²l. "Std" = standard. Lines = lines of Lean, difficulty 1 (easy) to 5. All fields live on a probability space (Ω,P).

### Fields (F)

**F1. Models and pins.** *Statement.* K_ℂ = −log|z−w|, K_ℍ = −log|z−w|−log|z−w̄|, K_𝔻 = −log|z−w|−log|1−zw̄|. h is *free on U* (U = ℂ,ℍ,𝔻) if (h,φ), φ ∈ C_c^∞(U), ∫φ = 0, is centered Gaussian with covariance ∬φKψ. (a) If G is free on ℂ, then (G+G∘conj)/√2 restricted to ℍ is free on ℍ. (b) For ψ: ℍ→𝔻 Möbius and h free on 𝔻, h∘ψ is free on ℍ. For z ↦ az+b and z ↦ 1/z the same on ℂ (tests away from 0, ∞ and the pole). (c) For σ the unit circle (semicircle) law, h−(h,σ) has the covariance K + l(log⁺|z|+log⁺|w|), l = 1 (2), on all tests; (h,σ) is the L² limit of smooth averages. The same for σ a smooth probability density with compact support in U. *Proof.* Covariance computations; mass-zero tests cancel functions of one variable. *Uses* `LQGMetric.IsWholePlaneGFF`, QZ `IsFreeGFFModConstH`. *Difficulty 2, 700 lines.*

**F2. Local splitting.** *Statement.* h pinned free on ℂ or ℍ, pin with support off the closed disk B̄. (a) B ⊂ U a disk: h|_B = Z + 𝔥, Z zero boundary field on B, 𝔥 a.s. harmonic on B, Z independent of (𝔥, h|_{U∖B̄}). (b) U = ℍ, B a half-disk centered on ℝ, B* its double: h|_B = (Z+Z∘conj)/√2 + 𝔥, Z zero boundary field on B*, 𝔥 the restriction of an even harmonic function on B*, same independence. (c) For finitely many disjoint disks the Z_i are independent and independent of the rest. If the pin meets B, the same holds with a random constant added. *Proof.* (a) Markov property of the whole-plane field; (b) by F1(a) with the symmetric set B*; (c) use the union. *Uses* F1, `LQGMetric` Field/MarkovExt, `InteractingSLE.GFF.exists_markovMap`. *3, 900.*

**F3. Radial and lateral parts.** *Statement.* h free on ℍ with semicircle pin, H = h∘exp on S. Then H = X + Y, X(x) the average over {x}×(0,π) (continuous version), X two-sided Brownian motion, X(0) = 0, variance rate 2; Y independent of X, Y = Σ_{n≥1} Y_n(x)cos(ny) (in distributions; also locally uniformly after pairing in y), Y_n independent, stationary, continuous, E Y_n(s)Y_n(t) = (2/n)e^{−n|s−t|}. Y is invariant in law under translations, y ↦ π−y, x ↦ −x. For h free on ℂ: rate 1, cos and sin modes, covariance e^{−n|s−t|}/n. *Proof.* Expand K in the strip: −log|e^z−e^w|−log|e^z−e^{w̄}| = −2max(x,x') + Σ(2/n)e^{−n|x−x'|}cos ny cos ny'. *Uses* F1. *2, 700.*

**F4. Change of law.** *Statement.* (a) Std Cameron–Martin for a finite-energy shift u (energy ‖u‖² = (2π)^{−1}∫|∇u|²): the laws of h+u and h are equivalent, density exp((h,u)_∇ − ‖u‖²/2). (b) Let B be a disk or a flat half-disk, Z the zero boundary (mixed) field on B, B' ⊂⊂ B concentric, 𝔥 independent of Z and a.s. smooth on B (up to the flat side, any normal derivative). Then the laws of (Z+𝔥)|_{B'} and Z|_{B'} are equivalent, conditionally on 𝔥. (c) The density in (a) is continuous in L² in u. *Proof.* (b): multiply 𝔥 by a cutoff equal to one on B'. *Uses* `CameronMartin.*`. *2, 500.*

### Area and length (A)

**A1. Existence.** *Definition.* φ smooth radial probability density with support in the open unit disk; φ^e smooth probability density with compact support in the open upper half of the unit disk, even in x. h_ε(z) = (h, φ_{ε,z}), h^e_ε(x) = (h, φ^e_{ε,x}); M_ε(dz) = ε^{b/2}e^{−bI/2}exp(λh_ε)dz, I the log energy of φ (of the even symmetrization of φ^e). Fix n_j ≥ 2^j. A_j(dz) = n_j^{−1}∫_{n_j}^{2n_j} M_{e^{−s}}(dz) ds. `qArea γ h`, `qLen γ h` := vague limit of A_j on U (on the flat free boundary) if it exists, else 0. *Statement.* There is a sequence n_j, depending on γ only, such that for Z zero boundary field on 𝔻, for the free pinned fields on ℂ and ℍ, and for the mixed field on the half-disk: M_ε(f) converges in L¹ for every f ∈ C_c, the limit does not depend on φ, equals the limit along dyadic circles (DMS (1.1), (1.2)), and A_j converges vaguely almost surely. For fixed M the mass on compacts of n_j^{−1}∫ over [n_j−M,n_j+M]∪[2n_j−M,2n_j+M] tends to 0 a.s. *Proof.* Berestycki's argument: for a point z keep only the z with h_r(z) ≤ α log(1/r) for all r ∈ [ε,r₀], α slightly larger than λl; the second moment of the kept part is bounded, the expected rest is small uniformly in ε; Cauchy in L¹, comparison of two mollifiers by the same estimate. Edge: coupling γ/√2 for the doubled field on the diameter. End bands: expectation ≤ CM2^{−j}. *Uses* F1, F2; QZ `AreaExist`, `BdryExist` (circles, free field on ℍ) as pattern. *5, 1800; to be cut in two: A1a bulk (1000), A1b edge, averaged rule, end bands (800).*

**A2. Good event, Weyl rule.** *Statement.* For h as in A1 there is a measurable event E(h) of probability one, on which: A_j converges; end bands vanish; and for **every** continuous u: U→ℝ (for lengths: continuous up to the edge) the limit exists for h+u and equals e^{λu}·(measure of h). Definition: a random field is `LocGood` if there is a countable cover of U (and of the flat edge) by disks (half-disks) B_i such that a.s. h|_{B_i} = Z_i + u_i, Z_i zero boundary (mixed), u_i continuous on B_i. Then qArea, qLen exist a.s., are locally finite in the interior (on the open edge) and local: they are determined on an open V by h|_V. *Proof.* u∗φ_ε → u locally uniformly. Localize. *Uses* A1. *2, 700.*

**A3. Uniform test estimate.** *Statement.* Z zero boundary on 𝔻, K compact. A.s. there is C with |(Z,ψ)| ≤ C r^{3/2} for all r ∈ (0,1/2), z ∈ K, B_{2r}(z) ⊂ 𝔻, ψ(w) = g((w−z)/r), g ∈ C_c^∞(B_1), ‖g‖_{C⁴} ≤ 1. The same for the mixed field, tests with support in the open half-disk, z up to the flat side. *Proof.* As in the text: grid boxes of size r = 2^{−j}, Fourier series of g in a fixed square, |ĝ_m| ≤ C(1+|m|)^{−4}, moments of order 6 bounded by C(1+j)³ after normalization, union bound over O(4^j) boxes. Mixed: symmetrize the test. (Text form: density r^{−2}ψ, value ≤ Cr^{−1/2}.) *3, 700.*

**A4. Simultaneous change of chart.** *Statement.* h `LocGood` on U. Almost surely, for **all** open V, all conformal f: V → f(V) ⊂ U: qArea(h∘f+Q log|f'|) = (f^{−1})_*(qArea h|_{f(V)}); and, if f extends analytically across an open interval J of the flat boundary of V, maps it into the flat free edge and has f' > 0 there, the same for qLen on J. In particular the measures of the new field exist. *Proof.* On E(h) ∩ (A3): f_*φ_{ε,z} differs from φ_{|f'(z)|ε, f(z)} by O(ε) in C⁴ scale, so the field values differ by O(ε^{1/2}) uniformly on compacts; λQ = d₀+b/2; substitute s' = s−log|f'(z)| under ∫dz∫ds; end bands (A1). *Uses* A1 to A3. *4, 1300.*

**A5. Mean, no atoms, full support.** *Statement.* For the pinned free field: E qArea(dz) = e^{kR(z)/2}dz, E qLen(dx) = e^{kR(x)/8}dx, R(z) = lim(K_σ(z,w)+l log|z−w|). For `LocGood` h: a.s. no atoms, every nonempty open set (interval) has positive mass. (Moments) E M(B_r)^p ≤ Cr^{d₀p+(b/2)p(1−p)}, 0<p<1, and E M(B_r)^{1+p} ≤ Cr^{d₀+p(d₀−b(1+p)/2)} for small p > 0, uniformly for B_r in a compact, also for M_ε, ε ≤ r. *Proof.* Text. Positivity: 0–1 law for the coefficients. *Uses* A1, `LQGMetric.Kahane.kahane_convexity` with F = −y^p, QZ `ZeroOneCM`. *3, 1100.*

**A6. Fractional moments up to the edge.** *Statement.* 0 < q < min(1,2/k). h pinned free on ℍ, R a compact rectangle in ℍ̄: E qArea(R∩ℍ)^q < ∞. Lateral field Y: E qArea_Y([x,x+1]×(0,π))^q is finite and does not depend on x; E qLen_Y([x,x+1]) < ∞ on each bank; cylinder: E qArea_Y([x,x+1]×ℝ/2πℤ) < ∞. *Proof.* Boxes at height 2^{−j}: E mass^p ≤ C2^{−jf(p)}, f(p)−1 = −(kp−2)(p−½) > 0 for ½ < p < min(1,2/k); Σ_j 2^j2^{−jf(p)} < ∞. Y: Kahane, covariance differs by a bounded function on a band. *Uses* A5, F3; QZ `FinArea`. *3, 800.*

**A7. (droppable, see 2.1) Moments above one.** *Statement.* For 0 < q < 4/k: E qLen_Y(unit interval)^q < ∞ (strip), E qArea_Y(unit band)^q < ∞ (cylinder). *Proof.* Comparison with a scale-invariant kernel, Rhodes–Vargas 2.11 (for integers by direct computation, else by the multifractal recursion). *Uses* `kahane_convexity_rpow` ✓, QZ GMC/. *3, 900.*

**A8. Sections.** *Statement.* h `LocGood` on an open U ⊂ S or U ⊂ ℂ∖{z₀}: a.s. qArea({x = c}∩U) = 0 for all c ∈ ℝ, resp. qArea(∂B(z₀,r)) = 0 for all r > 0. *Proof.* Text, two disjoint disks with independent Z₁, Z₂: the countable sets of sections charged by the two measures are independent, neither has a fixed point, so they are disjoint a.s.; continuous factors do not matter. *Uses* A2, A5, F2(c). *2, 400.*

**A9. Negative moments.** *Statement.* (a) X = qArea_Z(B_{1/2}), Z zero boundary on 𝔻: E X^{−p} < ∞ for all p > 0; the same for the length on [−½,½] of the mixed field on the half-disk (used in §22). (b) h free pinned on ℂ, ℍ, or lateral: for K compact in the interior, p > 0, there are C, D, r₀ with E qArea(B_r(z))^{−p} ≤ Cr^{−D}, z ∈ K, r < r₀. *Proof.* Text; for (b) use that e^{−pγ𝔥} is subharmonic: E sup_{B_r}e^{−pγ𝔥} ≤ C sup E e^{−pγ𝔥} ≤ Cr^{−C'}. *Uses* F2, A2, A5; `lintegral_qAreaMeasureOn_ball_rpow_lt_top_of_neg` ✓ gives (a) for area after a chart change and Weyl. *3, 800.*

**A10. The field is read from the area, one chart.** *Statement.* U open. There is a Borel map Rec_U from Radon measures on U to `Fld U` with Rec_U(qArea h) = h a.s. for every `LocGood` h on U. If p ∈ U, and h is a field on U with h = G+g, G free (pinned) on U, g ∈ L¹_loc(U) continuous on U∖{p}: h is a Borel function of the measure on U∖{p}. *Proof.* On a rational disk B: L_ε(z) = γ^{−1}log μ(B_ε(z)) − e_{B,ε}(z), e_{B,ε} = E of the same for Z_B; ∫φL_ε → (Z_B,φ) in L² (text; 1.1 above), along a deterministic subsequence a.s. for countably many φ; adding continuous u adds ∫φu since log μ changes by γ·[min u, max u]. Glue with a partition of unity. At p: cutoffs χ_j at radius 2^{−j}, |(G,φχ_j)| ≤ C2^{−3j/2} by A3. *Uses* A2, A3, A5, A9, F2. *4, 1200.*

**A11. All charts of a group at once (abstract).** *Statement.* Γ a second countable locally compact group with a σ-finite left-quasi-invariant measure; F, M std Borel with measurable left actions of Γ; ρ: F → M equivariant, measurable; R: M → F measurable; h: Ω → F such that for each g ∈ Γ, a.s. R(ρ(g·h)) = g·h. Then there is a measurable R': M → F with: a.s., for all g ∈ Γ, R'(ρ(g·h)) = g·h. *Proof.* R'(m) := the value f for which g^{−1}·R(g·m) = f for almost every g (if any). By Fubini a.s. for a.e. g; replacing h by g₀·h only translates the null set. *Applied to* dilations of ℍ, translations of S, similarities of ℂ (with the marked point), Möbius maps of 𝔻 (35:211). ρ equivariant for all g at once only on the a.s. event of A4: replace F by the invariant set of good fields. *2, 300.*

**A12. Campbell (rooted) formula.** *Statement.* G pinned free on ℂ or ℍ with pin σ, kernel K_σ; m = qArea or qLen; N an independent random element. For measurable F ≥ 0: E∫F(G,N,z)m_G(dz) = ∫E F(G+λK_σ(·,z),N,z)e^{λ²R(z)/2}dz over the interior, resp. the open edge. With a deterministic continuous mean the density gets the factor e^{λ·mean(z)}. *Proof.* Tilt at level ε, uniform integrability from A5. *Uses* `palm_formula_area_free`, QZ `PalmFormula.palm_formula` for the pattern. *3, 600.*

### Levels (L)

**L1. The motion R^{v,d}.** *Definition.* v > 0, d ≥ 0: R^{v,d} is the law on C([0,∞)) of t ↦ ‖√v W_t+dte₁‖, W Brownian in ℝ³. *Statement.* (a) Finite-dimensional laws: entrance density (2/v)u_t(y)s(y), transitions q_t(x,y) = p^d_t(x,y)s(y)/s(x) (formulas of 06:16–26). (b) Started at x > 0 with the same transitions the law R^{v,d}_x is weakly continuous in x ≥ 0 and (R^{v,d}) in d ≥ 0. (c) R_t → ∞ a.s., R_t > 0 for t > 0. (d) For d > 0, R^{v,d} is the law of √vB_{L+·}+d(L+·), L the last zero. *Proof.* (a) d = 0: heat kernel averaged on spheres; d > 0: tilt by exp(d⟨e₁,W_T⟩/√v…) and average over rotations, sinh(r)/r. (d) from (a) and `lintegral_shift_postLast` ✓. *3, 1100.*

**L2. Last passage at b.** *Statement (4.1(a)).* v > 0, d ≥ 0, b > 0, R of law R^{v,d}, T = sup{t: R_t = b}. The pair ((T,(R_{T−u})_{0≤u≤T}), (R_{T+u}−b)_{u≥0}) is independent, the first has the law of (τ,(X_u)_{u≤τ}), X = b+√vB−du, τ its first zero, the second the law R^{v,d}. *Proof.* d > 0: the glued path of `williamsDriftDecomposition_holds` ✓ has law R^{v,d}; its last visit to b is the gluing time, so the pair is a measurable function of the path. d = 0: let d ↓ 0 in the gluing identity (τ_d → τ_0 a.s., L1(b)), then read off again. *4, 900.*

**L3. Last zero.** *Statement (4.1(b)).* d > 0, X = √vB+dt, L its last zero. (X_{L+u})_u has the law R^{v,d} and is independent of (L,(X_u)_{u≤L}); L has the density d·g_t(dt); and (L,(X_u)_{u≤L}) and (L,(−X_{L−u})_{u≤L}) have the same law. *Proof.* Flux computation of the text (barrier zero): joint density of L and of finitely many values before and after. The last part: given L = t the density of the values before is a product of g's divided by g_t(0), symmetric. *Uses* L1. *4, 700.*

**L4. Charts of wedge and cone.** *Definition.* (v = 2 strip, v = 1 cylinder.) First-hit chart: X(t) = √vB_t+dt, X(−t) = −R^{v,d}_t, t ≥ 0, independent. Last-zero chart (d > 0): X(t) = R^{v,d}_t, X(−t) = √vB_t−dt. Field X(Re z)+Y(z), Y lateral, independent. *Statement.* (a) First-hit chart, a ∈ ℝ, T_a the first hit of a: (X(T_a+·)−a, Y(T_a+·)) has the law of (X,Y). (b) d > 0: first-hit chart recentered at its last zero has the last-zero law. (c) The last-zero chart with d = Q−α, v = 2, after z = −log, is QZ's `wedgePath α Q`. (d) d = (W−k/2)/γ, resp. W/(2γ), equals Q−α for W = k+2−γα, resp. k+4−2γα. *Proof.* (a) a < 0: L2 at level −a; a > 0: inverse map (text 110–115: the two recenterings are inverse to each other pathwise); Y is independent and stationary. (b) L3. *3, 800.*

**L5. Tails.** *Statement.* (a) E sup_{[j,j+1]}e^{−λ₀R^{v,d}} ≤ C(1+j)^{−3/2}, uniformly for d in compacts of [0,∞); for d > 0 even Ce^{−cj}. (b) First-hit chart, every d ≥ 0: area of {x < 0} and both bank lengths there are a.s. positive and finite; area and both lengths of {x > 0} are infinite. (c) The left area function x ↦ qArea({Re z < x}) is a.s. finite, continuous, strictly increasing from 0 to ∞. (d) [only for 11.8] continuity in law in d. *Proof.* (a) density ≤ Cj^{−3/2}. (b) Σ over bands of E(sup)^q-moments with A6; right: mass of the unit band after T_j is e^{λj} times a variable of fixed law in (0,∞), so → ∞ in probability. (c) A8, A5. *Uses* L1, L4, A6. *2, 700; (d) 400 more.*

**L6. Log insertions.** *Statement.* h pinned free on ℂ or ℍ, α < Q, h' = h−α log|z|: qArea(h') finite on bounded sets, on ℍ also qLen; E(mass of the band −j−1 ≤ log|z| ≤ −j)^p ≤ Ce^{−cj} for some small p, c > 0. The semicircle approximations of the length *through* 0 have no atom at 0 in the limit in probability. h' and the cone (wedge) field with d = Q−α differ, in one coupling, by a function of |z| continuous on |z| > 0. *Proof.* (4.7), (4.4), L1. *Uses* A6, F3, `ae_logSing_ball_lt_top` ✓. *2, 500.*

### Bessel clock and excursions (B); used by Section 7

**B1. Clock.** *Statement.* X continuous, X = √vB+dt up to a stopping time, U = e^{γX/2}, τ(x) = ∫(kv/4)e^{γX}. (a) In the time τ, U solves dU = dβ+((δ−1)/(2U))dτ, δ = 2+4d/(γv), β Brownian. (b) d < 0: total clock finite, ∫dτ/U < ∞, U → 0. (c) d ≥ 0, first-hit chart: τ(−∞) = 0 at the left end, U started from 0 is the Bessel process of dimension δ ≥ 2 (`IsBesselPath c 0 b U`, c = (δ−1)/2). *Proof.* Itô, time change, uniqueness `ae_eq_besselProc_of_isBesselPath`. *3, 800.*

**B2. The excursion measure.** *Definition.* c > 0, v > 0: n_{v,c} on two-sided paths modulo translation, n = ∫_ℝ (2c/v)e^{−2cm/v} law(m−R on both sides of 0) dm, the two halves independent R^{v,c}. *Statement.* (a) n(H ≥ r) = e^{−2cr/v}. (b) For every r ∈ ℝ, n(·|H ≥ r) recentered at the first hit of r: X(−t) = r−R^{v,c}_t, X(t) = r+√vB_t−ct, independent. (c) Reversal x ↦ −x preserves n, with the clock τ. (d) S_b* n = e^{2cb/v}n for S_b = "+b". *Proof.* (b) By (d) r = 0. Let X' = √vB−ct, M = max. Claim: given M = m, X' up to its maximum is √vB+ct stopped at m, and m−X' afterwards is R^{v,c}, independent; M has density (2c/v)e^{−2cm/v}. This follows from the strong Markov property at the hits of the grid jε, conditioning on "never ε higher", and L1(b), ε ↓ 0. Then use L2 on the left half. *Uses* L1, L2. *3, 900.*

**B3. Excursions of the recurrent Bessel process.** *Statement.* 0 < δ < 2, c = (2−δ)γv/4. Bessel process of dimension δ from 0, zero set F, local time of 2.1. The excursions (2.2) form a Poisson process of intensity const·n_{v,c} read through B1. For 0 ≤ u < u' deterministic the path on [T_u,T_{u'}] and its time reversal have the same law. *Proof.* Text 301–329. *Uses* 2.1, 2.2, B1, B2. *4, 900.* Needed only for §7, case 2.

**B4. Reversal at the last passage.** *Statement.* δ_+ > 2, U Bessel of dimension δ_+ from 0, u > 0, T the last visit to u: (T,(U_{T−t})_{t≤T}) has the law of the Bessel process of dimension 4−δ_+ from u until its first zero, with its lifetime. *Proof.* L4(b), L2, B1; the clock is an integral of the value. *Uses* B1, L2, L4. *2, 300.* Needed only for §7, case 1.

### Beads, chains, disks (C)

**C1. The bead measure.** *Definition.* 0 < w < k/2, c = γ/2−w/γ, a = 1−2w/k = 2c/γ. n_w := n_{2,c} ⊗ law(Y), pushed to fields X+Y on S modulo translation. *Statement.* (a) Reversal z ↦ iπ−z and reflection z ↦ x+i(π−y) preserve n_w. (b) S_b* n_w = e^{cb}n_w. (c) For D = area A (λ_D = γ) and each bank length L (λ_D = γ/2): 0 < D < ∞ n_w-a.e., n_w(D > z) = K_D z^{−c/λ_D}, K_D = E D₀^{c/λ_D} ∈ (0,∞), D₀ the value in the chart with maximum 0. *Proof.* D = e^{λm}D₀ under B2; moments: A6 with some q ∈ (a/2, min(1,2/k)) for area, q = 1 > a for length, L5(a) on both ends. *Uses* B2, A6, L5, F3. *2, 600.*

**C2. The Poisson chain.** Π Poisson on (0,∞)×beads, intensity ds⊗n_w. *Statement.* A.s.: (a) the labels are distinct and dense; the area and each bank length of the beads with label in I is finite for bounded I, positive for nonempty open I, infinite for (0,∞). (b) For all S > 0 simultaneously Σ_{s≤S}D < ∞. (c) On each bank the intervals [Σ_{s'<s}L, Σ_{s'≤s}L] have null complement in [0,∞), equal to the closure of the end points with 0; the two complements are order isomorphic (pinches). (d) For D = A, L_left, L_right or e^{γH/2}: sup_{s≤S}|K^{−1}ε^{c/λ_D}#{(s',m): s' ≤ s, D(m) > ε} − s| → 0 as ε ↓ 0, all S (for H: e^{−cn}#{s' ≤ s, H ≥ −n} → s, n → ∞). (e) (s,m) ↦ (e^{cb}s,S_b m) preserves the law. (f) 𝓛(Π) := (L_n)_{n∈ℕ}, L_n = sequence of the marks with H ≥ −n in the order of labels: L_n is i.i.d. with law Q_{−n} := n_w(·|H ≥ −n), and there is a Borel map Φ with Φ(𝓛(Π)) = Π a.s. *Proof.* Std; (d) strong law plus monotonicity; (f) from (d). *Uses* C1 and a small Poisson library (**C0**: existence, marking, thinning, mapping, strong law; 900 lines, shared with §2 and with the draft of the surfaces's `SrfPoisson`). *3, 1100 + C0.*

**C3. Disks and spheres of fixed mass.** *Statement.* Disk, 2 < k < 4 (or all k with A7): c = 2/γ−γ/2, v = 2, D perimeter, λ = γ/2; sphere: v = 1, D = area, λ = γ; a = 4/k−1. E D₀^a ∈ (0,∞). For l > 0 let κ_l := law of (field with maximum 0) + λ^{−1}log(l/D₀) under the bias D₀^a/E D₀^a. Then κ_l has D = l a.s., κ_l = S_{λ^{−1}log l}*κ_1, and the disk (sphere) measure is ∫κ_l a E D₀^a l^{−a−1}dl. For 2 < k < 4 the disk measure is n_{k−2}. The area of a disk is finite. *Proof.* Change of variable l = e^{λm}D₀. *Uses* B2, A6 (A7), L5. *2, 400.*

### Records and charts (M)

**M1. Determination.** *Statement.* X: Ω→E, Y: Ω→F measurable, E, F std Borel. If the measure ∫δ_x⊗κ(x)⊗κ(x), κ = cond. law of Y given X, is carried by {y = y'}, there is a Borel f with Y = f(X) a.s. If moreover X = g(Y) a.s., f inverts g a.s. *1, 150.*

**M2. Domains.** *Statement.* (a) U(ω) random open sets are measurable if {B̄(q,r) ⊂ U} is measurable for rational q, r. The component of a rational point, the complement of a random compact set and its components are measurable. (b) Normalized Riemann maps of simply connected proper components, their inverses at interior points and derivatives are jointly measurable. (c) If the map extends continuously to an arc or to a prime end specified by a sequence, the boundary value is measurable. *Uses* `exists_measurable_normalizedRiemannMap`. *2, 600.*

**M3. Common one-sided arc.** *Statement.* D₁, D₂ simply connected, F_i: ℍ→D_i conformal, W ⊂ D₁∩D₂ open, I_i ⊂ ℝ open intervals such that F₁^{−1}(W), F₂^{−1}(W) contain relative half-neighbourhoods of all points of I₁, I₂, and F₂^{−1}∘F₁ extends to a homeomorphism I₁→I₂. Then it extends analytically across I₁ with positive derivative, and for fields h₁, h₂ in the two charts of one field on W that are `LocGood` up to I₁, qLen(h₁)|_{I₁} is mapped to qLen(h₂)|_{I₂}. A criterion for the hypothesis: the physical arc is a Jordan arc J and W contains a Jordan domain with J on its boundary. *Uses* `BasicsReflection`, A4. *2, 500.*

**M4. Gauges.** *Statement.* (a) Thick wedge (chain with one bead): there is exactly one translation with area({x<0}) = 1; one dilation with length one on [0,1] (negative bank: [−1,0]). (b) Finite bead: one translation with half the area in {x<0}. (c) Cone: |·|-scale by area one, rotation by a point of the curve. All Borel, equivariant; conversions between them Borel. *Uses* L5(c), A8. *1, 350.*

**M5. Chains as records.** *Statement.* A family of beads with locally finite prefix lengths, infinite total, dense order: the record "for the j-th rational the interval on the left bank containing it, and the bead in gauge (b)" is std Borel valued; prefix sums, order, pinches, and the lists L_n, are Borel functions of it, and it is one of (L_n)_n. *Uses* C2, M4. *2, 450.*

### Crosscut observations (O)

**O1. Distortion in a strip.** *Statement.* F: S→C conformal, C ⊂ ℂ simply connected, C ≠ ℂ. There is C_F such that with δ = 1∧y∧(π−y), M = 1+|x|: |log|F'(z)||, log⁺|F(z)|, −log dist(F(z),∂C) ≤ C_F(M+|log δ|); and for z, w in one band of width 3: |F(z)−F(w)| ≥ e^{−C_F M}δ(z)^{C_F}(1∧|z−w|). *Proof.* Text. The exact powers 1, 3, 2 are not needed; the library exponent is enough (then ε = t^{η}, η small, in O2). *Uses* `KoebeDistortion`. *2, 400.*

**O2. Modes of a component field.** *Statement.* C ⊂ D ∈ {ℂ,ℍ}, F as in O1, p₁..p_m ∉ C, G smoothly pinned free on D, H = G∘F+Q log|F'|+Σc_j log|F−p_j|+A, A random constant. A.s. there are continuous functions a_n, n ≥ 0, on ℝ with ∫a_n ψ = lim_{l→∞}(H, ψ(x)χ_l(y)cos(ny))·c_n for **all** ψ ∈ C_c^∞(ℝ) (c₀ = 1/π, c_n = 2/π; χ_l the fixed cutoffs of the text), and sup_{[j,j+1]}|a₀|+Σn^{−2}sup_{[j,j+1]}|a_n| ≤ C₀(1+|j|)³ for all j ∈ ℤ. The same for random (F,p,c) independent of G, for countably many at once, and for the fields of L4 and C1 (there n_w-a.e.). (D = 𝔻 is reduced to ℍ by F1(b).) *Consequences.* The right side defines `mode n H` as a Borel function of the distribution; mode n (H(·+x₀)) = (mode n H)(·+x₀) for all x₀ at once; mode n H(x₀) is a function of H|_{x<x₀}; P_u(x,y) = Σa_n(u)e^{−n(x−u)}cos ny is harmonic for x > u, and → 0 with all derivatives on compact x-bands as u → −∞. *Proof.* Text: variance ≤ CM, increments ≤ Ce^{CM}t^{η}, dyadic chaining from depth C'M, Markov with M³. *Uses* O1, F1, `GaussianLQG`-type maximum bound (or QZ `GaussianToolkit`). *4, 1500.*

**O3. Fields read at a moving cut.** *Statement.* For H as in O2 the map (H,x₀) ↦ (H(·+x₀)|_{x<0}, (mode n H(x₀))_n) is Borel, and for test ψ on {x>0} the function x₀ ↦ ∫ψ·P_{x₀}(·+x₀) is continuous. *2, 250.*

**O4. Law beyond a cut (6.2).** *Statement.* F: S→C ⊂ ℍ conformal; S_+ = {x>0}; the two sides of S_+ are mapped by the continuous extension of F to open real intervals, F(+∞) = V ∈ ℝ, F(S_+) contains a half-neighbourhood of V, and z ↦ F extends conformally in ζ = e^{−z} near 0. 𝔪: ℍ→ℝ such that μ := 𝔪∘F+Q log|F'| is harmonic on S_+, C¹ up to the open sides with normal derivative 0, and μ−dx is bounded for x ≥ 1. Let h−𝔪 be free on ℍ, 𝒢 = σ of h on the open set ℍ∖cl F(S_+), with a pin supported there (so constants are fixed), H = h∘F+Q log|F'|. Assume that H has the modes of O2 across x = 0. Then conditionally on 𝒢, H|_{S_+} = a₀(0)+dx+P_0(x,y)+G^+(z), where a_n(0) are 𝒢-measurable and G^+ is independent of 𝒢 with the law √2·(even part of Z)(e^{−z}), Z a zero boundary field on 𝔻. Equivalently: G^+ = X^++ΣY^+_n cos ny independent, X^+ Brownian of rate 2 from 0, Y^+_n(x) = Y_n(x)−e^{−nx}Y_n(0). *(Case check)* 𝔪 = (2/γ)log|z−U|−((w+2)/γ)log|z−V| on ℍ, and the 𝔻-mean (6.3 of the text) transported by a Möbius map, satisfy the hypothesis with d = w/γ−γ/2. *Proof.* U* := F(S_+) ∪ its reflection ∪ the real arcs ∪ {V} is open, and ζ extends by reflection to a conformal bijection U*→𝔻. Write h−𝔪 = √2 even(G), G whole-plane. Markov: G = Z*+𝔥 on U*, Z* zero boundary on U*, independent of G−Z* ⊃ 𝒢. So H = G^++(harmonic, even, thus zero normal derivative)+μ on S_+. The harmonic part is dx+const+Σ_{n≥1}(b_n e^{−nx})cos ny, since at V everything but μ is smooth in ζ. Let x ↓ 0: the modes of G^+ vanish, those of H are continuous, so const = a₀(0), b_n = a_n(0). *Uses* F1, F2, O2. *4, 1300.*

### Complete components (P) = Theorem 6.3

**Setting (one structure `Exploration`).** (Ω,P), filtration 𝒢_t (t ≥ 0, not right continuous). (E1) D: continuous adapted, ≥ 0; *gaps* = components of {D > 0}; S₀ ≤ S₁ ≤ … finite 𝒢-stopping times, D(S_j) = 0, S_j → ∞ or D = 0 after some S_j. (E2) To each gap g: a distribution H^g on S and a continuous strictly increasing bijection u_g: g→ℝ; H^g is of the class of O2 (modes, growth), `LocGood`; area A^g locally finite to the left. (E3) For t in a gap g: H^g(·+u_g(t))|_{x<0} is 𝒢_t-measurable; u_g(t)−u_g(s), s<t in g, is 𝒢_t-measurable; all jointly measurable (progressive); completed gaps with end ≤ t, their fields modulo translation and their times are 𝒢_t-measurable. (E4) Σ_{g ⊂ [S₀,S_j]}A^g(S) < ∞ a.s. (E5) c ∈ (0,γ/2); for deterministic t, on {D_t > 0, t > S₀}: given 𝒢_t, H^g(·+u_g(t))|_{S_+} has the law a₀−cx+P_0+G^+ of O4, a_n = mode n at the cut.

**P1. Stopping times.** *Statement.* (E5) holds at every finite stopping time σ of the right-continuous completion 𝒢⁺ on {D_σ > 0, σ > S₀}, with a_n(σ) 𝒢⁺_σ-measurable. *Proof.* σ_n ↓ σ strictly later dyadic; characteristic functions of finitely many tests; continuity by O3; dominated convergence. For σ with value ∞ localize. *Uses* O3. *3, 600.*

**P2. Observation times.** *Statement.* For ε > 0 the successive times at which A^g({x<u_g(t)}) = ε in gaps with total area > ε, after S₀, are 𝒢⁺-stopping times, finitely many before S_j; {i-th one < S_j} is in 𝒢⁺ at that time. For r ∈ ℝ, from each: first time in the same gap with a₀ ≥ r, then "three units of u_g later, again": also stopping times (∞ if the gap ends before). *Uses* A8, A5 (area function continuous, strictly increasing). *3, 500.*

**P3. Uniform lower mass.** *Statement.* G^+ as in O4. For D₁ = 11 a.s. there is Z > 0: every ball B of radius s ≤ 1/8 with center in [1,2]×ℝ/2πℤ has A_{G^+}(reflected)(B) ≥ Zs^{11}. *Proof.* Text; E mass^{−1} ≤ Cσ^{−2−3k/2}; 11−4−3k/2 > 1. *Uses* A9, F2, O4. *3, 500.*

**P4. Harnack.** *Statement.* There is b₀ > 0 depending on γ only: for every harmonic u on a neighbourhood of [1,2]×ℝ/2πℤ with ∫u(3/2,y)dy = 0 and every measure μ with μ(B(z,s)) ≥ Zs^{11} (P3 balls): ∫e^{γu}dμ ≥ b₀Z. *Proof.* Text 135–149. Consequence: at a legal cut with a₀ ≥ r, P(area of (1,2)×(0,π) ≥ b e^{γr}|𝒢⁺) ≥ ½, b = b(γ,c). *Uses* Mathlib Analysis/Complex/Poisson.lean: `re_herglotzRieszKernel_le`, `le_re_herglotzRieszKernel` (the two Harnack bounds) and `DiffContOnCl.circleAverage_poissonKernel_smul`. *2, 350.*

**P5. Both ends.** *Statement.* A.s. in every gap a₀(x) → −∞ as x → ±∞, and for each r and j only finitely many gaps in [S₀,S_j] have sup a₀ ≥ r. *Proof.* Right end: P1 and drift −c. N_ε = number of trials (level r, area ε) in the block. E[1_{N≥n}2^{−ΣI_i}] ≤ (3/4)^n, so P(N_ε ≥ n) ≤ P(area ≥ nbe^{γr}/4)+(2^{1/4}·3/4)^n for all ε; Fatou. *Uses* P1, P2, P4. *4, 800.*

**P6. One attempt.** *Statement.* At a legal cut with m = a₀(0) < r: P(a₀ hits r to the right) = e^{−c(r−m)}. Conditionally on 𝒢⁺ and success there is a coupling of H recentered at the hit with a field H' of law Q_r (n_w given H ≥ r, first-hit chart) such that, D the distance to the hit, P(H ≠ H' on {x ≥ −ℓ}|𝒢⁺,D) ≤ e(A,D−ℓ), A = Σn^{−2}|a_n(0)|, e = 1 if D < ℓ+1, else 1∧C(e^{−2(D−ℓ)}+Ae^{−(D−ℓ)}). *Proof.* Radial: L2 (tilted path up to the hit, drift −c after). Lateral: at distance u ≥ 1 the modes are N(a_ne^{−nu},(2/n)(1−e^{−2nu})) against N(0,2/n), then the same transitions; total variation ≤ C(√n|a_n|e^{−nu}+e^{−2nu}), summed over n. *Uses* L2, O4, F3. *4, 900.*

**P7. The sequential identity.** *Statement.* Fix r, j and let N = number of gaps in [S₀,S_j] with sup a₀ ≥ r, M_1,…,M_N their fields recentered at the first hit of r. For bounded measurable Z₀ ∈ 𝒢_{S₀}, F, ψ and i ≥ 1: E[Z₀1_{N≥i}F(M_1..M_{i−1})ψ(M_i)] = Q_r(ψ)E[Z₀1_{N≥i}F(M_1..M_{i−1})]. By monotone convergence the same with all gaps after S₀ (N ≤ ∞). *Proof.* For ε > 0 use the first hit *after* the ε-observation, for observations starting below r. Error ≤ 2E Σ_{attempts}1{exactly i−1 earlier successes, success}e(A,D−ℓ): at most one term. As ε ↓ 0 the lists stabilize (P5), u_ε → −∞, D → ∞, A ≤ C₀(1+|u_ε|)³, so e → 0 boundedly. First tests on {|x| ≤ ℓ}, then monotone class. *Uses* P5, P6, O2. *4, 900.*

**P8. Completion (replaces the limit of couplings).** *Statement.* Let 𝒜 be the family of real components after S₀ with their order, and Π' a Poisson chain (C2) independent of everything (extension of Ω). 𝒜_n = list of the components with sup a₀ ≥ −n (finite or of type ℕ by P5), L'_n the lists of Π'. L̂_n := 𝒜_n if infinite, else 𝒜_n followed by L'_n. Then (L̂_n)_n has the law of 𝓛(Π) and is independent of 𝒢_{S₀}; Π̂ := Φ((L̂_n)_n) is a Poisson chain with intensity ds⊗n_w, independent of 𝒢_{S₀}. *Proof.* For fixed n: L̂_n is i.i.d. Q_{−n}, independent of 𝒢_{S₀}: test the i-th entry on {|𝒜_n| ≥ i} by P7 and on {|𝒜_n| < i} by the fresh list. Consistency: thinning L̂_{n+1} to H ≥ −n gives L̂_n, except if 𝒜_{n+1} is infinite and 𝒜_n finite; that has probability zero, because an i.i.d. Q_{−n−1} sequence has infinitely many entries with H ≥ −n. So the joint law of (L̂_1..L̂_n) is that of the thinnings of an i.i.d. sequence, as for Π. Apply Φ (C2(f)). *Uses* P7, C2. *3, 600.*

**P9. Theorem 6.3.** *Statement.* In the setting there are, on an extension, Π̂ Poisson with intensity ds⊗n_w, independent of 𝒢_{S₀}, and an order preserving bijection from the gaps after S₀ to {points of Π̂ with label < Λ} or {label ≤ Λ}, Λ ∈ [0,∞] random, taking each component field (modulo translation) to its mark. For each j the gaps in [S₀,S_j] correspond to labels < Λ_j or ≤ Λ_j with Λ_j < ∞. The function ℓ_t := sup{labels of gaps with end ≤ t} is continuous, constant = its label on the closure of each gap, and equals lim_{ε↓0}K_D^{−1}ε^{c/λ_D}#{gaps ended by t with D > ε}, locally uniformly, a.s. If Σ_g A^g = ∞ a.s., then Λ = ∞ and the ordered components are a thin wedge of weight w. *Proof.* Real components precede the appended ones in every list, so they are an initial segment. Λ_j < ∞ since 𝒜_0 restricted to the block is finite and the labels in L̂_0 are unbounded. Continuity: a jump of ℓ at t over (l₁,l₂) would force every gap with label in (l₁,l₂) to end exactly at t, but labels are dense and two gaps have different ends. Counts: C2(d), a discrepancy of at most one. Last: C2(b). *Uses* P8, C2. *3, 600.*

### Sum

| Group | Nodes | Lines |
|---|---:|---:|
| F | 4 | 2,800 |
| A (A1 counted as two) | 13 | 10,600 |
| L | 6 | 5,100 |
| B | 4 | 2,900 |
| C (with C0) | 4 | 3,000 |
| M | 5 | 2,050 |
| O | 4 | 3,450 |
| P | 9 | 5,750 |
| **Total** | **49** | **35,650** |

**Order.** F1 → F2, F3, F4 → A1 → A2, A3, A5 → A4, A6, A8, A9 → A10, A11, A12. L1 → L2, L3 → L4; with A6: L5, L6. B2 after L2; C0, C1, C2, C3 after B2, L5. M1, M2, M4 at any time after A4. O1 → O2 → O3, O4. P1, P2, P3, P4 → P5, P6 → P7 → P8 → P9. L, B1, B2, C0, M1, M2 and O1 do not wait for A1.

**From the text between the statements** (so that nothing used later is lost): weights and charts L4; insertions L6; clock B1; reversal at the last passage B4; bead measure, tails, chain C1, C2; disks and spheres C3; one-sided arcs M3; gauges M4; record of a chain M5; Campbell formula A12.

**Imaginary Geometry.** No node uses a theorem of IG I to IV. Background only: M2 (`InteractingSLE.exists_measurable_normalizedRiemannMap`), B1 (`InteractingSLE.Bessel.*`, dimension above one), F2 (`InteractingSLE.GFF.exists_markovMap`), and the type `IGBlueprint.Curve` in M4 and M5. B3 with δ ∈ (0,1] is outside the Bessel library (dimension 1+2c > 1); there 2.1 and 2.2 of the text are needed.

---

## 4. Words

Types follow the draft of the surfaces (owner the draft of the surfaces). Below: what Sections 3 to 6 add, in the form Lean should take.

**4.1 Definitions needed**

| Word | Definition | Remark |
|---|---|---|
| field on U | `Fld U`, σ-algebra generated by h ↦ (h,φ), φ ∈ C_c^∞(U) | a true distribution, never "modulo constants"; the latter is a *law* tested on ∫φ = 0 |
| free on U; pin | F1. Pin = a probability measure σ with (h,σ) = 0 | always name the pin |
| `LocGood` | countable cover, a.s. zero boundary (mixed) field + continuous function | the class for which 3.1 to 3.3 are stated |
| area, length | `qArea`, `qLen`: averaged rule of A1, value 0 if no limit | functions of the distribution, for every h; theorems only on good events |
| coordinate change | `chg γ V f h` = h∘f + Q log\|f'\| | direction: f maps the new chart into the old one |
| radial part, lateral part | X(x) = mean over the vertical section; Y = H−X | v = 2 on S, v = 1 on the cylinder |
| mode a_n | O2: `mode n H : ℝ → ℝ`, a_0 = X; coefficient of cos ny, not normalized | defined from the *open* strip by cutoffs, so that no boundary trace is needed |
| R^{v,d} | law of ‖√vW_t+dte₁‖, W in ℝ³ | replaces "conditioned to stay positive" |
| first-hit chart, last-zero chart | L4 | two *random fields*, one class modulo translation |
| n_{v,c} | maximum description (B2) | on paths modulo translation. Quotient: by the section "first maximum at 0", unique a.s. |
| bead, n_w | element of `Fld S` modulo real translation; measure of C1 | with the two ends named: opening −∞, closing +∞ |
| chain | countable totally ordered family of beads; thick wedge = one bead | only the order of labels counts |
| label | s > 0 in Π | not part of the surface; recovered by C2(d) |
| bank position, pinch | closure of the prefix sums on a bank; a point outside all bead intervals | the two banks are identified through the order (C2(c)) |
| W_w, w > 0 | w ≥ k/2: law of L4 with v = 2, d = (w−k/2)/γ; w < k/2: law of Π | at w = k/2 the thick form with d = 0 |
| gauge | an equivariant Borel choice of a representative (M4) | |
| `Exploration` | structure (E1)–(E5) | replaces "hypotheses (i), (ii)" |
| gap, block | component of {D > 0}; [S₀,S_j] | a gap is open in time |
| legal cut | 𝒢⁺-stopping time σ > S₀ with D_σ > 0 | replaces "legal observation" |
| Q_r | n_w(·\|H ≥ r) | not the number Q |

Equivalences to be used: strip fields modulo x ↦ x+x₀; half-plane fields modulo z ↦ az, a > 0, with Q log a; cone fields modulo z ↦ az, a ∈ ℂ∖0; disk fields modulo Möbius maps. A law "of the surface" is a measure on the quotient σ-algebra, that is on invariant Borel sets.

**4.2 Where the text changes a word silently**

1. **Chart**: a conformal map; a normalization of a surface; the choice of the origin of a translation. Use *map*, *gauge*, *origin*.
2. **Mark**: a marked point; a point of a Poisson process, which is a whole bead field. Use *marked point* and *mark*.
3. **The wedge**: once the first-hit chart, once the last-zero chart, once the class. Equal in law only modulo translation (L4(b)), and only for d > 0.
4. **Conditioned to stay positive**: at d > 0 a statement about Brownian motion, at d = 0 a limit. Use R^{v,d}.
5. **Direction of the strip**: in Section 4 the opening end is −∞. In the wedge, −∞ is the end of finite area and +∞ the infinite one. In parts of Section 8 the direction is reversed. Fix: finite or opening end at −∞, everywhere; reversal is C1(a).
6. **Left bank**: y = π, that is the negative ray (the draft of the surfaces); after the reversal z ↦ iπ−z the banks are exchanged too. After z ↦ x+i(π−y) only the banks.
7. **Free field**: with a pin, without a constant, or with a deterministic mean. Say which.
8. **Zero boundary, mixed**: "mixed" is free on the flat side, zero on the rest. "Free" on a half-disk never occurs without the artificial zero side.
9. **Ordinary, actual, real** component: in the proof of 6.3 the components of the exploration, against the appended ones. Use *real* and *appended*.
10. **Almost surely** for a σ-finite measure (n, n_w) means "outside a null set"; "law" is used there for a measure of infinite mass.
11. **Conditioned** on area or length: a kernel for every l (C3), not a class of kernels.
12. **Initial segment**: of the beads in their order, with or without its last element (P9).

**4.3 Letters with two meanings**

| Letter | Meanings |
|---|---|
| Q | 2/γ+γ/2; Q_r a law |
| m | maximum; mean function (𝔪); number of points; value at the cut |
| d | drift; dimension; exponent; differential |
| v | variance rate; value in the Harnack step |
| P_0 | perimeter of the disk at maximum 0; harmonic extension of the modes |
| S | strip; S₀ stopping time; S_b shift of a field |
| K | counterflow parameter; covariance kernel; K_D tail constant |
| C | component; constant |
| M | chaos measure; 1+\|x\|; list of marks |
| L | length; last zero; law |
| a | index 1−2w/k; mode a_n; scale factor |
| R | motion R^{v,d}; Robin function; recovery map |
| H | field on the strip; maximum of a bead |

In Lean: `gaugeQ γ`, `maxOf`, `drift`, `rate`, `perim0`, `harmExt`, `shift b`, `mode n`, `bessel3 v d`, `robin`, `recover`.
