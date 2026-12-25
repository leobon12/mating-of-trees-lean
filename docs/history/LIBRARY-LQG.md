# What the quantum zipper library and the other LQG libraries give

> **Working paper of 24 December 2026.** What the libraries had before this work; "missing" means missing then. It was written before the proofs. All 98 numbered statements are proved now: see [`SCOPE.md`](../SCOPE.md) and [`OPEN.md`](../../OPEN.md).

Made by group L, 24 December 2026.

*Reader's report, written in pieces. Part 1: words. Part 2: theorems 3.1 to 16.2, 24.4 to 24.6, 30.1.
Part 3: the 50 most useful theorems. Part 4: axioms and `sorry`.*

**In five lines.**
1. `QuantumZipper` (QZ) has Sheffield's zipper **without force points, on ℍ, for 0<κ<4**, wedge weights 2 and 4, with full proofs, and a large
   tool box under it (GMC on ℍ, Palm formulas, Weyl rule, reverse flow, removability of SLE_κ hulls).
2. The normalization of field, area, length, Q and wedge is **the same as in the text**. No conversion factor is needed anywhere.
3. **Not there at all:** thin wedges and beads, the critical wedge W=γ²/2, cones, disks, spheres, SLE_κ(ρ), radial or whole-plane flows
   with a field, stable processes, free fields on strip, cylinder and disk. So most of 7.2 to 16.2 has to be proved.
   But one hard step of that range **is** there: the zoom at a boundary point in total variation (11.1, see part 2).
4. `LQGMetric` has the whole-plane field as a random distribution (the type closest to the text). QZ has fields as functions
   `Measure ℂ → ℝ`. **The two types differ**; a bridge goes through the laws of pairings and circle averages.
5. What saves most work: the zoom theorem `D3Plus`, the reverse coupling (theorem 1.2), equality of lengths (theorem 1.3), the Palm formulas,
   the uniform ("good sample") forms of area and length, Williams' decomposition, Kahane's inequality with all moments.

Paths: QZ = `formalizations/quantum_zipper/QuantumZipper`, LM = `…/lqg_metric/LQGMetric`,
SCC = `…/supercritical_conformal_covariance/SupercriticalConformalCovariance`, LD = `…/lqg_dimension…/LQGDimension`.
QZ names are in `namespace QuantumZipper` (sub-namespace written), LM in `LQGMetric`. Text letters: k=γ², K=16/k, Q=2/γ+γ/2.
Search done with the declaration index and `rg` in those folders. "Missing" means: searched there and not found.

---

## 1. The words

### 1.1 Constants, sets, test functions (fit)

| Word | Name, file | Remark |
|---|---|---|
| Q | `Qc γ = 2/γ+γ/2`, Common/Basic.lean | same Q; no range built in, theorems ask 0<γ<2 |
| ℍ and its closure | `H`, `Hbar` ibid. | sets in ℂ |
| test functions | `TestFun U`, `TestFun0 U` (mass 0) ibid.; LM: `TestC`, `TestC0`, `TestOn U` | QZ: C_c^∞; LM uses Mathlib's `𝓓` |
| dyadic radii | `radius k = 2⁻¹^k`, `dyadicRound` | all regularisations use them |

### 1.2 Fields and their laws

| Word of the text | Name, file | Lean definition in words | Fit |
|---|---|---|---|
| field sample | `FieldSample := Measure ℂ → ℝ`, Field/Sample.lean | any function on measures; no linearity, no continuity | **bridge**: text uses distributions in H^{-3}_loc |
| distribution | `DistOn U`, `DistC`, LM Statement/Field.lean | Mathlib distributions, cylinder σ-algebra | **fits** as set; H^{-3} norm not there |
| circle / half-circle average | `foldedCircle z ε`, `avgReg x k z`, `radAvgReg x r`, QZ; `circleAvg h r z`, LM | QZ folds the circle into closed ℍ, so on ℝ it is the half-circle average of the text | fits |
| pairing by regularisation | `evalReg x μ`, `pairTest x φ` | limit of pairings with circle-smeared μ | fits, technical |
| zero boundary field on ℍ | `IsZeroBoundaryGFFH X P`, GFF/Defs.lean | Gaussian, covariance `greenH` = −log\|x−y\| + log\|x−ȳ\| | **fits** |
| zero boundary field on open U | `IsZeroBoundaryGFFOn U X P` ibid.; LM `IsZeroBoundaryGFF U h P` | covariance `dualCov` for (2π)⁻¹∫∇·∇ on C_c^∞(U) | **fits** (any U where the norm is finite) |
| free field on ℍ mod constants | `IsFreeGFFModConstH X P` ibid. | Gaussian on balanced pairs, covariance `neumannH` = −log\|x−y\|−log\|x−ȳ\|; linear a.s.; the constant may be random | **fits** |
| mixed field (free on S, zero else) | `IsMixedGFF D S X P` ibid. | covariance `dualCov D (mixedSpace D S)` | fits for D ⊂ ℍ; the strip pieces of 6.2 need the chart |
| whole-plane field mod constants | `IsWholePlaneGFF h P`, `IsNormalizedWPGFF` (h₁(0)=0), LM Statement/GFF.lean | Gaussian on mean-zero tests, covariance `logCov` = −log\|x−y\| | **fits** |
| free field on strip, cylinder, disk | none | | **missing**; strip = ℍ by exp, cylinder = plane by exp |
| radial part + lateral part | `lateralPart x`, `WedgeTK.radialProc`, LQG/WedgeProcess.lean, Proofs/GFF | half-circles about 0 in ℍ | fits for the strip (variance rate 2); the cylinder form (rate 1) has only the radial half: `isPreBrownianReal_circleAvg`, LM Field/CircleAvgBridge.lean:156 |
| law of a field | `fieldLaw`, `fieldLawMod0` (Field/Law.lean), `fieldLawFull U X P` (Field/CoordsFull.lean) | push-forward by countably or fully many pairings; `Full` adds circle averages | fits up to the change of type |
| total variation | `TV.tvDist μ ν : ℝ≥0∞`, QZ Proofs/Section5/TVLocal.lean:49 | sup over measurable sets of the absolute difference | **fits** as word (no factor 2; compare the text's convention) |
| field + function, + constant | `ofFun g`, `addConst x c`; LM `addFun`, `addConst` | | fits |

**Warning.** `Measure.map f P` for a map which is not a.e.-measurable is a Dirac mass in the Mathlib used here, not 0. All law statements of
QZ are fine because measurability is proved beside them; new law statements must prove it too.

### 1.3 Coordinate change

| Word | Name | Fit |
|---|---|---|
| h∘ψ + Q log\|ψ′\| | `coordChange x ψ Q`, Field/Sample.lean: `μ ↦ evalReg x (μ.map ψ) + Q·∫ log‖deriv ψ‖ dμ` | **same rule**. ψ acts on measures; with `Q = 0` it is plain composition. No condition on ψ inside the definition |
| the same for distributions | `confPullbackField Q hφ h : DistOn U`, SCC Frozen/ConfPullbackField.lean:23, `IsConformalBijection φ U V` | **same rule**, best fit with the text |
| z ↦ e^a z, z ↦ z+b | `rescale x Q a`, `translate x b` | fit |
| on part of the domain | `coordChangeOn`, Statements/CouplingFields.lean | fits |

### 1.4 Area and boundary length

| Word | Name, file | Lean definition | Normalization | Fit |
|---|---|---|---|---|
| area on ℍ | `qAreaMeasure γ x`, LQG/Measures.lean | chosen vague limit of `areaApprox` along radii 2^{-k}, zero measure if there is none | ε^{γ²/2}e^{γh_ε}dz | **same** constants |
| area on U | `qAreaMeasureOn γ x U`, LQG/Local.lean | the same, tested in U | same | fits for U ⊂ ℍ; for U in the plane only after checking the folded circle (it is folded over ℝ!) |
| length on ℝ | `qBoundaryMeasure γ x`, LQG/Measures.lean | same with half-circles | ε^{γ²/4}e^{(γ/2)h_ε}dx | **same** |
| length on I ⊂ ℝ | `qBoundaryMeasureOn γ x I` | | same | fits |
| length in all charts of a family at once | `SWCore.ae_transport_family` (free field), `G1Side.ae_wedge_transport_family` (wedge) | a.s. for every member ψ_q of a Lipschitz family with finitely many real parameters, uniform convergence | | **weaker than the text**: "all charts at once" (Sheffield–Wang in full) is not proved in the library |
| "x has area and length" | `HasBdryLimit`, `HasAreaLimit`, `IsLQGGood γ x`, Proofs/LQG/GoodSample.lean:56–68 | convergence for **all** radii a·2^{-k}, uniformly in a∈[1,2], and regular pairings | | **use this one**: it makes scaling and Weyl rule hold on one event |

Lengths on the two sides of a curve, on vertical edges of the strip, on circles: not defined; to be defined by the chart.

### 1.5 Quantum surfaces, wedges, cones

| Word | Name | Fit |
|---|---|---|
| quantum surface (class of (D,h,points)) | none. QZ uses the canonical representative `canonical γ x` (area 1 in the unit half-disk), LQG/Surfaces.lean, and `ConfigEq`, `canonicalDomainOn` | **missing** as quotient; canonical representative fits for ℍ with 0, ∞ |
| wedge, thick | `IsQuantumWedge γ α Y P`, LQG/Wedge.lean:20 | `α < Q`, weight W = γ²+2−γα. Radial process `IsWedgeProcess α Q A P`: √2·B with drift −(Q−α), other side read from the last zero. This is the text's **last-zero chart**, then rescaled to unit area. Fits for W>γ²/2. |
| wedge W=γ²/2 (α=Q) | none, excluded by `α < Q` | missing |
| thin wedge, bead n_w | none | missing |
| cone, disk, sphere | none | missing |
| special values | α=γ is W=2, α=γ−2/γ is W=4 | the only ones for which the zipper is proved |

### 1.6 Reverse flow, forward flow, welding

| Word | Name, file | Lean definition | Fit |
|---|---|---|---|
| reverse flow | `IsReverseSol W z T u`, `revMap W T z`, Loewner/Reverse.lean | u_t = z − W_t − ∫₀ᵗ 2/u_s ds, u_t∈ℍ | **exactly** the text's centered flow; any continuous W, so a drift from force points may be put in W |
| hull, boundary values | `revHull`, `revMapBdry`, `zeroMinus`, `zeroPlus` ibid. | ℍ minus the image; boundary limit; the two outermost preimages of the tip | fits |
| zipping homeomorphism | `weldingHom W T x` | least y≥0 with the same image as x | fits, for simple hulls |
| forward flow | `IsForwardSol`, `swallowTime`, `fwdHull`, `fwdMap`, `trace`, Loewner/Forward.lean | centered g_t − W_t | fits |
| welding by length | `weldHomR γ x s`, `IsWeldingDriver γ x t W'`, `weldDriver`, Zipper/Welding.lean; by length time: `IsLenWeldingDriver`, `lenWeldDriver` | the driver whose hull glues intervals of equal length | fits for ℍ, W=2+2 |
| drivers | `drive κ B`, `pathOf B`, SLE/Defs.lean: √κ·B | | fits |
| flow of a whole path | `sleTrace`, `sleHull`, `sleFwdMap`, `sleRevMap` | κ any, no force point | |

### 1.7 SLE_κ(ρ)

**Not in QZ, LM, LD, SCC and the others** (searched for `rho`, `force`, `Bessel`). It is in two other libraries, which the maps of the classical theorems and of Imaginary Geometry
treat: `InteractingSLE.IsIntegratedSLEEvolution`, `InteractingSLE.IsIntegratedSLEPath`
(`formalizations/interacting_sle/InteractingSLE/Frozen/Spec/`), chordal with force points, and the
IGBlueprint/IG4 words for whole-plane flow lines. Both are **forward** flows. A reverse SLE_κ(ρ), as in 7.1, 7.2, 8, 9, is nowhere.

---

## 2. The theorems

**A** = there and fits, **B** = there but needs a bridge, **C** = missing (with the part that is there).
Sizes of bridges are guesses, in lines of Lean: small < 500, middle 500–2500, large > 2500.

| Number | What it says | Class | In the library | What is left |
|---|---|---|---|---|
| 3.1 | area and length: diffuse, full support, mean, Weyl rule, all charts, moments | **B**, large | on ℍ, free field, 0<γ<2: everything except the last two | all charts at once; plane, strip, cylinder; Borel choice on distributions; full moment range |
| 3.2 | vertical sections, circles are null; negative moments | **B**, middle | circles about 0 in ℍ; all negative moments for a zero boundary field on a square | whole plane; bound C·r^{-D}; continuous additions |
| 3.3 | field recovered from area, all similarity charts | **C** | nothing | everything |
| 4.1 | last visit decomposition of drifted Brownian motion | **B**, middle | Williams' decomposition | text's form with P^{-d}; d=0; bridge of random duration |
| 6.1 | cosine modes of the field in a strip | **C** | radial part is Brownian; first mode only, in private form | modes, bounds, smooth decay |
| 6.2 | strip field given the past = polynomial part + mixed field | **B**, middle to large | half-disk Markov decomposition with independence | transport by exp; harmonic part as cosine series; the pin; geometric data |
| 6.3 | actual marks are a Poisson chain of beads | **C** | nothing | everything |
| 7.1 | chordal reverse coupling | no force: **B**, middle; with force ρ: **C** | theorem 1.2 for all κ>0, fixed T, with Markov property at fixed t | stopping times; force point |
| 7.2 | radial reverse coupling | **C** | nothing | everything |
| 8.1 | access to a component in the moving chart | **C** | nothing | everything |
| 8.2 | actual chordal components are an initial segment of the chain | **C** | nothing | everything |
| 9.1 | inward cut of a cone | **C** | nothing | everything |
| 10.1 | equal lengths on both sides of a finite slit, all t | **B**, small | theorem 1.3 | words; "for all t" |
| 11.1 | zoom at a root converges in total variation to a wedge | **B**, small to middle | `D3Plus` theorem, all α<Q | length instead of area as normalization; finitely many roots; absolute continuity |
| 11.2 | equal lengths for the slit with force, up to collision | **C** (ρ=0 is 10.1) | ρ=0 | change of measure to ρ, up to the collision |
| 11.3 | joint zoom at the two preimages | **C** | ρ=0 analogue inside the proof of theorem 1.8 | reuse of `D3Plus` twice, conditionally |
| 11.4 | terminal zoom: wedge w+2 with independent SLE_k(ρ;0) | **C** | ρ=0 analogue inside the proof of theorem 1.3 | force point |
| 11.5 | convergence of maps onto slit domains | **B**, middle | kernel theorem, uniformizers, continuity up to the boundary | uniform convergence of boundary values |
| 11.6 | first independent cut, w>k/2 | w=2: **A**; else **C** | theorem 1.8 is w=2 | all other w |
| 11.7 | SLE_k(ρ) → SLE_k(k/2−2) | **C** | nothing | everything |
| 11.8 | 11.6 at w=k/2 | **C** | nothing (α=Q excluded) | everything |
| 12.1 | local removability, area zero | **B/C**, large | removability of finite SLE_κ hulls, κ<4; one-point bound | forces, whole plane, local form |
| 12.2 | two configurations with the same chains agree | **C** | uniqueness of the zipper driver | matching through contacts |
| 13.1 | laws P_w, elementary cuts | **C** | W₂ cut out of W₄ only | rest |
| 13.2 | grid of rays in a cone | **C** | nothing | everything |
| 13.3 | cut of P_{a+b} | **C** | a=b=2 | rest |
| 13.4 | the cut is inverted by welding | **C** | a=b=2: uniqueness of drivers, zipper group | rest |
| 14.1–14.4 | contact clock on the real line, its mean, its Palm law | **C** | Palm formula for *length*; Weyl rule for *length* | everything about contacts |
| 15.1–15.3 | incoming arc; zooms of a thin sector | **C** | 15.3: the field part is 11.1 | rest |
| 15.4 | wedge W₁+W₂ cut and welded (DMS 1.2, 1.4) | **C**; W₁=W₂=2: **B** | theorem 1.8 | all other weights, beads, uniqueness of the field |
| 16.1 | the two lifted lengths on the cone cut | **C** | nothing | everything |
| 16.2 | cone cut and welded (DMS 1.5) | **C** | nothing | everything |
| 24.4 | bead with a third boundary point | **C** | boundary Palm formula on ℍ | beads, strip |
| 24.5 | two marks of a disk are independent samples | **C** | nothing | everything |
| 24.6 | tagged bead tends to the disk | **C** | nothing | everything |
| 30.1 | Palm formula in natural time | **C** | theorem 1.2, Palm formula, Kahane, one-point bound for κ<4 | clock and Palm law |

**Count.** A: only the case w=2 of 11.6. B: 3.1, 3.2, 4.1, 6.2, 7.1 without force, 10.1, 11.1, 11.5, part of 12.1, and 15.4 for W₁=W₂=2. All else C.

### Details, with the Lean statements

**3.1.** Existence and all offsets (`AreaOffsets.ae_isLQGGood`):
```lean
theorem ae_isLQGGood [IsProbabilityMeasure P] (hX : IsFreeGFFModConstH X P) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∀ᵐ ω ∂P, IsLQGGood γ (X ω)
```
Weyl rule (`GoodSample.qBoundaryMeasure_add_ofFun`, area: `qAreaMeasure_add_ofFun`). It holds for **every** good sample, so φ may depend on the sample, as the text asks:
```lean
theorem qBoundaryMeasure_add_ofFun {γ : ℝ} (hx : IsLQGGood γ x) {φ : ℂ → ℝ} (hφ : ContinuousOn φ Hbar) :
    qBoundaryMeasure γ (x + ofFun φ) = (qBoundaryMeasure γ x).withDensity fun t => ENNReal.ofReal (Real.exp (γ / 2 * φ t))
```
No atoms: `AtomlessUncond.ae_noAtoms_free'` (length). Full support: `Positivity.ae_forall_pos_qBoundaryMeasure_Ioo`, `PositivityArea.ae_forall_pos_qAreaMeasure`. Mean of length: `FirstMoment.integral_qBoundaryMeasure_free`.
*Charts.* `CoordChange.ae_isVagueLimitOnR_coordChange` (length) and `CoordChangeArea.ae_map_qAreaMeasureOn_coordChange` (area) have the quantifiers "for each ψ, a.s.". The text says "a.s., for all ψ". The library deliberately
stops at finite-parameter families (`SWCore.ae_transport_family`); `BdryClass`, `AreaClass` in SWCoreDefs.lean are the classes for a full proof. For the proof of the text it may be enough to condition on the chart when the chart is independent of the field;
when it is not, the family form must be used or the full theorem proved. Curves such as t ↦ `revMap W t` are covered.
*Moments.* Length, unit scale: `GMCMoments.innerMomentStmt_holds` for 1<q≤2, q<4/γ²; `FracMom.lintegral_qBoundaryMeasure_rpow_le` for 0<p≤1. That covers "length through q=1".
Area at the edge, 0<q<min(1,2/k): **not in this form**. `WedgeFinZero.lintegral_ball_rpow_le` has half-disks about 0 and small p' only (condition `1 < eA γ p`); interior: `AreaP3b.fracMoment_area_interior`, 0<p≤1.

**3.2.** `AreaCircles.ae_sphere_null` (circles about 0 in ℍ, i.e. vertical sections of the strip). Its hypothesis `AreaLogSingNoAtom X P γ` is `AreaLogSing.areaLogSingNoAtom` (Proofs/LQG/AreaNoAtom.lean:397). Negative moments:
```lean
theorem lintegral_qAreaMeasureOn_ball_rpow_lt_top_of_neg (hX : IsZeroBoundaryGFFOn openSquare X P) {γ p : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    {x : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hB : Metric.ball x ρ ⊆ openSquare) (hp : p < 0) :
    ∫⁻ ω, qAreaMeasureOn γ (X ω) openSquare (Metric.ball x ρ) ^ p ∂P < ⊤
```
Finite for each ball; the text wants C·r^{-D}, uniformly in the center. This follows by scaling from the uniform `DGMC.LogCorr.exists_uniform_neg_moment` (LM).

**4.1.** `Williams.williamsDriftDecomposition_holds : WilliamsDriftDecomposition` (definition: Proofs/LQG/WedgeTranslation.lean:29), for μ, σ, c > 0: the drifted path X = σb − μt, read backwards from its first visit T_c to −c and continued
by an independent path after its last zero, has the law of the path after its last zero. This is the first half of 4.1 for d>0 in another form: "R after its last zero" replaces "R conditioned to stay positive". Same consequence for wedges:
```lean
theorem wedge_translation_uncond (hA : IsWedgeProcess α Q A P) (hαQ : α < Q) {c : ℝ} (hc : 0 < c) :
    P.map (fun ω t => A (sInf {s | 0 ≤ s ∧ A s ω ≤ -c} + t) ω + c) = P.map (fun ω t => A t ω)
```
Missing: d=0 (Bessel 3), density of the last zero, Brownian bridge given the duration.

**6.2.** Four theorems for the half-disk about t of radius r (Proofs/GFF/K3): `K3.markov_decomposition` (X = local part + harmonic part + constant), `K3.covariance_markovZ` (local covariance `halfDiscGreen`: zero on the half-circle, free on the segment),
`K3.indep_markovZ_outside`, `K3.ae_harmonicOnNhd_harmH`. With z=e^{-x-iy} this is 6.2 without the extra mean. **Looks similar and is not the same:** the harmonic part is given as a Poisson integral, not as P₀ with coefficients a_n(0).

**7.1.** `theorem1_2_holds : theorem1_2`, for all κ>0, T>0, B independent of X:
```lean
fieldLawMod0 H (fun ω => ofFun (h0rev κ) + X ω) P =
  fieldLawMod0 H (fun ω => ofFun (hTrev κ (drive κ B ω) T) + coordChange (X ω) (revMap (drive κ B ω) T) 0) P
```
`h0rev κ z = (2/√κ) log‖z‖`. This is the last sentence of 7.1 at a fixed time (Q log|F′| sits inside `hTrev`). `B1Full.b1_full` adds the joint law with the remaining driver, and `B2.b2_markov` the independence of field and driver at fixed t<T; from these a stopping time
is reached by dyadic approximation. Proof by a generator on two-point functions (Proofs/Thm12), no Itô formula; with a force point the driver is no longer a Brownian motion and the generator has to be redone, or one passes to ρ by a Girsanov
density from `Proofs/Probability/Girsanov` before the collision.

**10.1.** `theorem1_3_proved : theorem1_3`, 0<κ<4, T>0, a.s. for all x₋<0<x₊:
```lean
revMapBdry (drive κ B ω) T xm = revMapBdry (drive κ B ω) T xp → revMapBdry (drive κ B ω) T xm ∈ insert 0 (revHull (drive κ B ω) T) →
  qBoundaryMeasure √κ (couplingFieldRev κ (drive κ B ω) T (X ω)) (Set.Icc xm 0) = qBoundaryMeasure √κ (couplingFieldRev …) (Set.Icc 0 xp)
```
All pairs at once at the final time T. a_t, b_t are such pairs, so "for all t≤T" is included. Left: identify a_t, b_t; the constant of the field cancels.

**11.1.** This is the largest gift. `D3Plus.d3PlusIRich_of_N2 D3Plus.d3PlusIN2RichStmt_holds : D3Plus.D3PlusIStmtRich` (checked by me). Definitions: Proofs/Zipper/D3PlusStmt.lean, LocRichD3.lean. In words: let 0<γ<2, α<Q, X free on ℍ, g a random correction, harmonic
near 0 with zero normal derivative on ℝ and determined by the field outside the half-disk and by independent data Ξ. Then the field X + α(−log|z|) + g + L/γ in the half-disk, in the canonical (area one) scale, converges as L→∞ to the α-wedge,
in total variation on every window, **even conditionally on everything outside the half-disk**:
```lean
∀ R : ℕ, ∀ η : ℝ≥0∞, 0 < η → ∀ᶠ L in atTop, ∀ Φ, Measurable[(condSigma Ξ X r).prod inferInstance] Φ → (∀ p, Φ p ≤ 1) →
  let lhs := ∫⁻ ω, Φ (ω, locFieldFull R (canonicalOn γ (zoomModel γ α L ρ₀ (X ω) (g ω)) (halfDisc r))) ∂P
  let rhs := ∫⁻ ω, ∫⁻ ω', Φ (ω, locFieldFull R (Y' ω')) ∂P' ∂P
  lhs ≤ rhs + η ∧ rhs ≤ lhs + η
```
α is the text's θ, L/γ its b. The conditional form gives finitely many roots by induction and absolutely continuous changes by approximation of the density. Differences: (1) scale fixed by **area** one in the half-disk, the text uses **length**; the scale is a function of the field,
but it reaches outside the window, so "the length scale lies in a window" needs an argument; (2) g harmonic, the text allows any absolutely continuous law; (3) `locFieldFull R` = circle averages and pairings in B_R.
Companions: `D3Plus.D3PlusIIStmtRich` (adding a bounded g changes nothing in the limit, with the scale), `D3Plus.d3PlusIII_holds` (the scale tends to 0), `ZoomRadial.abs_prob_zoomRadial_sub_le` (radial part alone, with an explicit error).

**11.3, 11.4.** The case ρ=0 is proved inside theorems 1.3 and 1.8, but in forms made for them: `E5.E5Stmt` (joint limit of field and driver to a wedge of weight 4 with independent SLE_κ; I found only theorems of the form "if …, then `E5StmtRich`", no closed one) and
`Thm18Asm.G2FixMixStmt` (two Palm points, asymptotic independence). Read them as models, do not plan to call them. `D3Plus` is the reusable layer.

**11.5.** `CA.Kernel.caratheodory_kernel_theorem` (kernel convergence implies locally uniform convergence of the maps from the disk), `KernelChord*.lean` (the same for chords), `CA.Uniformizer.riemannMappingCaratheodory` (existence of the normalized uniformizers of the sides of a simple chord).

**11.6 and 15.4.** `theorem1_8_proved : Paper18.theorem1_8PaperMO`. Hypotheses: `IsBrownianReal B P`, `IsQuantumWedge γ (γ - 2/γ) Y P` (W=4), independent. Conclusion: both sides are independent `IsQuantumWedge γ γ` (W=2), lengths along the curve agree and are positive and finite,
the length zipper preserves the law. So 11.6 for w=2 (allowed, since k/2<2). **Not in it:** that the outer rays keep their lengths; that the pieces determine the ambient surface as one measurable inverse; the uniqueness of the field in H^{-1/8}_loc.

**12.1.** `JS.ae_removable_doubledHull` with its three hypotheses filled by `RS.revMapHolder`, `CaraR.revMapCaratheodory`, `RS.rohdeSchrammSimple` (checked by me): for 0<κ<4, T>0 a.s. the finite hull with its mirror image is conformally removable. General criterion:
`JS.removable_of_shadow`. **Similar, not the same:** removable for homeomorphisms of ℂ holomorphic off the set; the text needs a *local* form, for maps on a patch and for curves which touch themselves or the boundary. One-point bound (gives area zero):
```lean
P {ω | Metric.infDist z (sleTrace κ B ω '' Set.Ici 0) < ε} ≤ ENNReal.ofReal (C * (ε / z.im) ^ (1 - κ / 8) * (z.im / ‖z‖) ^ (8 / κ - 1))
```
(`RS.sleOnePointBound`, 0<κ<4, 0<ε≤Im z).

**12.2, 13.4.** `Thm18Asm.isLenWeldingDriver_unique_of_good`: two drivers which weld the same length ℓ agree, if one hull is removable. The idea is that of 12.2; contacts do not occur in it.

**24.4, 14.4, 30.1.** The text's Palm formula (its eq. (camp)) is there for ordinary measures: `PalmArea.palm_formula_area_free`, `PalmFree.palm_formula_free`, `PalmNorm.palm_formula_norm` (any admissible normalization, best fit), `PalmNorm.palm_formula_norm_local`:
```lean
∫⁻ ω, ∫⁻ x, ofReal (w x) * φ (fun j => normAt ϖ (ofFun h + X ω) (μ j)) x ∂(qBoundaryMeasure γ (normAt ϖ (ofFun h + X ω))) ∂P
  = ∫⁻ x, ofReal (w x * rhoNorm γ h ϖ x) * ∫⁻ ω, φ (fun j => normAt ϖ (ofFun (shiftFun γ h ϖ x) + X ω) (μ j)) x ∂P
```
For a contact clock or a natural time m_H (exponent c instead of γ/2) nothing is there; the proofs in PalmFree.lean use the Gaussian shift `CameronMartin.integral_mul_tiltDensity`, which is general.

### Looks similar and is not the same

1. `theorem1_6` (zoom at a typical boundary point) gives convergence of **area measures in law**, only α=γ. The strong form is `D3Plus`, not theorem 1.6.
2. `theorem1_7` moves a wedge of weight 2 along its own length. It is no statement about beads or other weights.
3. `qAreaMeasureOn γ x U` uses circles folded over ℝ. For U meeting the lower half-plane it is *not* the area of a plane field. LQGMetric avoids this by using a square in ℍ.
4. `IsFreeGFFModConstH` says nothing about samples as distributions; pathwise statements go through `IsRegularSample` or `IsLQGGood`.
5. `weldingHom` and `weldHomR` weld ℝ₋ to ℝ₊ at one root; no welding of chains of beads, no quotient surfaces.
6. "cylinder" and "strip" in the libraries mean cylinder σ-algebras and strips in proofs, never a field on a cylinder.

---

## 3. The 50 most useful theorems

Names 1–41: prefix `QuantumZipper.`, path below `quantum_zipper/QuantumZipper/Proofs/`. 42–48: prefix `LQGMetric.`, path below `lqg_metric/LQGMetric/`. 49–50: prefix `SupercriticalConformalCovariance.`, path below its folder.

| | Name | Where | For |
|---|---|---|---|
| | **Zoom, wedges** | | |
| 1 | `D3Plus.d3PlusIN2RichStmt_holds` | Zipper/HeadlineWire2.lean:111 | 11.1, 15.3 (use with 2) |
| 2 | `D3Plus.d3PlusIRich_of_N2` | Zipper/D3PlusIRich.lean:189 | 11.1: gives `D3PlusIStmtRich` |
| 3 | `D3Plus.d3PlusIIRich_of_tWin` | Zipper/T13Hard3Heart.lean:229 | bounded change of the field (with `lsccTWinInd_of_hitPath hitPathIndStmt_holds`, `hitLevSpreadStmt_holds`) |
| 4 | `D3Plus.d3PlusIII_holds` | Zipper/D3PlusIII.lean:289 | the scale of the zoom tends to 0 |
| 5 | `ZoomRadial.abs_prob_zoomRadial_sub_le` | LQG/ZoomRadialEnd.lean:259 | radial part of the zoom, with error |
| 6 | `Williams.williamsDriftDecomposition_holds` | Probability/Williams/W6Main.lean:177 | 4.1 |
| 7 | `Williams.wedge_translation_uncond` | Probability/Williams/W6Main.lean:182 | adding a constant to a wedge |
| 8 | `LogSingGood.logSingGoodAS_holds` | LQG/LogSingGood.lean:190 | field with −α log\|z\|, α<Q, has area and length |
| 9 | `WedgeInf.wedgeInfiniteTotal` | LQG/WedgeInfTotal.lean:161 | infinite area of the wedge |
| 10 | `Wire2.ae_hasAreaProfile_wedgeField` | Wire2b.lean:38 | area of half-disks of the wedge: finite, continuous, increasing |
| 11 | `WedgeBdry.ae_atomless_pos_of_isQuantumWedge` | LQG/WedgeBoundary.lean:114 | length of the wedge; hypothesis `href` (measurability, positive scale) to be supplied |
| | **Coupling, zipper** | | |
| 12 | `theorem1_2_holds` | Thm12/Main.lean:14 | 7.1, 30.1 |
| 13 | `B1Full.b1_full` | Zipper/B1Full.lean:328 | 7.1 with the remaining driver |
| 14 | `B2.b2_markov` | Zipper/B2Markov.lean:166 | 7.1 at stopping times |
| 15 | `theorem1_3_proved` | Zipper/FieldLawler4Final.lean:35 | 10.1, 11.2 |
| 16 | `theorem1_7_proved` | Section5/Prop1617Proved.lean:19 | wedge W=2 moved along its length |
| 17 | `theorem1_8_proved` | MainResults18.lean:18 | 11.6 and 15.4 for 2+2 |
| 18 | `RevCouplingReg.revCouplingBoundaryMeasureRegular` | LQG/RevCouplingReg.lean:116 | length of the zipped field exists |
| | **Area and length** | | |
| 19 | `AreaOffsets.ae_isLQGGood` | LQG/AreaOffsets.lean:514 | 3.1 |
| 20 | `IndepParams.ae_isLQGGood_add_ofFun` | LQG/IndepParams.lean:44 | 3.1, random additions |
| 21 | `GoodSample.qBoundaryMeasure_add_ofFun` | LQG/GoodSample.lean:606 | Weyl rule, length |
| 22 | `GoodSample.qAreaMeasure_add_ofFun` | LQG/GoodSample.lean:614 | Weyl rule, area |
| 23 | `SWCore.ae_transport_family` | Zipper/SWCoreB7bFamAS.lean:36 | charts depending on parameters, length |
| 24 | `CoordChangeArea.ae_map_qAreaMeasureOn_coordChange` | LQG/CoordChangeAreaPull.lean:85 | change of chart, area |
| 25 | `AtomlessUncond.ae_noAtoms_free'` | LQG/AtomlessUncond.lean:29 | length without atoms |
| 26 | `AtomlessUncond.ae_gamma0_logSingularity` | LQG/AtomlessUncond.lean:59 | field with (2/γ)log\|z\|: length is \|t\|·ν |
| 27 | `Positivity.ae_forall_pos_qBoundaryMeasure_Ioo` | LQG/Positivity.lean:473 | full support, length |
| 28 | `PositivityArea.ae_forall_pos_qAreaMeasure` | LQG/PositivityArea.lean:473 | full support, area |
| 29 | `AreaCircles.ae_sphere_null` | LQG/AreaCircles.lean:607 | 3.2 |
| 30 | `GMCMoments.innerMomentStmt_holds` | GMC/InnerMomentPalm.lean:247 | moments of length above 1 |
| 31 | `PalmNorm.palm_formula_norm` | LQG/PalmNorm.lean:386 | Palm formula, length: 24.4, 30.1 |
| 32 | `PalmArea.palm_formula_area_free` | LQG/PalmArea.lean:1196 | Palm formula, area |
| | **Gaussian fields** | | |
| 33 | `K3.markov_decomposition` | GFF/K3/HalfDiscMarkov.lean:1124 | 6.2 |
| 34 | `K3.indep_markovZ_outside` | GFF/K3/HalfDiscMarkov.lean:1222 | 6.2 |
| 35 | `LateralGerm.isTrivialSigma_lateralGerm` | GFF/LateralGerm.lean:1399 | independence at a root |
| 36 | `CameronMartin.abs_measureReal_shift_sub_le` | Probability/CameronMartin.lean:366 | total variation of a shift |
| | **Curves, maps** | | |
| 37 | `JS.ae_removable_doubledHull` | Thm14/OptB.lean:37 | 12.1 without forces |
| 38 | `RS.sleOnePointBound` | RS/OnePointFinal.lean:225 | 12.1, 30.1 |
| 39 | `RS.rohdeSchrammTraceGen_of_lt_eight` | RS/TraceGen.lean:65 | the trace exists, κ<8 |
| 40 | `CA.Kernel.caratheodory_kernel_theorem` | Complex/KernelTheorem.lean:186 | 11.5 |
| 41 | `CA.Uniformizer.riemannMappingCaratheodory` | Complex/UniformizerRight.lean:142 | 11.5, charts of the two sides |
| | **Whole plane, moments** | | |
| 42 | `GFFExist.exists_wholePlaneGFF` | Field/ExistGFF.lean:57 | cone fields, 7.2 |
| 43 | `CircleAvg.isPreBrownianReal_circleAvg` | Field/CircleAvgBridge.lean:156 | radial part of cones |
| 44 | `MarkovAsm.lmLem2_1AE_bdd` | Field/MarkovAsm.lean:114 | whole-plane Markov decomposition as distributions, for bounded open sets not meeting the unit circle (`markov_decomp_ae` in the same file is the general form, but asks for a measurable version) |
| 45 | `Kahane.kahane_rpow_le_add_const` | Gaussian/Kahane2Const.lean:215 | moments of any log-correlated field |
| 46 | `DGMC.LogCorr.exists_uniform_neg_moment` | Dimension/GMCMomentNeg2All.lean:41 | 3.2 |
| 47 | `DGMC.LogCorr.exists_uniform_moment` | Dimension/GMCMomentPos2Main.lean:225 | 3.1, moments 1<q<4/γ² in the interior |
| 48 | `lintegral_qAreaMeasureOn_ball_rpow_lt_top_of_neg` | Dimension/GMCMomentNeg3Fin.lean:112 | 3.2 |
| 49 | `TV.tvDist_localPairLaw_addFun_le` | TV/LocalTV.lean:34 | total variation of a shift, whole plane |
| 50 | `GM24.tendsto_tvDist_gm24` | GM24/Main.lean:64 | zoom under a conformal map in the plane, in total variation (long list of hypotheses) |

Useful tools beside the list: `TV.tvDist_map_le`, `TV.tvDist_bind_le` (Section5/TVLocal.lean), `exists_freeGFF`, `K3.exists_mixedGFF`, `K3.exists_zeroGFFOn`, `Thm18Asm.isLenWeldingDriver_unique_of_good`, `JS.removable_of_shadow`,
`GoodTransforms.qAreaMeasure_rescale`, `painleveRealLine`, `Williams.strongMarkov_hit`, `CoordChange.ae_isVagueLimitOnR_coordChange`, and in SCC `ZBConformal.isZeroBoundaryGFF_distPullback` (the zero boundary field is conformally invariant, as distributions).

---

## 4. Is it free of `sorry` and of assumed theorems?

**Yes, for everything recommended here.**

- **Axioms, run by me** (a test file, with `lean/tools/check`): for all 50 theorems, and for four composed forms, exactly `propext`, `Classical.choice`, `Quot.sound`. The composed forms are: `D3PlusIStmtRich`, `D3PlusIIStmtRich`, removability for all κ<4, circles null, each without remaining hypotheses.
- **`sorry`**: a text search over the sources of `QuantumZipper`, `LQGMetric`, `LQGDimension`, `SupercriticalConformalCovariance` and `supercritical_lqg_uniqueness` found no `sorry`, `admit`, `native_decide` in a proof, and no `axiom` declaration.
- **Main theorems.** The README of `quantum_zipper` also reports a clean rebuild and a replay by a second checker; I did not repeat these.
- **Theorems with open-looking hypotheses.** The library writes steps as `def XStmt : Prop` and later proves `XStmt_holds`. A theorem named `…_of_…` still **needs** those hypotheses, and its axiom list looks clean all the same. So: always feed in the `_holds` theorems.
  For numbers 2, 3, 29 and 37 I did this in Lean, and it closes. Number 5 takes number 6 as an input. Number 11 keeps its hypothesis `href`, number 50 a list of hypotheses about the data. I printed the full statements of all 50 and searched them for such names: the other entries ask only for conditions on parameters and data.
- **`Blueprint/`** holds statements from the literature. Those used above are proved (`RS.…`, `CaraR.…`, `CA.Uniformizer.…`). `JonesSmirnovRemovable` and `RohdeSchrammHolder` are **not** proved there; do not use theorems which assume them.
- **Together with our own library:** `IGBlueprint.Imports`, `QuantumZipper`, `LQGMetric` and two modules of SCC load in one file without a clash of names. `import SupercriticalConformalCovariance` alone does not bring in `TV` and `GM24`: import `SupercriticalConformalCovariance.TV.LocalTV`, `….GM24.Main`.
- **Universe.** Many statements of QZ take probability spaces in `Type` (not `Type*`). Our statements should do the same.

## 5. Advice for the definitions

1. Define fields as distributions (LM type) and give one bridge `DistOn → FieldSample` by circle averages; prove once that a distribution-valued free field gives `IsFreeGFFModConstH`. LM file `lqg_metric/QZ_REUSE.md` lists what then carries over.
2. Define the thick wedge so that it agrees with `IsQuantumWedge` for α=(k+2−W)/γ up to the choice of scale (length instead of area), otherwise `D3Plus` and theorem 1.8 cannot be used directly.
3. Keep `IsLQGGood` as the pathwise hypothesis on samples.
4. Write the total variation statements in the two-sided form of `D3PlusIStmt` (test functions Φ with values in [0,1], conditional on a σ-algebra), or with `TV.tvDist`.
