import MoT.Sk24tDef
import MoT.ZipCut

/-!
# Section 24, second part: the open pieces of 24.6

Text: `36-disklimit.tex`. Report: docs/reading/section-24.md (N12 to N16), with `v = 1` (part 2 of the report). `b = γ/2`, `d = Q - γ` (`dDr`),
`c = (k-2)/γ` (`cDr`), `λ_* = 2d/γ = 4/k - 1` (`lamS`), `2 < k < 4`. The tag is at `e`, the coordinate near it is `z = ζ - e`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal BoundedContinuousFunction Real Classical

namespace MoT.Sk24t

open MoT.Anc MoT.For

/-- **24.N12**, the sampling form of the tagged bead (`36-disklimit.tex` 23-48; report of Section 24 N12). (1) all negative moments of `x₀`; (2) the measure of `(G, W)`
is finite and not zero; (3) in the chart with the tag at `e` the tagged bead of 24.3 (`Sk24.tagBead`) is the field `modFld`:
`u = b⁻¹ log (W/x₀)`; (4) so `x = W`, `y = W y₀/x₀`, all finite and positive; (5) the chart does not change the lengths of the banks.
Suppliers: 24.N8 (`a = c`, `v = 1`), 4.L6, 22.G3. (24.N6b only says that `Sk24.tagBead` is the law in the sample.) -/
theorem n12 {γ : ℝ} (hγ : Zip.Range γ) :
    (∀ q : ℝ, 0 < q → ∫⁻ G, x0 γ G ^ (-q) ∂freeH < ⊤) ∧
    (0 < tagMod γ univ ∧ tagMod γ univ < ⊤) ∧
    (AEMeasurable (modFld γ) (tagMod γ) ∧ HasLawOn (Sk24.tagBead γ) (atTag γ 1) ((normalize (tagMod γ)).map (modFld γ))) ∧
    (∀ᵐ p ∂tagMod γ, 0 < p.2 ∧ 0 < x0 γ p.1 ∧ x0 γ p.1 < ⊤ ∧ 0 < y0 γ p.1 ∧ y0 γ p.1 < ⊤ ∧
      bankTotal γ (modFld γ p) .left = ENNReal.ofReal p.2 ∧
      bankTotal γ (modFld γ p) .right = ENNReal.ofReal p.2 * (y0 γ p.1 / x0 γ p.1)) ∧
    ∀ᵐ q ∂Sk24.tagBead γ, 0 < q.2 ∧ ∀ s, bankTotal γ (atTag γ 1 q) s = bankTotal γ q.1 s := by
  sorry

/-- **24.N13**, `eq:remote` (`36-disklimit.tex` 50-89; report of Section 24 N13): the length of the right bank off the image of `{|z| < 1}` has a finite moment of some
order `q ∈ (λ_*, 1)`. (`tagMod` is a finite measure, so the normalization does not matter.)
Suppliers: 24.N12, 3.A6, 22.G3. -/
theorem n13 {γ : ℝ} (hγ : Zip.Range γ) :
    ∃ q ∈ Ioo (lamS γ) 1, ∫⁻ p, qLen γ (modFld γ p) (Ioi 0 \ nearTag) ^ q ∂tagMod γ < ⊤ := by
  sorry

/-- **24.N14 (a), (c)** (`36-disklimit.tex` 91-120, 135-173; report of Section 24 N14). Row of group A, written here because N15 needs its exact form.
Near the tag the field is `D + u + B_τ - dτ + 𝒴 + ε`, `|z| = e^{-τ} < 1`, `ε(z) = -b log|1 + z/e|`. `D`, `B`, `𝒴` are Borel functions of the field, an
added constant `u` changes `D` only. `√2 B` has variance rate two; `B` is independent of `D`, `𝒴`, the field and the lengths outside the unit half-disk
about the tag, in particular of `x₀`. So `B` keeps its law and its independence under the bias. Last clause, for the limit on bands: on a larger space
`𝒴` is an exact stationary lateral field `𝒴'`, independent of ALL the other data, plus a continuous function which tends to `0` at the tag (new
starting values of the modes, the same innovations).
Suppliers: 24.N12, 3.F1, 3.F3, 3.A2, 3.A12, 3.A4. -/
theorem n14a {γ : ℝ} (hγ : Zip.Range γ) :
    ∃ (D : HField → ℝ) (B : HField → HalfPath) (Y : HField → Fld halfUnit), Measurable D ∧ Measurable B ∧ Measurable Y ∧
      let k := tagFld γ (cDr γ) 1
      let out := fun G : HField => (D (k G 0), x0 γ G, restrictField (win (points hWin \ Metric.closedBall (Real.exp 1 : ℂ) 1)) G,
        (qLen γ (k G 0)).restrict nearTagᶜ)
      (∀ᵐ G ∂freeH, ∀ u : ℝ, D (k G u) = D (k G 0) + u ∧ B (k G u) = B (k G 0) ∧ Y (k G u) = Y (k G 0)) ∧
      HasLawOn freeH (fun G => B (k G 0)) wiener ∧
      HasLawOn freeH (fun G => Y (k G 0)) ((gaussField hWin latH).map (restrictField halfUnit)) ∧
      IndepFun (fun G => B (k G 0)) (fun G => (Y (k G 0), out G)) freeH ∧
      (∀ s : ℝ, ∫⁻ G, ENNReal.ofReal (Real.exp (s * D (k G 0))) ∂freeH < ⊤) ∧
      (∀ᵐ G ∂freeH, nearFld γ (k G 0) =
        radField γ (fun r => D (k G 0) + √2 * B (k G 0) (-r).toNNReal + dDr γ * r) (Y (k G 0)) +
          regular halfUnit fun z => -(γ / 2 * Real.log ‖1 + (Real.exp (-1) : ℂ) * z‖)) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (G Y' : Ω → HField) (δ : Ω → ℂ → ℝ), IsProbabilityMeasure P ∧
        HasLawOn P G freeH ∧ HasLawOn P Y' (gaussField hWin latH) ∧
        IndepFun Y' (fun ω => (B (k (G ω) 0), out (G ω))) P ∧
        ∀ᵐ ω ∂P, ContinuousOn (δ ω) {z | 0 ≤ z.im ∧ z ≠ 0 ∧ ‖z‖ < 1} ∧ Tendsto (δ ω) (𝓝[{z | 0 ≤ z.im ∧ z ≠ 0}] 0) (𝓝 0) ∧
          Y (k (G ω) 0) = restrictField halfUnit (Y' ω) + regular halfUnit (δ ω) := by
  sorry

/-- **24.N14 (b)**, the decomposition at the maximum (`36-disklimit.tex` 121-134; report of Section 24 N14 (b), 4.L2, 4.L3). Row of group A. The path `√2 B_τ - d τ`, `τ ≥ 0`, is:
choose the maximum `m` with density `d e^{-dm}` on `m > 0`, and read from the maximum two independent `R^{2,d}`, the one back to `τ = 0` up to its last
visit to `m`. So in the coordinate `e^L z` the radial part is exactly `m + hat 2 d`, the radial part of the disk in the maximum chart.
Suppliers: 4.L1, 4.L2, 4.L3. -/
theorem n14b {d : ℝ} (hd : 0 < d) :
    HasLawOn ((expLaw d).prod twoSided) (pathMaxC d) (wiener.map fun w => Lev.toC fun τ => √2 * w τ - d * τ) ∧
    ∀ m : ℝ, 0 < m → ∀ᵐ b ∂twoSided, Continuous (pathMax d m b) ∧ 0 < lastTime (fun x => m + hat 2 d b x) 0 ∧
      pathMax d m b 0 = 0 ∧ ∀ τ : ℝ≥0, (τ : ℝ) ≠ lastTime (fun x => m + hat 2 d b x) 0 → pathMax d m b τ < m := by
  sorry

/-- **24.N15, first part**: the sample given the maximum (`36-disklimit.tex` 107-173; report of Section 24 N14 (b), (c)). The structure `AtMax` exists: decompose `B` at its
maximum `M` (24.N14 (b)), which is independent of everything else, also of the bias; for `S` the lateral field is the independent `𝒴'` of 24.N14 (a), for `S'`
it is the lateral field of `G` about the tag, both seen from the time of the maximum (stationarity). `J` is `x₀^{-λ_*}`, normalized.
Suppliers: 24.N12, 24.N14, 3.F3, 3.A2, 4.C1. -/
theorem n15a {γ : ℝ} (hγ : Zip.Range γ) :
    ∃ (H : HField → ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (Q₀ Q : Measure Ω) (J : Ω → ℝ≥0∞) (T : Ω × ℝ → HField × ℝ) (D : Ω → ℝ)
      (S S' : Ω × ℝ → TwoSided × HField) (δ : Ω → ℂ → ℝ) (farA farL : Ω → ℝ≥0∞), AtMax γ H Q₀ Q J T D S S' δ farA farL := by
  sorry

section AtMax

variable {γ : ℝ} {H : HField → ℝ} {Ω : Type} [MeasurableSpace Ω] {Q₀ Q : Measure Ω} {J : Ω → ℝ≥0∞} {T : Ω × ℝ → HField × ℝ} {D : Ω → ℝ}
  {S S' : Ω × ℝ → TwoSided × HField} {δ : Ω → ℂ → ℝ} {farA farL : Ω → ℝ≥0∞}

/-- **24.N15, second part**: the uniform moment (`36-disklimit.tex` 206-217; report of Section 24 N15). Given `M` the length near the tag, divided by `e^{bM}`, has bounded
moments of each order `q ∈ (λ_*, 1)`: for `S'` under `Q₀` the first moment of the bands decays (4.L5a), then Hölder with `J` and `e^{bD}`.
Suppliers: 3.A6, 3.A4, 4.L5a. -/
theorem n15b (hγ : Zip.Range γ) (h : AtMax γ H Q₀ Q J T D S S' δ farA farL) {q : ℝ} (hq : q ∈ Ioo (lamS γ) 1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᵐ M ∂expLaw (dDr γ),
      ∫⁻ ω, qLen γ (modFld γ (T (ω, M))) nearTag ^ q ∂Q ≤ C * ENNReal.ofReal (Real.exp (γ / 2 * q * M)) := by
  sorry

/-- **24.N15, third part**, no mass is lost (`36-disklimit.tex` 136-195; report of Section 24 N14 (c), N15). For `M = b⁻¹ log R + m`, `R → ∞`, area, length, `y/R` and the
opening mark in the chart `e^H (ζ - e)` converge in law on the compact half-plane, totals included, to those of the disk field with maximum `D + m`, its
sample independent of `D`. On bands by `near`, `small` and the rules of 3.1; the tails by `near'`, `stat`, `bias` and 4.L5a; the rest by `far`.
The samples are given for almost every `M` only; so this is asked along each sequence for almost every `m`, which is what 24.N16 needs.
Suppliers: 3.A2, 3.A4, 3.A6, 4.L5a. -/
theorem n15c (hγ : Zip.Range γ) (h : AtMax γ H Q₀ Q J T D S S' δ farA farL) (φ : ℕ → C(Sph, ℝ)) (Φ : Obs →ᵇ ℝ) (R : ℕ → ℝ)
    (hR : Tendsto R atTop atTop) :
    ∀ᵐ m : ℝ, Tendsto (fun n => ∫ ω, Φ (tagObs γ φ H (R n) (modFld γ (T (ω, (γ / 2)⁻¹ * Real.log (R n) + m)))) ∂Q) atTop
      (𝓝 (∫ x, ∫ s, Φ (diskObs γ φ (beadOf γ (dDr γ) 2 (s, x + m))) ∂fieldSample hWin latH ∂Q.map D)) := by
  sorry

end AtMax

/-- **24.N16, integration over the maximum** (`36-disklimit.tex` 197-233; report of Section 24 N16), as a statement about measures only. `P` is mixed from the kernel `κ`
by the density `d e^{-dM}` of the maximum; `Z R` is what is observed at the scale `R`, `ℓ (Z R)` is `y/R`; given `M = b⁻¹ log R + m` it converges in law to
`V (s, D + m)`, `s` of law `ν`, `D` of law `ρ`; `y ≤ yin + yout` with moments of an order `q > d/b`. Then under `P( · | y > R)` `Z R` converges in law to `V`
under the infinite measure `ν ⊗ d e^{-dm} dm`, conditioned on `ℓ > 1`.
Suppliers: none. -/
theorem n16_J1 {X E S : Type} [MeasurableSpace X] [MeasurableSpace S] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure X} [IsProbabilityMeasure P] {κ : Kernel ℝ X} [IsMarkovKernel κ] {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {ν : Measure S} [IsProbabilityMeasure ν] {V : S × ℝ → E} {b d q : ℝ} (hb : 0 < b) (hd : 0 < d) (hq : d < b * q)
    (hV : AEMeasurable V (ν.prod volume)) (hP : P = (expLaw d).bind κ) (hρ : ∫⁻ D, ENNReal.ofReal (Real.exp (d * D)) ∂ρ < ⊤)
    {Z : ℝ → X → E} (hZ : ∀ R, AEMeasurable (Z R) P) {ℓ : E → ℝ} (hℓ : Continuous ℓ)
    {yin yout : X → ℝ≥0∞} (hyi : AEMeasurable yin P) (hyo : AEMeasurable yout P)
    (hle : ∀ R : ℝ, 0 < R → ∀ᵐ x ∂P, ENNReal.ofReal (R * ℓ (Z R x)) ≤ yin x + yout x)
    (hout : ∫⁻ x, yout x ^ q ∂P < ⊤)
    (hin : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᵐ M ∂expLaw d, ∫⁻ x, yin x ^ q ∂κ M ≤ C * ENNReal.ofReal (Real.exp (b * q * M)))
    (hconv : ∀ (g : E →ᵇ ℝ) (R : ℕ → ℝ), Tendsto R atTop atTop → ∀ᵐ m : ℝ,
      Tendsto (fun n => ∫ x, g (Z (R n) x) ∂κ (b⁻¹ * Real.log (R n) + m)) atTop (𝓝 (∫ D, ∫ s, g (V (s, D + m)) ∂ν ∂ρ)))
    (hnull : ((ν.prod (maxInt 2 d)).map V) {e | ℓ e = 1} = 0) (hpos : 0 < ((ν.prod (maxInt 2 d)).map V) {e | 1 < ℓ e})
    (hfin : ((ν.prod (maxInt 2 d)).map V) {e | 1 < ℓ e} < ⊤) :
    (∀ᶠ R in atTop, 0 < P {x | 1 < ℓ (Z R x)}) ∧
    ∀ g : E →ᵇ ℝ, Tendsto (fun R => ∫ x, g (Z R x) ∂cond P {x | 1 < ℓ (Z R x)}) atTop
      (𝓝 (∫ e, g e ∂cond ((ν.prod (maxInt 2 d)).map V) {e | 1 < ℓ e})) := by
  sorry

end MoT.Sk24t
