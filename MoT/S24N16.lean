import MoT.S24N16C

/-!
# 24.N16: integration over the maximum
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal BoundedContinuousFunction Real Classical

namespace MoT.S24N16

open MoT.Sk24t

/-- **24.N16, integration over the maximum** (`36-disklimit.tex` 197-233), as a statement about measures only. `P` is mixed from the kernel `κ`
by the density `d e^{-dM}` of the maximum; `Z R` is what is observed at the scale `R`, `ℓ (Z R)` is `y/R`; given `M = b⁻¹ log R + m` it converges in law to
`V (s, D + m)`, `s` of law `ν`, `D` of law `ρ`; `y ≤ yin + yout` with moments of an order `q > d/b`. Then under `P( · | y > R)` `Z R` converges in law to `V`
under the infinite measure `ν ⊗ d e^{-dm} dm`, conditioned on `ℓ > 1`. -/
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
  have hV' : AEMeasurable V (ν.prod (maxInt 2 d)) := hV.mono_ac (Measure.AbsolutelyContinuous.rfl.prod (maxInt_ac d))
  rw [Measure.map_apply_of_aemeasurable hV' (measurableSet_eq_fun hℓ.measurable measurable_const)] at hnull
  have hm1 := measurableSet_lt (measurable_const (a := (1 : ℝ))) hℓ.measurable
  rw [Measure.map_apply_of_aemeasurable hV' hm1] at hpos hfin
  have key := core hb hd hq hV' hP hρ hZ hℓ hyi hyo hle hout hin hconv (measure_eq_zero_iff_ae_notMem.1 hnull) hfin
  have hC : 0 < (∫⁻ D, ENNReal.ofReal (Real.exp (d * D)) ∂ρ).toReal := by
    refine ENNReal.toReal_pos (fun h => ?_) hρ.ne
    rw [lintegral_eq_zero_iff (by fun_prop)] at h
    obtain ⟨D, hD⟩ := h.exists
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos (d * D))).ne' hD
  have hJ : 0 < ∫ p, cutg ℓ (1 : E →ᵇ ℝ) (V p) ∂ν.prod (maxInt 2 d) := by
    rw [int_one hV' hℓ]
    exact ENNReal.toReal_pos hpos.ne' hfin.ne
  refine ⟨?_, fun g => ?_⟩
  · filter_upwards [(key 1).eventually (lt_mem_nhds (mul_pos hC hJ))] with R h
    rw [int_one (hZ R) hℓ] at h
    exact (ENNReal.toReal_pos_iff.1 (pos_of_mul_pos_right h (Real.exp_pos _).le)).1
  · have h1 := (key g).div (key 1) (mul_pos hC hJ).ne'
    have h2 : ∫ e, g e ∂cond ((ν.prod (maxInt 2 d)).map V) {e | 1 < ℓ e} =
        (∫ p, cutg ℓ g (V p) ∂ν.prod (maxInt 2 d)) / ∫ p, cutg ℓ (1 : E →ᵇ ℝ) (V p) ∂ν.prod (maxInt 2 d) := by
      have h3 := int_cond (μ := (ν.prod (maxInt 2 d)).map V) (Y := id) aemeasurable_id hℓ g
      simp only [id] at h3
      rw [h3, integral_map hV' (measurable_cutg hℓ g).aestronglyMeasurable, integral_map hV' (measurable_cutg hℓ 1).aestronglyMeasurable]
    rw [h2]
    rw [mul_div_mul_left _ _ hC.ne'] at h1
    refine h1.congr fun R => ?_
    rw [int_cond (hZ R) hℓ g]
    exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

end MoT.S24N16
