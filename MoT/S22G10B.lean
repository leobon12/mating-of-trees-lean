import MoT.S22G10A

/-!
# Piece 22.G10, part B: the bound given the field, and the powers

* `cover`: a mark which depends on the field through countably many values may be put in a bound for the independent chord.
* `reach_le`: the bound of 22.G2 for all marks, `x ≥ c/2` included.
* `sum_pow`: the elementary inequality for the power of the grid mark.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint

namespace MoT.S22G10

open MoT.Sk22

/-- The bound for the chord, given the field. No measurability of the sets `T n` is needed. -/
theorem cover {Ω E S : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace S] {P : Measure Ω} {μ : Measure E}
    {ν : Measure S} {f : Ω → E} {X : Ω → S} (hf : AEMeasurable f P) (hfμ : P.map f = μ) (hX : AEMeasurable X P) (hXν : P.map X = ν)
    (hi : IndepFun f X P) {N : E → ℕ} (hN : AEMeasurable N μ) (T : ℕ → Set S) (g : ℕ → ℝ≥0∞) (hT : ∀ n, ν (T n) ≤ g n) :
    P {ω | X ω ∈ T (N (f ω))} ≤ ∫⁻ h, g (N h) ∂μ := by
  have hN' := hN.measurable_mk
  have hae : ∀ᵐ ω ∂P, N (f ω) = hN.mk N (f ω) := by
    have h1 : ∀ᵐ h ∂P.map f, N h = hN.mk N h := by rw [hfμ]; exact hN.ae_eq_mk
    exact ae_of_ae_map hf h1
  have hsub : P {ω | X ω ∈ T (N (f ω))} ≤ P (⋃ n, f ⁻¹' (hN.mk N ⁻¹' {n}) ∩ X ⁻¹' toMeasurable ν (T n)) := by
    refine measure_mono_ae ?_
    filter_upwards [hae] with ω h1 h2
    refine mem_iUnion.2 ⟨N (f ω), h1.symm, subset_toMeasurable _ _ h2⟩
  have hs : ∀ n, MeasurableSet (hN.mk N ⁻¹' {n}) := fun n => hN' (measurableSet_singleton n)
  calc P {ω | X ω ∈ T (N (f ω))} ≤ ∑' n, P (f ⁻¹' (hN.mk N ⁻¹' {n}) ∩ X ⁻¹' toMeasurable ν (T n)) :=
        hsub.trans (measure_iUnion_le _)
    _ ≤ ∑' n, g n * (μ.map (hN.mk N)) {n} := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        rw [hi.measure_inter_preimage_eq_mul _ _ (hs n) (measurableSet_toMeasurable _ _),
          ← Measure.map_apply_of_aemeasurable hf (hs n), hfμ,
          ← Measure.map_apply_of_aemeasurable hX (measurableSet_toMeasurable _ _), hXν, measure_toMeasurable,
          Measure.map_apply hN' (measurableSet_singleton n), mul_comm]
        exact mul_le_mul_left (hT n) _
    _ = ∫⁻ h, g (N h) ∂μ := by
        rw [← lintegral_countable', lintegral_map measurable_from_nat hN']
        refine lintegral_congr_ae ?_
        filter_upwards [hN.ae_eq_mk] with h h1
        rw [h1]

/-- The bound of 22.G2 for all marks: for `x ≥ c/2` it is trivial. -/
theorem reach_le {K : ℝ} (hK : 4 < K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {c : ℝ} (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ, 0 < x → stageLaw K .bare (Reach x c) ≤ ENNReal.ofReal (A * min 1 x ^ (α * (K / 2 - 2))) := by
  obtain ⟨C, hC, h⟩ := gap_law hK hα hα1
  have : IsProbabilityMeasure (stageLaw K .bare) :=
    (bare_bm (by linarith)).toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  set β := α * (K / 2 - 2) with hβ
  have hβ0 : 0 < β := mul_pos hα (by linarith)
  have hm : 0 < min 1 (c / 2) := lt_min one_pos (by positivity)
  have p1 : 0 < (2 / c) ^ β := Real.rpow_pos_of_pos (by positivity) _
  have p2 : 0 < (min 1 (c / 2) ^ β)⁻¹ := inv_pos.2 (Real.rpow_pos_of_pos hm _)
  refine ⟨C + C * (2 / c) ^ β + (min 1 (c / 2) ^ β)⁻¹, by positivity, fun x hx => ?_⟩
  have hm1 : 0 < min 1 x := lt_min one_pos hx
  have p3 : 0 < min 1 x ^ β := Real.rpow_pos_of_pos hm1 _
  rcases lt_or_ge (2 * x) c with hxc | hxc
  · refine (h x c hx hxc).trans (ENNReal.ofReal_le_ofReal ?_)
    rcases le_total 1 x with h1 | h1
    · rw [min_eq_left h1, Real.one_rpow, mul_one]
      have : (2 * x / c) ^ β ≤ 1 := Real.rpow_le_one (by positivity) ((div_le_one hc).2 hxc.le) hβ0.le
      have : C * (2 * x / c) ^ β ≤ C := mul_le_of_le_one_right hC.le this
      have : 0 < C * (2 / c) ^ β := by positivity
      linarith
    · rw [min_eq_right h1] at p3 ⊢
      rw [show 2 * x / c = 2 / c * x by ring, Real.mul_rpow (by positivity) hx.le, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) p3.le
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : min 1 (c / 2) ^ β ≤ min 1 x ^ β :=
      Real.rpow_le_rpow hm.le (min_le_min le_rfl (by linarith)) hβ0.le
    calc (1 : ℝ) = (min 1 (c / 2) ^ β)⁻¹ * min 1 (c / 2) ^ β := (inv_mul_cancel₀ (Real.rpow_pos_of_pos hm _).ne').symm
      _ ≤ (min 1 (c / 2) ^ β)⁻¹ * min 1 x ^ β := mul_le_mul_of_nonneg_left h1 p2.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by have : 0 < C * (2 / c) ^ β := by positivity
                                              linarith) p3.le

/-- The power of the grid mark `y ≤ max x₁ x₂ + η`. -/
theorem sum_pow {x₁ x₂ η y β : ℝ} (h1 : 0 ≤ x₁) (h2 : 0 ≤ x₂) (hη : 0 ≤ η) (hy0 : 0 ≤ y) (hy : y ≤ max x₁ x₂ + η) (hβ : 0 ≤ β) :
    min 1 y ^ β ≤ 3 ^ β * (min 1 x₁ ^ β + min 1 x₂ ^ β + η ^ β) := by
  have a1 : 0 ≤ min 1 x₁ := le_min zero_le_one h1
  have a2 : 0 ≤ min 1 x₂ := le_min zero_le_one h2
  set M := max (max (min 1 x₁) (min 1 x₂)) η with hM
  have hM0 : 0 ≤ M := hη.trans (le_max_right _ _)
  have h3 : min 1 y ≤ 3 * M := by
    have b1 : min 1 x₁ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have b2 : min 1 x₂ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    have b3 : η ≤ M := le_max_right _ _
    have b4 : min 1 y ≤ max (min 1 x₁) (min 1 x₂) + η := by
      rw [← min_max_distrib_left, min_def (1 : ℝ) (max x₁ x₂)]
      split_ifs
      · linarith [min_le_left 1 y]
      · exact (min_le_right 1 y).trans hy
    have b5 : max (min 1 x₁) (min 1 x₂) ≤ M := le_max_left _ _
    linarith
  have c1 : 0 ≤ min 1 x₁ ^ β := Real.rpow_nonneg a1 _
  have c2 : 0 ≤ min 1 x₂ ^ β := Real.rpow_nonneg a2 _
  have c3 : 0 ≤ η ^ β := Real.rpow_nonneg hη _
  have h4 : M ^ β ≤ min 1 x₁ ^ β + min 1 x₂ ^ β + η ^ β := by
    rcases max_choice (max (min 1 x₁) (min 1 x₂)) η with h | h
    · rcases max_choice (min 1 x₁) (min 1 x₂) with h' | h' <;> rw [hM, h, h'] <;> linarith
    · rw [hM, h]; linarith
  calc min 1 y ^ β ≤ (3 * M) ^ β := Real.rpow_le_rpow (le_min zero_le_one hy0) h3 hβ
    _ = 3 ^ β * M ^ β := Real.mul_rpow (by norm_num) hM0
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg (by norm_num) _)

end MoT.S22G10
