import MoT.S03F1I

/-!
# The semicircle of every positive radius is a pin of the half-plane
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.S03F1
open QuantumZipper (circleUnif foldedCircle foldH measurable_foldH)

namespace MoT.N14

theorem circleUnif_scale (R : ℝ) : circleUnif 0 R = circ.map (fun w => (R : ℂ) * w) := by
  have hm : Measurable fun w : ℂ => (R : ℂ) * w := measurable_const_mul _
  unfold circ circleUnif
  rw [Measure.map_smul, Measure.map_map hm (continuous_circleMap 0 1).measurable]
  congr 2
  funext θ
  simp [circleMap]
  all_goals exact hm.aemeasurable

theorem foldH_scale {R : ℝ} (hR : 0 < R) (w : ℂ) : foldH ((R : ℂ) * w) = (R : ℂ) * foldH w := by
  have h : 0 ≤ ((R : ℂ) * w).im ↔ 0 ≤ w.im := by
    rw [Complex.im_ofReal_mul]; exact mul_nonneg_iff_of_pos_left hR
  unfold foldH
  by_cases hw : 0 ≤ w.im
  · rw [if_pos hw, if_pos (h.2 hw)]
  · rw [if_neg hw, if_neg (mt h.1 hw), map_mul, Complex.conj_ofReal]

theorem foldedCircle_scale {R : ℝ} (hR : 0 < R) :
    foldedCircle 0 R = semi.map (fun w => (R : ℂ) * w) := by
  have hm : Measurable fun w : ℂ => (R : ℂ) * w := measurable_const_mul _
  unfold semi foldedCircle
  rw [circleUnif_scale R, Measure.map_map measurable_foldH hm, Measure.map_map hm measurable_foldH]
  unfold circ
  congr 1
  funext w
  exact foldH_scale hR w

theorem semi_ne (a : ℂ) : ∀ᵐ w ∂semi, w ≠ a := by
  refine (ae_map_iff measurable_foldH.aemeasurable (measurableSet_singleton a).compl).2 ?_
  filter_upwards [ae_ne a, ae_ne (star a)] with w h1 h2
  intro h
  rcases foldH_cases w with e | e
  · exact h1 (sub_eq_zero.2 (h.symm.trans e))
  · apply h2
    rw [sub_eq_zero, ← h, e, star_star]

theorem kerC_scale {R : ℝ} (hR : 0 < R) (z : ℂ) :
    (fun w => kerC z ((R : ℂ) * w)) =ᵐ[semi] fun w => kerC (z / R) w - Real.log R := by
  filter_upwards [semi_ne (z / R)] with w hw
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have h1 : z - (R : ℂ) * w = (R : ℂ) * (z / R - w) := by
    rw [mul_sub, mul_div_cancel₀ _ hR0]
  have h2 : ‖z / R - w‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hw))
  unfold kerC
  rw [h1, norm_mul, Complex.norm_of_nonneg hR.le, Real.log_mul hR.ne' h2]
  ring

theorem isPin_foldedCircle {R : ℝ} (hR : 0 < R) : IsPin hWin (foldedCircle 0 R) := by
  have hm : Measurable fun w : ℂ => (R : ℂ) * w := measurable_const_mul _
  have hk : ∀ z, Measurable (kerC z) := fun z =>
    (Real.measurable_log.comp ((measurable_const.sub measurable_id).norm)).neg
  have hint : ∀ z, Integrable (fun w => kerC z ((R : ℂ) * w)) semi := fun z =>
    ((int_semi (z / R)).sub (integrable_const (Real.log R))).congr (kerC_scale hR z).symm
  rw [foldedCircle_scale hR]
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ⟨R, ?_⟩, ?_, fun z => ?_, ?_⟩
  · refine (ae_map_iff hm.aemeasurable (measurableSet_le measurable_norm measurable_const)).2 ?_
    filter_upwards [semi_isPin.bdd.choose_spec, semi_norm] with w _ hw
    rw [norm_mul, Complex.norm_of_nonneg hR.le, hw, mul_one]
  · have hcl : closure (points hWin) = {w : ℂ | 0 ≤ w.im} := Complex.closure_setOfPred_lt_im 0
    refine (ae_map_iff hm.aemeasurable (hcl ▸ isClosed_closure.measurableSet)).2 ?_
    filter_upwards [semi_mem] with w hw
    rw [hcl] at hw ⊢
    show 0 ≤ ((R : ℂ) * w).im
    rw [Complex.im_ofReal_mul]
    exact mul_nonneg hR.le hw
  · exact (integrable_map_measure (hk z).aestronglyMeasurable hm.aemeasurable).2 (hint z)
  · have e : pot kerC (semi.map fun w => (R : ℂ) * w) = fun z => pot kerC semi (z / R) - Real.log R := by
      funext z
      unfold pot
      rw [integral_map hm.aemeasurable (hk z).aestronglyMeasurable, integral_congr_ae (kerC_scale hR z),
        integral_sub (int_semi _) (integrable_const _), integral_const]
      simp
    rw [e]
    exact (continuous_pot_semi.comp (continuous_id.div_const _)).sub continuous_const

end MoT.N14
