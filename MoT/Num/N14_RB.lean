import MoT.Num.N14_Pin

/-! # The kernel pinned on the semicircle of radius `R`, and its change with `R` inside the half disc (for `N14_R`) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.S03F1
open QuantumZipper (foldedCircle)

namespace MoT.N14

theorem pot_kerC_foldedCircle {R : ℝ} (hR : 0 < R) (z : ℂ) :
    pot kerC (foldedCircle 0 R) z = pot kerC semi (z / R) - Real.log R := by
  have hm : Measurable fun w : ℂ => (R : ℂ) * w := measurable_const_mul _
  have hk : Measurable (kerC z) :=
    (Real.measurable_log.comp ((measurable_const.sub measurable_id).norm)).neg
  rw [foldedCircle_scale hR]
  unfold pot
  rw [integral_map hm.aemeasurable hk.aestronglyMeasurable, integral_congr_ae (kerC_scale hR z),
    integral_sub (int_semi _) (integrable_const _), integral_const]
  simp

theorem pot_kerH_foldedCircle {R : ℝ} (hR : 0 < R) (z : ℂ) :
    pot kerH (foldedCircle 0 R) z = -(2 * Real.posLog (‖z‖ / R)) - 2 * Real.log R := by
  have h1 := pot_kerH_semi (z / R)
  rw [pot_kerH int_semi, norm_div, Complex.norm_of_nonneg hR.le] at h1
  have hs : star z / (R : ℂ) = star (z / R) := by
    rw [star_div₀]
    congr 1
    exact (Complex.conj_ofReal R).symm
  rw [pot_kerH (isPin_foldedCircle hR).int, pot_kerC_foldedCircle hR, pot_kerC_foldedCircle hR, hs]
  linarith

theorem pinKer_foldedCircle {R : ℝ} (hR : 0 < R) (z w : ℂ) :
    pinKer kerH (foldedCircle 0 R) z w =
      kerH z w + 2 * (Real.posLog (‖z‖ / R) + Real.posLog (‖w‖ / R)) + 2 * Real.log R := by
  have hm : Measurable fun w : ℂ => (R : ℂ) * w := measurable_const_mul _
  have h0 : ∫ u, pot kerH (foldedCircle 0 R) u ∂foldedCircle 0 R = -(2 * Real.log R) := by
    have hae : ∀ᵐ u ∂foldedCircle 0 R, pot kerH (foldedCircle 0 R) u = -(2 * Real.log R) := by
      have hn : ∀ᵐ u ∂foldedCircle 0 R, ‖u‖ = R := by
        rw [foldedCircle_scale hR]
        refine (ae_map_iff hm.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)).2 ?_
        filter_upwards [semi_norm] with u hu
        rw [norm_mul, Complex.norm_of_nonneg hR.le, hu, mul_one]
      filter_upwards [hn] with u hu
      rw [pot_kerH_foldedCircle hR, hu, div_self hR.ne']
      simp
    have := (isPin_foldedCircle hR).prob
    rw [integral_congr_ae hae, integral_const]
    simp
  unfold pinKer
  rw [h0, pot_kerH_foldedCircle hR, pot_kerH_foldedCircle hR]
  ring

/-- Inside the half disc of radius `R` the two pins differ by the constant `2 log (R'/R)`. -/
theorem pinKer_foldedCircle_change {R R' : ℝ} (hR : 0 < R) (hRR' : R ≤ R') {z w : ℂ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    pinKer kerH (foldedCircle 0 R') z w = pinKer kerH (foldedCircle 0 R) z w + 2 * Real.log (R' / R) := by
  have hR' : 0 < R' := hR.trans_le hRR'
  have h0 : ∀ (S : ℝ), 0 < S → ∀ u : ℂ, ‖u‖ ≤ S → Real.posLog (‖u‖ / S) = 0 := by
    intro S hS u hu
    refine (Real.posLog_eq_zero_iff _).2 ?_
    rw [abs_of_nonneg (div_nonneg (norm_nonneg u) hS.le)]
    exact (div_le_one hS).2 hu
  rw [pinKer_foldedCircle hR', pinKer_foldedCircle hR, h0 R hR z hz, h0 R hR w hw, h0 R' hR' z (hz.trans hRR'),
    h0 R' hR' w (hw.trans hRR'), Real.log_div hR'.ne' hR.ne']
  ring

end MoT.N14
