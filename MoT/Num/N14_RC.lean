import Mathlib

/-! # The Gaussian factor which cancels the normalization `R ^ (-c²)` (for `N14_R`) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace MoT.N14

theorem lintegral_exp_gaussian (c : ℝ) (v : ℝ≥0) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (c * x)) ∂gaussianReal 0 v = ENNReal.ofReal (Real.exp (v * c ^ 2 / 2)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal c)
    (ae_of_all _ fun x => (Real.exp_pos _).le)]
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) c
  simp only [mgf, id_eq, zero_mul, zero_add] at h
  rw [h]

/-- With the variance `2 log (R'/R)` of the change of pin, the factor is `(R'/R) ^ (c²)`. -/
theorem norm_cancel {R R' c : ℝ} (hR : 0 < R) (hRR' : R ≤ R') :
    ENNReal.ofReal (R' ^ (-c ^ 2)) * ∫⁻ x, ENNReal.ofReal (Real.exp (c * x))
        ∂gaussianReal 0 (2 * Real.log (R' / R)).toNNReal = ENNReal.ofReal (R ^ (-c ^ 2)) := by
  have hR' : 0 < R' := hR.trans_le hRR'
  have hl : 0 ≤ Real.log (R' / R) := Real.log_nonneg ((one_le_div hR).2 hRR')
  rw [lintegral_exp_gaussian, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR'.le _),
    Real.coe_toNNReal _ (by positivity), Real.rpow_def_of_pos hR', Real.rpow_def_of_pos hR, ← Real.exp_add,
    Real.log_div hR'.ne' hR.ne']
  congr 2
  ring

end MoT.N14
