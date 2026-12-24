import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N9_3_OneLaunch
import MoT.Pf.S02_B3c

/-!
# 32.L5, part D: the marginals of `c_p (a+d)^{-1-p} da dd`

Both are `(c_p/p) x^{-p} dx`, the jump measure `stableJumps (p-1)` of the subordinator with exponent `q^{p-1}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L5

open MoT.Lev MoT.Pf.S02_B3

variable {p : ℝ}

/-- The density `c_p (a+d)^{-1-p}`. -/
def dens (p a d : ℝ) : ℝ≥0∞ := ENNReal.ofReal (cStable p * (a + d) ^ (-1 - p))

theorem measurable_dens (p : ℝ) : Measurable fun q : ℝ × ℝ => dens p q.1 q.2 :=
  (((measurable_fst.add measurable_snd).pow_const _).const_mul _).ennreal_ofReal

theorem dens_comm (p a d : ℝ) : dens p a d = dens p d a := by rw [dens, dens, add_comm]

theorem cStable_div (hp : 1 < p) : cStable p / p = (p - 1) / Real.Gamma (1 - (p - 1)) := by
  have h : 1 - (p - 1) = 2 - p := by ring
  have h0 : p ≠ 0 := by linarith
  rw [h, cStable]
  field_simp

theorem dens_tail (hp : 1 < p ∧ p < 2) {a : ℝ} (ha : 0 < a) :
    ∫⁻ d in Ioi (0 : ℝ), dens p a d = ENNReal.ofReal ((p - 1) / Real.Gamma (1 - (p - 1)) * a ^ (-1 - (p - 1))) := by
  have hG : 0 < Real.Gamma (2 - p) := Real.Gamma_pos_of_pos (by linarith [hp.2])
  have hc : 0 ≤ cStable p := div_nonneg (mul_nonneg (by linarith) (by linarith)) hG.le
  let g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (cStable p * x ^ (-1 - p))
  have h1 : ∫⁻ d in Ioi (0 : ℝ), dens p a d = ∫⁻ x in Ioi a, g x := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_add_left_eq_self ((Ioi a).indicator g) a]
    refine lintegral_congr fun d => ?_
    by_cases h : 0 < d
    · rw [indicator_of_mem (show d ∈ Ioi (0 : ℝ) from h), indicator_of_mem (show a + d ∈ Ioi a from lt_add_of_pos_right a h)]
      rfl
    · rw [indicator_of_notMem (show d ∉ Ioi (0 : ℝ) from h),
        indicator_of_notMem (show a + d ∉ Ioi a from fun h' => h (pos_of_lt_add_right h'))]
  have hlt : -1 - p < -1 := by linarith
  have hi : IntegrableOn (fun x : ℝ => cStable p * x ^ (-1 - p)) (Ioi a) := (integrableOn_Ioi_rpow_of_lt hlt ha).const_mul _
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioi).2
    (.of_forall fun x hx => mul_nonneg hc (Real.rpow_nonneg (ha.trans hx).le _)))]
  congr 1
  rw [integral_const_mul, integral_Ioi_rpow_of_lt hlt ha, ← cStable_div hp.1, show -1 - p + 1 = -p by ring,
    show -1 - (p - 1) = -p by ring]
  have h0 : p ≠ 0 := by linarith
  field_simp

theorem marg_fst (hp : 1 < p ∧ p < 2) {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ a in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ), dens p a d * g a.toNNReal = ∫⁻ x, g x ∂stableJumps (p - 1) := by
  rw [lintegral_stableJumps _ hg]
  refine setLIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
  have hm : Measurable fun d => dens p a d := (measurable_dens p).comp measurable_prodMk_left
  show ∫⁻ d in Ioi (0 : ℝ), dens p a d * g a.toNNReal = _
  rw [lintegral_mul_const _ hm, dens_tail hp ha]

theorem marg_snd (hp : 1 < p ∧ p < 2) {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ a in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ), dens p a d * g d.toNNReal = ∫⁻ x, g x ∂stableJumps (p - 1) := by
  rw [← marg_fst hp hg, lintegral_lintegral_swap]
  · simp only [dens_comm p]
  · exact ((measurable_dens p).mul (hg.comp (measurable_real_toNNReal.comp measurable_snd))).aemeasurable

end MoT.S32L5
