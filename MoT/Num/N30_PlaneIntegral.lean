import MoT.Num.N30_ScaleSums

/-!
# The integral over the half-plane which is left after the sum over the scales

`polyGauss_fin`: a product of powers of `Im w`, `|w|` and `1 ∨ |w|` with a Gaussian factor is integrable over the half-plane if the power of `Im w` is above `-1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.N30

open MoT.S03A5

/-- `y^a |w|^b (1 ∨ |w|)^c e^{-δ|w|²}`. -/
def polyGauss (a b c δ : ℝ) (w : ℂ) : ℝ≥0∞ := ex (a * Real.log w.im + b * Real.log ‖w‖ + c * Real.posLog ‖w‖ - δ * ‖w‖ ^ 2)

theorem polyGauss_fin {a b c δ : ℝ} (ha : -1 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hδ : 0 < δ) : ∫⁻ w in {w : ℂ | 0 < w.im}, polyGauss a b c δ w < ⊤ := by
  set D := (b + c + 2) ^ 2 / (4 * δ) with hD
  set f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (rh 1 x) with hf
  set g : ℝ → ℝ≥0∞ := (Ioi 0).indicator fun y => ENNReal.ofReal (Real.exp (-y) * y ^ (a + 1 - 1)) with hg
  have hfm : Measurable f := (rh_cont 1).measurable.ennreal_ofReal
  have hgm : Measurable g := (by fun_prop : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (-y) * y ^ (a + 1 - 1))).indicator measurableSet_Ioi
  have hf1 : ∫⁻ x, f x < ⊤ := (rh_int one_pos).lintegral_lt_top
  have hg1 : ∫⁻ y, g y < ⊤ := by
    rw [hg, lintegral_indicator measurableSet_Ioi]
    exact (Real.GammaIntegral_convergent (by linarith : 0 < a + 1)).setLIntegral_lt_top
  have h1 : ∀ w ∈ {w : ℂ | 0 < w.im}, polyGauss a b c δ w ≤ ex D * (f w.re * g w.im) := by
    intro w hw
    have hw : 0 < w.im := hw
    have hR := (le_abs_self _).trans (Complex.abs_im_le_norm w)
    have hR0 : 0 < ‖w‖ := hw.trans_le hR
    have hx := Complex.abs_re_le_norm w
    have p1 : Real.log ‖w‖ ≤ ‖w‖ := (Real.log_le_sub_one_of_pos hR0).trans (by linarith)
    have p2 : Real.posLog ‖w‖ ≤ ‖w‖ := by rw [Real.posLog_def]; exact max_le hR0.le p1
    rw [hg, indicator_of_mem (show w.im ∈ Ioi (0 : ℝ) from hw), hf]
    simp only
    have e1 : Real.exp (-w.im) * w.im ^ (a + 1 - 1) = Real.exp (-w.im + a * Real.log w.im) := by
      rw [Real.exp_add, Real.rpow_def_of_pos hw]; congr 2; ring
    rw [e1]
    show ex _ ≤ ex D * (ex _ * ex _)
    rw [← ex_add, ← ex_add]
    refine ex_mono ?_
    have h2 : (b + c + 2) * ‖w‖ ≤ D + δ * ‖w‖ ^ 2 := by
      have h3 : D + δ * ‖w‖ ^ 2 - (b + c + 2) * ‖w‖ = (b + c + 2 - 2 * δ * ‖w‖) ^ 2 / (4 * δ) := by rw [hD]; field_simp; ring
      have h4 : 0 ≤ (b + c + 2 - 2 * δ * ‖w‖) ^ 2 / (4 * δ) := by positivity
      linarith
    have h5 := mul_le_mul_of_nonneg_left p1 hb
    have h6 := mul_le_mul_of_nonneg_left p2 hc
    linarith
  have hS : MeasurableSet {w : ℂ | 0 < w.im} := measurableSet_lt measurable_const Complex.measurable_im
  refine (setLIntegral_mono' hS h1).trans_lt ?_
  refine (setLIntegral_le_lintegral _ _).trans_lt ?_
  have hm : Measurable fun p : ℝ × ℝ => ex D * (f p.1 * g p.2) := ((hfm.comp measurable_fst).mul (hgm.comp measurable_snd)).const_mul _
  have hm2 : Measurable fun p : ℝ × ℝ => f p.1 * g p.2 := (hfm.comp measurable_fst).mul (hgm.comp measurable_snd)
  have e : ∫⁻ w : ℂ, ex D * (f w.re * g w.im) = ∫⁻ p : ℝ × ℝ, ex D * (f p.1 * g p.2) :=
    Complex.volume_preserving_equiv_real_prod.lintegral_comp hm
  rw [e, lintegral_const_mul _ hm2, Measure.volume_eq_prod,
    lintegral_prod_mul hfm.aemeasurable hgm.aemeasurable]
  exact ENNReal.mul_lt_top (ex_ne_top _).lt_top (ENNReal.mul_lt_top hf1 hg1)

/-- Sums of integrals of functions without measurability. -/
theorem sum_int_le {ι α : Type*} [MeasurableSpace α] (μ : Measure α) (F : ι → α → ℝ≥0∞) : ∑' i, ∫⁻ x, F i x ∂μ ≤ ∫⁻ x, ∑' i, F i x ∂μ := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  refine le_trans ?_ (lintegral_mono fun x => ENNReal.sum_le_tsum s)
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

end MoT.N30
