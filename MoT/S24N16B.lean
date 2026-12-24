import MoT.S24N16A

/-!
# 24.N16, part B: the bounds toward `m = -∞` (Markov of an order `q > d/b`)

`L = b⁻¹ log R`, so `e^{bL} = R`. The inner length gives a bound `min 1 (C e^{bqm})`, integrable against `d e^{-dm} dm`; the outer length has mass `o(R^{-d/b})`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction Real

namespace MoT.S24N16

open MoT.Sk24t

/-- Markov of order `q`. -/
theorem markov {X : Type} [MeasurableSpace X] {μ : Measure X} {y : X → ℝ≥0∞} (hy : AEMeasurable y μ) {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    μ {x | ENNReal.ofReal r ≤ y x} ≤ (∫⁻ x, y x ^ q ∂μ) * ENNReal.ofReal (r ^ (-q)) := by
  have h1 : {x | ENNReal.ofReal r ≤ y x} = {x | ENNReal.ofReal (r ^ q) ≤ y x ^ q} := by
    ext x
    simp only [mem_ofPred_eq]
    rw [← ENNReal.ofReal_rpow_of_pos hr, ENNReal.rpow_le_rpow_iff hq]
  have h2 := meas_ge_le_lintegral_div (hy.pow_const q) (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hr q)).ne' ENNReal.ofReal_ne_top
  rw [h1]
  refine h2.trans_eq ?_
  rw [ENNReal.div_eq_inv_mul, mul_comm, Real.rpow_neg hr.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr q)]

theorem exp_log {b R : ℝ} (hR : 0 < R) (a : ℝ) : Real.exp (a * (b⁻¹ * Real.log R)) = R ^ (a / b) := by
  rw [Real.rpow_def_of_pos hR]
  congr 1
  ring

/-- The bound for the inner length. -/
def bd (b q : ℝ) (C : ℝ≥0∞) (m : ℝ) : ℝ≥0∞ := min 1 (C * ENNReal.ofReal (2 ^ q * Real.exp (b * q * m)))

theorem measurable_bd (b q : ℝ) (C : ℝ≥0∞) : Measurable (bd b q C) := by unfold bd; fun_prop

theorem inner_le {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {y : X → ℝ≥0∞} (hy : AEMeasurable y μ) {b q R m : ℝ}
    (hb : 0 < b) (hq : 0 < q) (hR : 0 < R) {C : ℝ≥0∞} (h : ∫⁻ x, y x ^ q ∂μ ≤ C * ENNReal.ofReal (Real.exp (b * q * (b⁻¹ * Real.log R + m)))) :
    μ {x | ENNReal.ofReal (R / 2) ≤ y x} ≤ bd b q C m := by
  refine le_min prob_le_one ((markov hy hq (half_pos hR)).trans ((mul_le_mul_left h _).trans_eq ?_))
  rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_add, Real.exp_add, exp_log hR, mul_div_cancel_left₀ q hb.ne',
    Real.rpow_neg (half_pos hR).le, Real.div_rpow hR.le two_pos.le]
  congr 2
  have := (Real.rpow_pos_of_pos hR q).ne'
  have := (Real.rpow_pos_of_pos two_pos q).ne'
  field_simp

theorem bd_fin {b d q : ℝ} (hd : 0 < d) (hq : d < b * q) {C : ℝ≥0∞} (hC : C < ⊤) : ∫⁻ m, bd b q C m ∂maxInt 2 d < ⊤ := by
  have hw : Measurable fun m : ℝ => ENNReal.ofReal (2 * d / 2 * Real.exp (-(2 * d / 2) * m)) := by fun_prop
  have h1 : ∫⁻ m in Ioi 0, bd b q C m ∂maxInt 2 d < ⊤ := by
    refine (lintegral_mono (g := fun _ => 1) fun m => min_le_left _ _).trans_lt ?_
    rw [setLIntegral_one, maxInt, withDensity_apply _ measurableSet_Ioi]
    exact ((integrableOn_exp_mul_Ioi (a := -(2 * d / 2)) (by linarith) 0).const_mul _).lintegral_lt_top
  have h2 : ∫⁻ m in Iic 0, bd b q C m ∂maxInt 2 d < ⊤ := by
    refine (lintegral_mono (g := fun m => C * ENNReal.ofReal (2 ^ q * Real.exp (b * q * m))) fun m => min_le_right _ _).trans_lt ?_
    rw [lintegral_const_mul _ (by fun_prop), maxInt, restrict_withDensity measurableSet_Iic, lintegral_withDensity_eq_lintegral_mul _ hw (by fun_prop)]
    refine ENNReal.mul_lt_top hC ?_
    have h3 : IntegrableOn (fun m => d * 2 ^ q * Real.exp ((b * q - d) * m)) (Iic 0) :=
      (integrableOn_exp_mul_Iic (by linarith) 0).const_mul _
    refine lt_of_le_of_lt (lintegral_mono fun m => ?_) h3.lintegral_lt_top
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [show (b * q - d) * m = -(2 * d / 2) * m + b * q * m by ring, Real.exp_add]
    ring
  rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ))), compl_Ioi]
  exact ENNReal.add_lt_top.2 ⟨h1, h2⟩

/-- `P(yout ≥ R/2)` is `o(R^{-d/b})`. -/
theorem outer_lim {X : Type} [MeasurableSpace X] {P : Measure X} {y : X → ℝ≥0∞} (hy : AEMeasurable y P) {b d q : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hq : d < b * q) (h : ∫⁻ x, y x ^ q ∂P < ⊤) :
    Tendsto (fun R => ENNReal.ofReal (Real.exp (d * (b⁻¹ * Real.log R))) * P {x | ENNReal.ofReal (R / 2) ≤ y x}) atTop (𝓝 0) := by
  have hq0 : 0 < q := pos_of_mul_pos_right (hd.trans hq) hb.le
  have e : 0 < q - d / b := by rw [sub_pos, div_lt_iff₀ hb]; linarith
  have h1 : Tendsto (fun R : ℝ => (∫⁻ x, y x ^ q ∂P) * ENNReal.ofReal (2 ^ q * R ^ (-(q - d / b)))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal ((tendsto_rpow_neg_atTop e).const_mul (2 ^ q))
    rw [mul_zero, ENNReal.ofReal_zero] at this
    simpa using ENNReal.Tendsto.const_mul this (Or.inr h.ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  refine (mul_le_mul_right (markov hy hq0 (half_pos hR)) _).trans_eq ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, exp_log hR]
  congr 2
  rw [Real.rpow_neg (half_pos hR).le, Real.div_rpow hR.le two_pos.le, neg_sub, Real.rpow_sub hR]
  have := (Real.rpow_pos_of_pos hR q).ne'
  have := (Real.rpow_pos_of_pos two_pos q).ne'
  field_simp

/-- If the sum is large, one of the two parts is. -/
theorem split_half {R t : ℝ} (hR : 0 < R) (ht : 1 < t) {u v : ℝ≥0∞} (h : ENNReal.ofReal (R * t) ≤ u + v) :
    ENNReal.ofReal (R / 2) ≤ u ∨ ENNReal.ofReal (R / 2) ≤ v := by
  by_contra! hc
  have h1 := ENNReal.add_lt_add hc.1 hc.2
  rw [← ENNReal.ofReal_add (half_pos hR).le (half_pos hR).le, add_halves] at h1
  exact absurd (h.trans_lt h1) (not_lt.2 (ENNReal.ofReal_le_ofReal (by nlinarith)))

/-! ## Conditioning on `ℓ > 1` -/

section Cond

variable {E : Type} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {ℓ : E → ℝ} {X : Type} [MeasurableSpace X] {μ : Measure X}
  {Y : X → E}

theorem null_set (hY : AEMeasurable Y μ) (hℓ : Continuous ℓ) : NullMeasurableSet {x | 1 < ℓ (Y x)} μ :=
  nullMeasurableSet_lt aemeasurable_const (hℓ.measurable.comp_aemeasurable hY)

theorem int_ind (hY : AEMeasurable Y μ) (hℓ : Continuous ℓ) (g : E → ℝ) : ∫ x, cutg ℓ g (Y x) ∂μ = ∫ x in {x | 1 < ℓ (Y x)}, g (Y x) ∂μ := by
  rw [← integral_indicator₀ (null_set hY hℓ)]
  rfl

theorem int_one (hY : AEMeasurable Y μ) (hℓ : Continuous ℓ) : ∫ x, cutg ℓ (1 : E →ᵇ ℝ) (Y x) ∂μ = μ.real {x | 1 < ℓ (Y x)} := by
  rw [int_ind hY hℓ]
  simp

theorem int_cond (hY : AEMeasurable Y μ) (hℓ : Continuous ℓ) (g : E → ℝ) :
    ∫ x, g (Y x) ∂cond μ {x | 1 < ℓ (Y x)} = (∫ x, cutg ℓ g (Y x) ∂μ) / ∫ x, cutg ℓ (1 : E →ᵇ ℝ) (Y x) ∂μ := by
  rw [int_one hY hℓ, int_ind hY hℓ, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, div_eq_inv_mul]
  rfl

theorem norm_int_cut [IsFiniteMeasure μ] (hY : AEMeasurable Y μ) (hℓ : Continuous ℓ) (g : E →ᵇ ℝ) :
    ‖∫ x, cutg ℓ g (Y x) ∂μ‖ ≤ ‖g‖ * μ.real {x | 1 < ℓ (Y x)} := by
  rw [← int_one hY hℓ, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (int_cutg hY hℓ g).norm ((int_cutg hY hℓ 1).const_mul _) fun x => ?_)
  exact cutg_le g (Y x)

end Cond

end MoT.S24N16
