import MoT.Num.N30_Kahane

/-!
# A Gaussian walk with negative drift visits a neighbourhood of a point a bounded number of times

`renewal`: the sum over `n` of `E e^{-κ|a + X_n|}`, `X_n` a Gaussian walk with drift `-δ/2` and variance `δ` per step, is bounded uniformly in `a`. A bounded function
which goes down along the walk gives this.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.N30

open MoT.S03A5

variable {κ : ℝ}

/-- The window. -/
def rh (κ s : ℝ) : ℝ := Real.exp (-(κ * |s|))

theorem rh_cont (κ : ℝ) : Continuous (rh κ) := by unfold rh; fun_prop

theorem rh_pos (κ s : ℝ) : 0 < rh κ s := Real.exp_pos _

theorem rh_int (hκ : 0 < κ) : Integrable (rh κ) := by
  have h1 : IntegrableOn (rh κ) (Ioi 0) := by
    refine (exp_neg_integrableOn_Ioi 0 hκ).congr_fun (fun s hs => ?_) measurableSet_Ioi
    show Real.exp (-κ * s) = Real.exp (-(κ * |s|))
    rw [abs_of_pos hs, neg_mul]
  have h2 : IntegrableOn (rh κ) (Iic 0) := by
    have h3 := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).2
      ((integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 h1)
    have h4 : rh κ ∘ Neg.neg = rh κ := by funext s; show rh κ (-s) = rh κ s; unfold rh; rw [abs_neg]
    have h5 : (Neg.neg ⁻¹' Ici (0 : ℝ)) = Iic 0 := by ext s; simp
    rwa [h4, h5] at h3
  have h := h2.union h1
  rwa [Iic_union_Ioi, integrableOn_univ] at h

/-- The potential. -/
def Ph (κ z : ℝ) : ℝ := ∫ s in (0 : ℝ)..z, rh κ s

theorem Ph_abs (hκ : 0 < κ) (z : ℝ) : |Ph κ z| ≤ ∫ s, rh κ s := by
  refine (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := rh κ)).trans ?_
  have e : (fun s => ‖rh κ s‖) = rh κ := by funext s; exact Real.norm_of_nonneg (rh_pos κ s).le
  rw [e]
  exact setIntegral_le_integral (rh_int hκ) (ae_of_all _ fun s => (rh_pos κ s).le)

theorem Ph_cont (κ : ℝ) : Continuous (Ph κ) :=
  intervalIntegral.continuous_primitive (fun a b => (rh_cont κ).intervalIntegrable a b) 0

theorem Ph_step (hκ : 0 < κ) (hκ1 : κ ≤ 1) (z y : ℝ) :
    Ph κ (z + y) ≤ Ph κ z + rh κ z * (y + κ * (2 * (Real.exp (2 * y) + Real.exp (-2 * y)))) := by
  have hi : ∀ a b, IntervalIntegrable (rh κ) volume a b := fun a b => (rh_cont κ).intervalIntegrable a b
  have e1 : Ph κ (z + y) - Ph κ z = ∫ s in z..(z + y), rh κ s := intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)
  have e2 : (∫ s in z..(z + y), (rh κ s - rh κ z)) = (∫ s in z..(z + y), rh κ s) - y * rh κ z := by
    rw [intervalIntegral.integral_sub (hi _ _) intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hy0 := abs_nonneg y
  have h1 : ‖∫ s in z..(z + y), (rh κ s - rh κ z)‖ ≤ rh κ z * (κ * |y| * Real.exp |y|) * |z + y - z| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    have hs1 : |s - z| ≤ |y| := by
      have := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)
      rwa [add_sub_cancel_left] at this
    have a1 : |z| ≤ |s| + |y| := by
      have := abs_sub_abs_le_abs_sub z s; rw [abs_sub_comm] at this; linarith
    have a2 : |s| ≤ |z| + |y| := by have := abs_sub_abs_le_abs_sub s z; linarith
    set u := κ * |y| with hu
    have hu0 : 0 ≤ u := by positivity
    have huy : u ≤ |y| := by nlinarith
    have b1 : rh κ s ≤ rh κ z * Real.exp u := by
      unfold rh; rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_; rw [hu]; nlinarith
    have b2 : rh κ z * Real.exp (-u) ≤ rh κ s := by
      unfold rh; rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_; rw [hu]; nlinarith
    have hz := rh_pos κ z
    have c1 : Real.exp u - 1 ≤ u * Real.exp u := by
      have h3 := Real.add_one_le_exp (-u)
      have h4 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos u]
    have c2 : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
    have c3 : 1 ≤ Real.exp u := Real.one_le_exp hu0
    have c4 : Real.exp u ≤ Real.exp |y| := Real.exp_le_exp.2 huy
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have : u ≤ u * Real.exp |y| := le_mul_of_one_le_right hu0 (c3.trans c4)
      nlinarith
    · have : u * Real.exp u ≤ u * Real.exp |y| := mul_le_mul_of_nonneg_left c4 hu0
      nlinarith
  rw [e2, add_sub_cancel_left] at h1
  have h2 := (le_abs_self _).trans h1
  have h3 : |y| * |y| ≤ 2 * Real.exp |y| := by
    have := Real.quadratic_le_exp_of_nonneg hy0; nlinarith
  have h4 : Real.exp |y| * Real.exp |y| ≤ Real.exp (2 * y) + Real.exp (-2 * y) := by
    rw [← Real.exp_add]
    rcases abs_cases y with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · rw [← two_mul]; linarith [Real.exp_pos (-2 * y)]
    · rw [show -y + -y = -2 * y by ring]; linarith [Real.exp_pos (2 * y)]
  have h5 : |y| * |y| * Real.exp |y| ≤ 2 * (Real.exp (2 * y) + Real.exp (-2 * y)) := by
    nlinarith [Real.exp_pos |y|]
  have h6 : rh κ z * (κ * |y| * Real.exp |y|) * |y| ≤ rh κ z * (κ * (2 * (Real.exp (2 * y) + Real.exp (-2 * y)))) := by
    calc _ = rh κ z * (κ * (|y| * |y| * Real.exp |y|)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hκ.le) (rh_pos κ z).le
  nlinarith

/-- The step of the walk. -/
abbrev stepN (δ : ℝ≥0) : Measure ℝ := gaussianReal (-(δ / 2)) δ

theorem mean_exp (m : ℝ) (v : ℝ≥0) (t : ℝ) : ∫ y, Real.exp (t * y) ∂gaussianReal m v = Real.exp (m * t + v * t ^ 2 / 2) := by
  have := congrFun (mgf_id_gaussianReal (μ := m) (v := v)) t
  simpa [mgf] using this

/-- **The potential goes down.** -/
theorem drift {δ : ℝ≥0} (hδ : 0 < δ) {κ₀ : ℝ} (h0 : 0 < κ₀) : ∃ (κ c M : ℝ) (F : ℝ → ℝ), κ ≤ κ₀ ∧ 0 < c ∧ Continuous F ∧ (∀ z, 0 ≤ F z ∧ F z ≤ M) ∧
    ∀ z, ∫⁻ y, ENNReal.ofReal (F (z + y)) ∂stepN δ + ENNReal.ofReal (c * rh κ z) ≤ ENNReal.ofReal (F z) := by
  set S : ℝ := 2 * (Real.exp δ + Real.exp (3 * δ)) with hS
  have hS0 : 0 < S := by positivity
  have hδ' : (0 : ℝ) < δ := hδ
  set κ := min (min κ₀ 1) (δ / (4 * S)) with hκd
  have hκ : 0 < κ := lt_min (lt_min h0 one_pos) (by positivity)
  have hκ1 : κ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hκS : κ * S ≤ δ / 4 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (min κ₀ 1) (δ / (4 * S))) hS0.le
    refine this.trans_eq ?_
    field_simp
  set I := ∫ s, rh κ s
  have hb := fun z => abs_le.1 (Ph_abs hκ z)
  refine ⟨κ, δ / 4, 2 * I, fun z => Ph κ z + I, (min_le_left _ _).trans (min_le_left _ _), by positivity, (Ph_cont κ).add continuous_const,
    fun z => ⟨by linarith [(hb z).1], by linarith [(hb z).2]⟩, fun z => ?_⟩
  have i1 : Integrable (fun y : ℝ => y) (stepN δ) := (memLp_id_gaussianReal 1).integrable le_rfl
  have i2 : ∀ t, Integrable (fun y : ℝ => Real.exp (t * y)) (stepN δ) := fun t => integrable_exp_mul_gaussianReal t
  have i3 : Integrable (fun y => Ph κ (z + y) + I) (stepN δ) := by
    refine Integrable.of_bound (C := 2 * I) (((Ph_cont κ).comp (continuous_const.add continuous_id)).add continuous_const).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hb (z + y)).1, (hb (z + y)).2]
  have i5 : Integrable (fun y : ℝ => Real.exp (2 * y) + Real.exp (-2 * y)) (stepN δ) := (i2 2).add (i2 (-2))
  have i4 : Integrable (fun y => y + κ * (2 * (Real.exp (2 * y) + Real.exp (-2 * y)))) (stepN δ) :=
    i1.add ((i5.const_mul 2).const_mul κ)
  have e4 : ∫ y, (y + κ * (2 * (Real.exp (2 * y) + Real.exp (-2 * y)))) ∂stepN δ = -(δ / 2) + κ * S := by
    rw [integral_add i1 ((i5.const_mul 2).const_mul κ), integral_const_mul, integral_const_mul, integral_add (i2 2) (i2 (-2)),
      mean_exp, mean_exp, integral_id_gaussianReal, hS]
    congr 5
    · ring_nf
    · ring_nf
  have key : ∫ y, (Ph κ (z + y) + I) ∂stepN δ ≤ Ph κ z + I - δ / 4 * rh κ z := by
    have h1 : ∫ y, (Ph κ (z + y) + I) ∂stepN δ ≤ ∫ y, (Ph κ z + I + rh κ z * (y + κ * (2 * (Real.exp (2 * y) + Real.exp (-2 * y))))) ∂stepN δ :=
      integral_mono i3 ((integrable_const _).add (i4.const_mul _)) fun y => by have := Ph_step hκ hκ1 z y; linarith
    refine h1.trans ?_
    rw [integral_add (integrable_const _) (i4.const_mul _), integral_const_mul, e4]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    nlinarith [rh_pos κ z]
  rw [← ofReal_integral_eq_lintegral_ofReal i3 (ae_of_all _ fun y => by have := (hb (z + y)).1; show 0 ≤ _; linarith),
    ← ENNReal.ofReal_add (integral_nonneg fun y => by have := (hb (z + y)).1; show 0 ≤ _; linarith) (by have := rh_pos κ z; positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **The sum over the walk.** -/
theorem renewal {δ : ℝ≥0} (hδ : 0 < δ) {κ₀ : ℝ} (h0 : 0 < κ₀) : ∃ C : ℝ≥0, ∀ (a : ℝ) (v : ℝ≥0),
    ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (rh κ₀ (a + x)) ∂gaussianReal (-((v + n * δ : ℝ≥0) / 2)) (v + n * δ) ≤ C := by
  obtain ⟨κ, c, M, F, hκ, hc, hF, hFM, H⟩ := drift hδ h0
  refine ⟨(M / c).toNNReal, fun a v => ?_⟩
  set N : ℕ → Measure ℝ := fun n => gaussianReal (-((v + n * δ : ℝ≥0) / 2)) (v + n * δ) with hN
  set f : ℕ → ℝ≥0∞ := fun n => ∫⁻ x, ENNReal.ofReal (F (a + x)) ∂N n with hf
  set u : ℕ → ℝ≥0∞ := fun n => ∫⁻ x, ENNReal.ofReal (rh κ (a + x)) ∂N n with hu
  have hrm : Measurable fun x => ENNReal.ofReal (rh κ (a + x)) := ((rh_cont κ).comp (continuous_const.add continuous_id)).measurable.ennreal_ofReal
  have hFm : Measurable fun x => ENNReal.ofReal (F (a + x)) := (hF.comp (continuous_const.add continuous_id)).measurable.ennreal_ofReal
  have conv : ∀ n, N (n + 1) = (N n).conv (stepN δ) := fun n => by
    rw [hN]
    simp only [stepN]
    rw [gaussianReal_conv_gaussianReal]
    congr 1
    · push_cast; ring
    · push_cast; ring
  have step : ∀ n, f (n + 1) + ENNReal.ofReal c * u n ≤ f n := fun n => by
    rw [hf, hu]
    simp only
    rw [conv, Measure.lintegral_conv hFm, ← lintegral_const_mul _ hrm, ← lintegral_add_right _ (hrm.const_mul _)]
    refine lintegral_mono fun x => ?_
    have := H (a + x)
    rw [ENNReal.ofReal_mul hc.le] at this
    simpa only [add_assoc] using this
  have f0 : f 0 ≤ ENNReal.ofReal M := by
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hFM (a + x)).2).trans ?_
    simp
  have sum : ∀ n, f n + ENNReal.ofReal c * ∑ i ∈ Finset.range n, u i ≤ f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine le_trans (le_of_eq ?_) ((add_le_add (step n) le_rfl).trans ih)
      rw [Finset.sum_range_succ, mul_add]; ring
  have hc' : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have mono : ∀ n, ∫⁻ x, ENNReal.ofReal (rh κ₀ (a + x)) ∂N n ≤ u n := fun n => lintegral_mono fun x => ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hκ (abs_nonneg _))))
  refine (ENNReal.tsum_le_tsum mono).trans ?_
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  have h1 : ENNReal.ofReal c * ∑ i ∈ Finset.range n, u i ≤ ENNReal.ofReal M := le_add_self.trans ((sum n).trans f0)
  have h2 : ∑ i ∈ Finset.range n, u i ≤ ENNReal.ofReal M / ENNReal.ofReal c := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc') (Or.inl ENNReal.ofReal_ne_top), mul_comm]; exact h1
  refine h2.trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos hc]; rfl

end MoT.N30
