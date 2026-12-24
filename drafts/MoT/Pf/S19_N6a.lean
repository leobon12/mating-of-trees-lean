import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# N19.6, analysis: a law whose characteristic function is multiplicative along `√(s + t)` is Gaussian
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped Topology NNReal ENNReal

namespace MoT.Pf.S19_N6

/-- A continuous function which is multiplicative on `[0, ∞)` is an exponential there. -/
theorem exists_exp_of_mul {g : ℝ → ℂ} (hg : Continuous g) (h0 : g 0 = 1)
    (hmul : ∀ s t, 0 ≤ s → 0 ≤ t → g (s + t) = g s * g t) : ∃ ψ : ℂ, ∀ x, 0 ≤ x → g x = cexp (ψ * x) := by
  set G : ℝ → ℂ := fun x => ∫ s in (0 : ℝ)..x, g s with hG
  have hGd : ∀ x, HasDerivAt G (g x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  obtain ⟨h, hh, hGh⟩ : ∃ h : ℝ, 0 < h ∧ G h ≠ 0 := by
    have h1 := (hGd 0).tendsto_slope_zero_right
    rw [h0] at h1
    have h2 := (h1.eventually_ne one_ne_zero).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
    obtain ⟨h, h3, h4⟩ := h2.exists
    refine ⟨h, h4, fun hc => h3 ?_⟩
    simp [hc, hG0]
  set F : ℝ → ℂ := fun x => (G (x + h) - G x) / G h with hF
  set ψ : ℂ := (g h - 1) / G h with hψ
  have hFg : ∀ x, 0 ≤ x → F x = g x := by
    intro x hx
    have h1 : G (x + h) - G x = ∫ s in x..x + h, g s :=
      intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    have h2 : (∫ s in x..x + h, g s) = ∫ s in (0 : ℝ)..h, g (x + s) := by
      rw [intervalIntegral.integral_comp_add_left, add_zero]
    have h3 : (∫ s in (0 : ℝ)..h, g (x + s)) = ∫ s in (0 : ℝ)..h, g x * g s :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le hh.le] at hs
        exact hmul x s hx hs.1
    have h4 : G (x + h) - G x = g x * G h := by
      rw [h1, h2, h3, intervalIntegral.integral_const_mul]
    simp only [hF]
    rw [h4, mul_div_assoc, div_self hGh, mul_one]
  have hFd : ∀ x, 0 ≤ x → HasDerivAt F (F x * ψ) x := by
    intro x hx
    have h1 : HasDerivAt F ((g (x + h) - g x) / G h) x :=
      (((hGd (x + h)).comp_add_const x h).sub (hGd x)).div_const _
    have h2 : (g (x + h) - g x) / G h = F x * ψ := by
      rw [hFg x hx, hmul x h hx hh.le, hψ]
      ring
    rwa [h2] at h1
  set E : ℝ → ℂ := fun x => F x * cexp (-(ψ * x)) with hE
  have hEd : ∀ x, 0 ≤ x → HasDerivAt E 0 x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => -(ψ * (x : ℂ))) (-ψ) x := by
      simpa using (((hasDerivAt_id x).ofReal_comp).const_mul ψ).fun_neg
    have h2 := (hFd x hx).mul h1.cexp
    have h3 : F x * ψ * cexp (-(ψ * x)) + F x * (cexp (-(ψ * x)) * -ψ) = 0 := by ring
    rw [h3] at h2
    exact h2
  refine ⟨ψ, fun x hx => ?_⟩
  have hc : E x = E 0 :=
    constant_of_has_deriv_right_zero (a := 0) (b := x)
      (fun y hy => (hEd y hy.1).continuousAt.continuousWithinAt)
      (fun y hy => (hEd y hy.1).hasDerivWithinAt) x ⟨hx, le_rfl⟩
  have h1 : E 0 = 1 := by simp [hE, hFg 0 le_rfl, h0]
  rw [h1] at hc
  simp only [hE] at hc
  rw [hFg x hx, Complex.exp_neg] at hc
  have h2 := congrArg (· * cexp (ψ * x)) hc
  simpa [mul_assoc, Complex.exp_ne_zero] using h2

theorem tendsto_one_sub_cos_div (x : ℝ) {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) (hc0 : ∀ n, 0 < c n) :
    Tendsto (fun n => (1 - Real.cos (c n * x)) / c n ^ 2) atTop (𝓝 (x ^ 2 / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun n => |x| ^ 4 * c n ^ 2 * (5 / 96)) atTop (𝓝 0) := by
    simpa using ((hc.pow 2).const_mul (|x| ^ 4)).mul_const (5 / 96)
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ h0
  have h1 : ∀ᶠ n in atTop, |c n * x| ≤ 1 := by
    have : Tendsto (fun n => |c n * x|) atTop (𝓝 0) := by simpa using (hc.mul_const x).abs
    exact this.eventually_le_const one_pos
  filter_upwards [h1] with n hn
  have hcn := hc0 n
  have hb := Real.cos_bound hn
  have e : (1 - Real.cos (c n * x)) / c n ^ 2 - x ^ 2 / 2 =
      -(Real.cos (c n * x) - (1 - (c n * x) ^ 2 / 2)) / c n ^ 2 := by
    field_simp
    ring
  rw [Real.norm_eq_abs, e, abs_div, abs_neg, abs_of_pos (pow_pos hcn 2), div_le_iff₀ (pow_pos hcn 2)]
  refine hb.trans_eq ?_
  rw [abs_mul, abs_of_pos hcn]
  ring

theorem re_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    (charFun μ t).re = ∫ x, Real.cos (t * x) ∂μ := by
  have hint : Integrable (fun x : ℝ => cexp (t * x * I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  rw [charFun_apply_real, ← RCLike.re_eq_complex_re, ← integral_re hint]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show (cexp (t * x * I)).re = _
  rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Fatou: the exponential form of the characteristic function at small positive arguments gives a second moment. -/
theorem memLp_two_of_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ] (ψ : ℂ) {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hc0 : ∀ n, 0 < c n) (h : ∀ n, charFun μ (c n) = cexp (ψ * (c n ^ 2 : ℝ))) :
    MemLp id 2 μ := by
  have hsq : Tendsto (fun n => c n ^ 2) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using hc.pow 2, Eventually.of_forall fun n => pow_pos (hc0 n) 2⟩
  have hd : HasDerivAt (fun y : ℝ => (cexp (ψ * y)).re) ψ.re 0 := by
    have h1 : HasDerivAt (fun y : ℝ => ψ * (y : ℂ)) ψ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul ψ
    have h2 := h1.cexp
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h2
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  have hlim : Tendsto (fun n => (1 - (cexp (ψ * (c n ^ 2 : ℝ))).re) / c n ^ 2) atTop (𝓝 (-ψ.re)) := by
    have h1 := (hd.tendsto_slope_zero_right.comp hsq).neg
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply, zero_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.one_re,
      smul_eq_mul]
    ring
  have hF : ∀ n, ∫⁻ x, ENNReal.ofReal ((1 - Real.cos (c n * x)) / c n ^ 2) ∂μ =
      ENNReal.ofReal ((1 - (cexp (ψ * (c n ^ 2 : ℝ))).re) / c n ^ 2) := by
    intro n
    have hci : Integrable (fun x => Real.cos (c n * x)) μ :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
        simpa using Real.abs_cos_le_one (c n * x))
    have hi : Integrable (fun x => (1 - Real.cos (c n * x)) / c n ^ 2) μ :=
      ((integrable_const 1).sub hci).div_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x =>
      div_nonneg (sub_nonneg.2 (Real.cos_le_one _)) (sq_nonneg _)), integral_div,
      integral_sub (integrable_const 1) hci, ← h n, re_charFun]
    simp
  have hfat : ∫⁻ x, ENNReal.ofReal (x ^ 2 / 2) ∂μ ≤ ENNReal.ofReal (-ψ.re) := by
    calc ∫⁻ x, ENNReal.ofReal (x ^ 2 / 2) ∂μ
        = ∫⁻ x, liminf (fun n => ENNReal.ofReal ((1 - Real.cos (c n * x)) / c n ^ 2)) atTop ∂μ :=
          lintegral_congr fun x =>
            ((ENNReal.tendsto_ofReal (tendsto_one_sub_cos_div x hc hc0)).liminf_eq).symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal ((1 - Real.cos (c n * x)) / c n ^ 2) ∂μ) atTop :=
          lintegral_liminf_le fun n => by fun_prop
      _ = ENNReal.ofReal (-ψ.re) := by
          simp only [hF]
          exact (ENNReal.tendsto_ofReal hlim).liminf_eq
  have hi2 : Integrable (fun x : ℝ => x ^ 2 / 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun x => by positivity)).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfat)
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  refine (hi2.const_mul 2).congr (ae_of_all _ fun x => ?_)
  simp only [id_eq]
  ring

/-- The second order expansion then fixes the mean and the exponent. -/
theorem mean_exponent_of_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (ψ : ℂ) {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hc0 : ∀ n, 0 < c n) (h : ∀ n, charFun μ (c n) = cexp (ψ * (c n ^ 2 : ℝ))) :
    (∫ x, x ∂μ) = 0 ∧ ψ = -(((∫ x, x ^ 2 ∂μ : ℝ) : ℂ) / 2) := by
  set m : ℝ := ∫ x, x ∂μ with hm
  set M : ℝ := ∫ x, x ^ 2 ∂μ with hM
  have hμ' : MemLp id ((2 : ℕ) : ℝ≥0∞) μ := by simpa using hμ
  have hT : ∀ t : ℝ, taylorWithinEval (charFun μ) 2 univ 0 t = 1 + (m : ℂ) * t * I - (M : ℂ) * t ^ 2 / 2 := by
    intro t
    rw [taylorWithinEval_charFun_zero hμ' t]
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
      inv_one, pow_zero, mul_one, integral_const, probReal_univ, smul_eq_mul, Complex.ofReal_one, Nat.factorial_one,
      pow_one, one_mul, Nat.factorial_two, Nat.cast_ofNat, ← hm, ← hM, mul_pow, Complex.I_sq]
    ring
  have h1 : Tendsto (fun n => (charFun μ (c n) - (1 + (m : ℂ) * c n * I - (M : ℂ) * (c n) ^ 2 / 2)) /
      ((c n ^ 2 : ℝ) : ℂ)) atTop (𝓝 0) := by
    have ho := taylor_isLittleO_univ (x₀ := 0) (contDiff_charFun hμ')
    simp only [sub_zero, hT] at ho
    have h2 := (ho.comp_tendsto hc).norm_left.tendsto_div_nhds_zero
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsq : Tendsto (fun n => c n ^ 2) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using hc.pow 2, Eventually.of_forall fun n => pow_pos (hc0 n) 2⟩
  have hd : HasDerivAt (fun y : ℝ => cexp (ψ * y)) ψ 0 := by
    have h1 : HasDerivAt (fun y : ℝ => ψ * (y : ℂ)) ψ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul ψ
    simpa using h1.cexp
  have h2 : Tendsto (fun n => (charFun μ (c n) - 1) / ((c n ^ 2 : ℝ) : ℂ)) atTop (𝓝 ψ) := by
    refine (hd.tendsto_slope_zero_right.comp hsq).congr fun n => ?_
    simp only [Function.comp_apply, zero_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero, h n,
      Complex.real_smul, Complex.ofReal_inv]
    ring
  have h3 : Tendsto (fun n => (m : ℂ) * I / (c n : ℂ)) atTop (𝓝 (ψ + M / 2)) := by
    have h4 := (h2.sub h1).add_const ((M : ℂ) / 2)
    rw [sub_zero] at h4
    refine h4.congr fun n => ?_
    have : (c n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc0 n).ne'
    push_cast
    field_simp
    ring
  have hcC : Tendsto (fun n => (c n : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hc
  have h5 : (m : ℂ) * I = 0 := by
    have h6 := h3.mul hcC
    rw [mul_zero] at h6
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_) h6
    have : (c n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc0 n).ne'
    field_simp
  have hm0 : m = 0 := by
    have := (mul_eq_zero.1 h5).resolve_right Complex.I_ne_zero
    exact_mod_cast this
  refine ⟨hm0, ?_⟩
  have h7 : ψ + M / 2 = 0 := by
    refine tendsto_nhds_unique h3 (tendsto_const_nhds.congr fun n => ?_)
    simp [hm0]
  linear_combination h7

/-- **The Gaussian law.** Only the values of the characteristic function on `[0, ∞)` are used. -/
theorem eq_gaussianReal_of_charFun_mul (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmul : ∀ s t, 0 ≤ s → 0 ≤ t → charFun μ (√(s + t)) = charFun μ (√s) * charFun μ (√t)) :
    MemLp id 2 μ ∧ (∫ x, x ∂μ) = 0 ∧ μ = gaussianReal 0 (∫ x, x ^ 2 ∂μ).toNNReal := by
  obtain ⟨ψ, hψ⟩ := exists_exp_of_mul (g := fun x => charFun μ (√x))
    (continuous_charFun.comp Real.continuous_sqrt) (by simp) hmul
  have hv : ∀ v : ℝ, 0 ≤ v → charFun μ v = cexp (ψ * (v ^ 2 : ℝ)) := by
    intro v hv
    have := hψ (v ^ 2) (sq_nonneg _)
    rwa [Real.sqrt_sq hv] at this
  set c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hcdef
  have hc : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc0 : ∀ n, 0 < c n := fun n => by simp only [hcdef]; positivity
  have h2 := memLp_two_of_charFun μ ψ hc hc0 fun n => hv _ (hc0 n).le
  obtain ⟨hm, hψM⟩ := mean_exponent_of_charFun μ h2 ψ hc hc0 fun n => hv _ (hc0 n).le
  refine ⟨h2, hm, Measure.ext_of_charFun (funext fun v => ?_)⟩
  set M : ℝ := ∫ x, x ^ 2 ∂μ with hM
  have hM0 : 0 ≤ M := integral_nonneg fun x => sq_nonneg _
  have hg : ∀ v : ℝ, charFun (gaussianReal 0 M.toNNReal) v = cexp (ψ * (v ^ 2 : ℝ)) := by
    intro v
    rw [charFun_gaussianReal, Real.coe_toNNReal _ hM0, hψM]
    congr 1
    push_cast
    ring
  rw [hg]
  rcases le_total 0 v with h | h
  · exact hv v h
  · have h1 := hv (-v) (neg_nonneg.2 h)
    have h3 := congrArg (starRingEnd ℂ) h1
    rw [charFun_neg, Complex.conj_conj] at h3
    have e : ψ * (((-v) ^ 2 : ℝ) : ℂ) = ((-(M / 2) * v ^ 2 : ℝ) : ℂ) := by
      rw [hψM]; push_cast; ring
    have e' : ψ * ((v ^ 2 : ℝ) : ℂ) = ((-(M / 2) * v ^ 2 : ℝ) : ℂ) := by
      rw [hψM]; push_cast; ring
    rw [h3, e, e', ← Complex.ofReal_exp, Complex.conj_ofReal]

end MoT.Pf.S19_N6
