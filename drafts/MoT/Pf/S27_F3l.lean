import MoT.Pf.S27_F3k
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# 27.F3 (k): `X_t` has a density
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MeasurableSpace
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S27_F3

open MoT.Lev MoT.Sec27 MoT.Pf.S27_F1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- A finite measure on the line whose balls have mass at most linear in the radius has no mass on null sets. -/
lemma ac_of_ball_le (μ : Measure ℝ) [IsFiniteMeasure μ] (K : ℝ≥0)
    (h : ∀ a r : ℝ, 0 < r → μ (Metric.closedBall a r) ≤ K * ENNReal.ofReal r) : μ ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A _ hA => ?_
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add]
  set η : ℝ≥0∞ := ε / (K + 1) with hη
  have hη0 : η ≠ 0 := ENNReal.div_ne_zero.2 ⟨by exact_mod_cast hε.ne', by simp⟩
  obtain ⟨t, r, ht, -, hr, hcov, hsum⟩ := Besicovitch.exists_closedBall_covering_tsum_measure_le volume hη0
    (fun _ => Ioi 0) A fun x _ δ hδ => ⟨δ / 2, half_pos hδ, half_pos hδ, half_lt_self hδ⟩
  rw [hA, zero_add] at hsum
  have h1 : ∀ x : t, μ (Metric.closedBall (x : ℝ) (r x)) ≤ K * volume (Metric.closedBall (x : ℝ) (r x)) := by
    intro x
    have hx : 0 < r x := hr x x.2
    refine (h _ _ hx).trans (mul_le_mul_right ?_ _)
    rw [Real.volume_closedBall]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have := ht.to_subtype
  calc μ A ≤ μ (⋃ x : t, Metric.closedBall (x : ℝ) (r x)) := by
        refine measure_mono (hcov.trans ?_)
        rw [biUnion_eq_iUnion]
    _ ≤ ∑' x : t, μ (Metric.closedBall (x : ℝ) (r x)) := measure_iUnion_le _
    _ ≤ ∑' x : t, K * volume (Metric.closedBall (x : ℝ) (r x)) := ENNReal.tsum_le_tsum h1
    _ = K * ∑' x : t, volume (Metric.closedBall (x : ℝ) (r x)) := ENNReal.tsum_mul_left
    _ ≤ K * η := mul_le_mul_right hsum _
    _ ≤ (K + 1) * η := mul_le_mul_left le_self_add _
    _ ≤ ε := ENNReal.mul_div_le

/-- A probability measure on the line with an integrable characteristic function has a density. -/
lemma ac_of_integrable_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : Integrable (charFun μ)) : μ ≪ volume := by
  set I : ℝ := ∫ θ, ‖charFun μ θ‖ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  refine ac_of_ball_le μ (I / √(2 * π) * Real.exp (1 / 2)).toNNReal fun a s hs => ?_
  set v : ℝ≥0 := (s ^ 2)⁻¹.toNNReal with hv
  have hvr : (v : ℝ) = (s ^ 2)⁻¹ := Real.coe_toNNReal _ (by positivity)
  have hv0 : v ≠ 0 := by
    rw [Ne, ← NNReal.coe_eq_zero, hvr]
    positivity
  set g : ℝ → ℝ := fun x => Real.exp (-((x - a) ^ 2 / (2 * s ^ 2))) with hg
  have hgi : Integrable g μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hF : Integrable (Function.uncurry fun (x θ : ℝ) => Complex.exp (((θ * (x - a) : ℝ) : ℂ) * Complex.I))
      (μ.prod (gaussianReal 0 v)) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact (by fun_prop : Continuous (Function.uncurry fun (x θ : ℝ) =>
        Complex.exp (((θ * (x - a) : ℝ) : ℂ) * Complex.I))).aestronglyMeasurable
    · exact (Complex.norm_exp_ofReal_mul_I _).le
  have key : ((∫ x, g x ∂μ : ℝ) : ℂ) =
      ∫ θ, charFun μ θ * Complex.exp (((-(θ * a) : ℝ) : ℂ) * Complex.I) ∂(gaussianReal 0 v) := by
    have h1 : ∀ x : ℝ, ((g x : ℝ) : ℂ) =
        ∫ θ, Complex.exp (((θ * (x - a) : ℝ) : ℂ) * Complex.I) ∂(gaussianReal 0 v) := by
      intro x
      have h2 := charFun_gaussianReal (μ := 0) (v := v) (x - a)
      rw [charFun_apply_real] at h2
      have h3 : ∫ θ, Complex.exp (((θ * (x - a) : ℝ) : ℂ) * Complex.I) ∂(gaussianReal 0 v) =
          ∫ θ, Complex.exp (((x - a : ℝ) : ℂ) * (θ : ℂ) * Complex.I) ∂(gaussianReal 0 v) := by
        refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
        show Complex.exp _ = Complex.exp _
        push_cast
        ring_nf
      rw [h3, h2, hg, Complex.ofReal_exp]
      congr 1
      have h4 : (v : ℂ) = ((s : ℂ) ^ 2)⁻¹ := by
        rw [hvr, Complex.ofReal_inv, Complex.ofReal_pow]
      have h5 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
      rw [h4]
      push_cast
      field_simp
      ring
    rw [← integral_complex_ofReal]
    simp_rw [h1]
    rw [integral_integral_swap hF]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    show ∫ x, Complex.exp (((θ * (x - a) : ℝ) : ℂ) * Complex.I) ∂μ = _
    beta_reduce
    rw [charFun_apply_real, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show Complex.exp _ = Complex.exp _ * Complex.exp _
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hbound : ∫ x, g x ∂μ ≤ I * (s / √(2 * π)) := by
    have h0 : 0 ≤ ∫ x, g x ∂μ := integral_nonneg fun _ => (Real.exp_pos _).le
    have h1 : ‖((∫ x, g x ∂μ : ℝ) : ℂ)‖ ≤ I * (s / √(2 * π)) := by
      rw [key, integral_gaussianReal_eq_integral_smul hv0, hI, ← integral_mul_const]
      refine norm_integral_le_of_norm_le (hi.norm.mul_const _) (Eventually.of_forall fun θ => ?_)
      rw [norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm,
        Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h2 : gaussianPDFReal 0 v θ ≤ (√(2 * π * v))⁻¹ := by
        unfold gaussianPDFReal
        refine mul_le_of_le_one_right (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.exp_le_one_iff.2 ?_)
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
      refine h2.trans_eq ?_
      rw [hvr, Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq hs.le]
      field_simp
    rwa [Complex.norm_real, Real.norm_of_nonneg h0] at h1
  have hlow : Real.exp (-(1 / 2)) * (μ (Metric.closedBall a s)).toReal ≤ ∫ x, g x ∂μ := by
    have h1 : ∫ _ in Metric.closedBall a s, Real.exp (-(1 / 2)) ∂μ ≤ ∫ x in Metric.closedBall a s, g x ∂μ := by
      refine setIntegral_mono_on (integrable_const _).integrableOn hgi.integrableOn
        measurableSet_closedBall fun x hx => Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [Metric.mem_closedBall, Real.dist_eq] at hx
      have h2 : (x - a) ^ 2 ≤ s ^ 2 := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
      rw [div_le_iff₀ (by positivity)]
      linarith
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
    exact h1.trans (setIntegral_le_integral hgi (Eventually.of_forall fun _ => (Real.exp_pos _).le))
  have hfin : (μ (Metric.closedBall a s)).toReal ≤ I / √(2 * π) * Real.exp (1 / 2) * s := by
    have h1 := hlow.trans hbound
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
    refine h1.trans_eq ?_
    ring
  have hc : 0 ≤ I / √(2 * π) * Real.exp (1 / 2) :=
    mul_nonneg (div_nonneg hI0 (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  show μ (Metric.closedBall a s) ≤ ENNReal.ofReal (I / √(2 * π) * Real.exp (1 / 2)) * ENNReal.ofReal s
  rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_toReal (measure_ne_top μ (Metric.closedBall a s))]
  exact ENNReal.ofReal_le_ofReal hfin

/-! ## The characteristic function of `X_t` -/

/-- `E exp(z X_t) = exp(t (-z)^p)` on the left half plane. -/
lemma mgf_left (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (t : ℝ≥0) :
    (∀ s : ℝ, s ≤ 0 → Integrable (fun ω => Real.exp (s * X t ω)) P) ∧
      EqOn (complexMGF (X t) P) (fun z => Complex.exp (t * (-z) ^ (p : ℂ))) {z | z.re < 0} := by
  have hl : ∀ s : ℝ, s ≤ 0 → ∫ ω, Real.exp (s * X t ω) ∂P = Real.exp (t * (-s) ^ p) := by
    intro s hs
    have h := hX.laplace t (-s) (neg_nonneg.2 hs)
    rw [neg_neg] at h
    rw [h, one_mul]
  have hint : ∀ s : ℝ, s ≤ 0 → Integrable (fun ω => Real.exp (s * X t ω)) P := by
    intro s hs
    by_contra h
    have := hl s hs
    rw [integral_undef h] at this
    exact (Real.exp_pos _).ne this
  refine ⟨hint, ?_⟩
  have hsub : {z : ℂ | z.re < 0} ⊆ {z | z.re ∈ interior (integrableExpSet (X t) P)} := by
    intro z (hz : z.re < 0)
    exact interior_maximal (show Iio (0 : ℝ) ⊆ integrableExpSet (X t) P from fun s hs => hint s (le_of_lt hs))
      isOpen_Iio hz
  have h1 : AnalyticOnNhd ℂ (complexMGF (X t) P) {z | z.re < 0} := analyticOnNhd_complexMGF.mono hsub
  have h2 : AnalyticOnNhd ℂ (fun z => Complex.exp (t * (-z) ^ (p : ℂ))) {z | z.re < 0} := by
    refine DifferentiableOn.analyticOnNhd (fun z (hz : z.re < 0) => ?_)
      (isOpen_lt Complex.continuous_re continuous_const)
    have hs : -z ∈ Complex.slitPlane := Or.inl (by rw [Complex.neg_re]; linarith)
    exact (((differentiableAt_id.neg.cpow_const hs).const_mul (t : ℂ)).cexp).differentiableWithinAt
  have h0 : (-1 : ℂ) ∈ {z : ℂ | z.re < 0} := by simp
  refine h1.eqOn_of_preconnected_of_frequently_eq h2 (convex_halfSpace_re_lt 0).isPreconnected h0 ?_
  -- equality on the negative reals near `-1`
  have h3 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] (-1 : ℝ)) (𝓝[≠] (-1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := Complex.continuous_ofReal.tendsto (-1 : ℝ)
      rw [Complex.ofReal_neg, Complex.ofReal_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    · refine eventually_mem_nhdsWithin.mono fun s (hs : s ≠ -1) => ?_
      intro h
      refine hs (Complex.ofReal_injective ?_)
      rw [Complex.ofReal_neg, Complex.ofReal_one]
      exact h
  refine h3.frequently (Eventually.frequently ?_)
  have h4 : ∀ᶠ s : ℝ in 𝓝[≠] (-1 : ℝ), s < 0 := nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  refine h4.mono fun s hs => ?_
  rw [complexMGF_ofReal, mgf, hl s hs.le, Complex.ofReal_exp]
  congr 1
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (neg_nonneg.2 hs.le), Complex.ofReal_neg]

lemma charFun_stable (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (t : ℝ≥0) (θ : ℝ) (hθ : θ ≠ 0) :
    charFun (P.map (X t)) θ = Complex.exp (t * (-((θ : ℂ) * Complex.I)) ^ (p : ℂ)) := by
  obtain ⟨hint, heq⟩ := mgf_left hp hX t
  have hXm : AEMeasurable (X t) P := hX.meas t
  set z : ℕ → ℂ := fun n => -((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (θ : ℂ) * Complex.I with hz
  have hzre : ∀ n, (z n).re = -(1 / ((n : ℝ) + 1)) := fun n => by
    simp only [hz, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
      mul_zero, add_zero]
  have hzlim : Tendsto z atTop (𝓝 ((θ : ℂ) * Complex.I)) := by
    have h1 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
      rw [← Complex.ofReal_zero]
      exact (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := h1.neg.add_const ((θ : ℂ) * Complex.I)
    rwa [neg_zero, zero_add] at h2
  have hL : Tendsto (fun n => complexMGF (X t) P (z n)) atTop (𝓝 (∫ ω, Complex.exp ((θ : ℂ) * Complex.I * X t ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => 1 + Real.exp ((-1) * X t ω)) (fun n => ?_)
      ((integrable_const 1).add (hint (-1) (by norm_num))) (fun n => ?_) ?_
    · exact ((Complex.measurable_ofReal.comp_aemeasurable hXm).const_mul _).cexp.aestronglyMeasurable
    · refine Eventually.of_forall fun ω => ?_
      rw [Complex.norm_exp, Complex.re_mul_ofReal, hzre]
      have ha : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have ha1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact le_add_of_nonneg_left (Nat.cast_nonneg _)
      rcases le_or_gt 0 (X t ω) with h | h
      · refine (Real.exp_le_one_iff.2 ?_).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
        rw [neg_mul]
        exact neg_nonpos.2 (mul_nonneg ha.le h)
      · refine (Real.exp_le_exp.2 ?_).trans (le_add_of_nonneg_left zero_le_one)
        rw [neg_mul, neg_mul, one_mul]
        exact neg_le_neg (by nlinarith)
    · exact Eventually.of_forall fun ω => (Complex.continuous_exp.tendsto _).comp (hzlim.mul_const _)
  have hR : Tendsto (fun n => complexMGF (X t) P (z n)) atTop
      (𝓝 (Complex.exp (t * (-((θ : ℂ) * Complex.I)) ^ (p : ℂ)))) := by
    have e : ∀ n, complexMGF (X t) P (z n) = Complex.exp (t * (-(z n)) ^ (p : ℂ)) := fun n =>
      heq (show (z n).re < 0 by
        rw [hzre]
        exact neg_neg_of_pos (by positivity))
    simp_rw [e]
    have hs : -((θ : ℂ) * Complex.I) ∈ Complex.slitPlane := Or.inr (by simpa using hθ)
    refine (Complex.continuous_exp.tendsto _).comp (Tendsto.const_mul _ ?_)
    exact (continuousAt_cpow_const hs).tendsto.comp hzlim.neg
  have h := tendsto_nhds_unique hL hR
  rw [← h, charFun_apply_real, integral_map hXm (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  show Complex.exp _ = Complex.exp _
  ring_nf

lemma norm_charFun_stable (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (t : ℝ≥0) (θ : ℝ) (hθ : θ ≠ 0) :
    ‖charFun (P.map (X t)) θ‖ = Real.exp ((t : ℝ) * (|θ| ^ p * Real.cos (p * (π / 2)))) := by
  rw [charFun_stable hp hX t θ hθ, Complex.norm_exp]
  congr 1
  set w : ℂ := -((θ : ℂ) * Complex.I) with hw
  have hw0 : w ≠ 0 := neg_ne_zero.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 hθ) Complex.I_ne_zero)
  have hn : ‖w‖ = |θ| := by
    rw [hw, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hre : (w ^ (p : ℂ)).re = |θ| ^ p * Real.cos (p * w.arg) := by
    rw [Complex.cpow_ofReal_re, hn, mul_comm p]
  have harg : Real.cos (p * w.arg) = Real.cos (p * (π / 2)) := by
    rcases lt_or_gt_of_ne hθ with h | h
    · have : w = ((-θ : ℝ) : ℂ) * Complex.I := by
        rw [hw]
        push_cast
        ring
      rw [this, Complex.arg_real_mul _ (neg_pos.2 h), Complex.arg_I]
    · have : w = ((θ : ℝ) : ℂ) * (-Complex.I) := by
        rw [hw]
        ring
      rw [this, Complex.arg_real_mul _ h, Complex.arg_neg_I, mul_neg, Real.cos_neg]
  rw [Complex.re_ofReal_mul, hre, harg]

lemma integrable_exp_abs_rpow {p b : ℝ} (hp : 0 < p) (hb : 0 < b) : Integrable fun θ : ℝ => Real.exp (-b * |θ| ^ p) := by
  have h1 : IntegrableOn (fun θ : ℝ => Real.exp (-b * |θ| ^ p)) (Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (by norm_num) hp hb).congr_fun (fun x (hx : 0 < x) => ?_)
      measurableSet_Ioi
    show x ^ (0 : ℝ) * Real.exp (-b * x ^ p) = Real.exp (-b * |x| ^ p)
    rw [Real.rpow_zero, one_mul, abs_of_pos hx]
  have h2 : IntegrableOn (fun θ : ℝ => Real.exp (-b * |θ| ^ p)) (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have h3 := h1.comp_neg
    simp only [abs_neg, neg_Ioi, neg_zero] at h3
    exact h3
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h1

/-- **F3(d).** `X_t` has a density for `t > 0`. -/
theorem f3_density (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (t : ℝ≥0) (ht : 0 < t) : P.map (X t) ≪ volume := by
  have hμ : IsProbabilityMeasure (P.map (X t)) := (Measure.isProbabilityMeasure_map_iff (hX.meas t)).2 inferInstance
  refine ac_of_integrable_charFun _ ?_
  have hcos : Real.cos (p * (π / 2)) < 0 := by
    refine Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_
    · have := mul_lt_mul_of_pos_right hp.1 (half_pos Real.pi_pos)
      rwa [one_mul] at this
    · have := mul_lt_mul_of_pos_right hp.2 (half_pos Real.pi_pos)
      linarith [Real.pi_pos]
  have hb : 0 < (t : ℝ) * -Real.cos (p * (π / 2)) := mul_pos (NNReal.coe_pos.2 ht) (neg_pos.2 hcos)
  refine (integrable_exp_abs_rpow (p := p) (by linarith [hp.1]) hb).mono' ?_ ?_
  · exact stronglyMeasurable_charFun.aestronglyMeasurable
  · have h0 : ∀ᵐ θ : ℝ, θ ≠ 0 := by
      refine (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) (0 : ℝ))).mono fun θ h => h
    refine h0.mono fun θ hθ => le_of_eq ?_
    rw [norm_charFun_stable hp hX t θ hθ]
    ring_nf

end MoT.Pf.S27_F3
