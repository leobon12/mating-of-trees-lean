import MoT.Num.N23_C3Restart
import IGBlueprint.Lib.ExtBeffaraOnePoint

/-! # The one-point estimate of the chord with a rate

Let `F(r, x)` be the probability that the curve comes within `r sin x` of `e^{ix}`, divided by `r^{1-κ/8} sin^{8/κ-1} x`.
The restart and the tilt identity bound `F(ρ, y)` by means of `F(v(1 ± Kv), θ_s)`. The tilted angle is coupled with a stationary
copy, from which it differs by at most `π e^{-4s/κ}`; a shift of the angle is a change of the radius. This gives a bound of
`F(ρ, y)` by the mean of `F` under the invariant law at a nearby radius, uniformly in `y`. Integrating it over the invariant law
shows that the mean converges as the radius tends to zero. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace MoT.N23
namespace Rate
open Restart

/-- The normalised probability. -/
def F (κ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (r x : ℝ) : ℝ :=
  hitProb κ P B x r / (r ^ (1 - κ / 8) * Real.sin x ^ (8 / κ - 1))

/-! ## Elementary bounds -/

lemma pow_le_one_add {u d : ℝ} (hu : 0 ≤ u) (hd1 : d ≤ 1) : (1 + u) ^ d ≤ 1 + u := by
  have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 1 + u by linarith) hd1
  rwa [Real.rpow_one] at h

lemma one_sub_le_pow {u d : ℝ} (hu : u < 1) (hu0 : 0 ≤ u) (hd1 : d ≤ 1) : 1 - u ≤ (1 - u) ^ d := by
  have h := Real.rpow_le_rpow_of_exponent_ge (show (0 : ℝ) < 1 - u by linarith) (by linarith) hd1
  rwa [Real.rpow_one] at h

lemma inv_pow_le {e a : ℝ} (ha : 0 ≤ a) (he0 : 0 ≤ e) (he : e ≤ 1 / 2) :
    ((1 - e) ^ a)⁻¹ ≤ 1 + 2 * a * Real.exp a * e := by
  have h1 : 0 < 1 - e := by linarith
  have h2 : -Real.log (1 - e) ≤ 2 * e := by
    have h3 := Real.one_sub_inv_le_log_of_pos h1
    have h4 : (1 - e)⁻¹ ≤ 1 + 2 * e := by
      rw [inv_le_iff_one_le_mul₀ h1]; nlinarith
    linarith
  have h3 : ((1 - e) ^ a)⁻¹ ≤ Real.exp (2 * a * e) := by
    rw [← Real.rpow_neg h1.le, Real.rpow_def_of_pos h1]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right h2 ha
    nlinarith
  have h4 : Real.exp (2 * a * e) - 1 ≤ 2 * a * e * Real.exp (2 * a * e) := by
    have h5 := Real.add_one_le_exp (-(2 * a * e))
    have h6 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (2 * a * e)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h6
    nlinarith
  have h5 : Real.exp (2 * a * e) ≤ Real.exp a := by
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * a * e by positivity)
  nlinarith

lemma one_sub_le_inv_pow {e a : ℝ} (ha : 0 ≤ a) (he0 : 0 ≤ e) : 1 - a * e ≤ ((1 + e) ^ a)⁻¹ := by
  have h1 : 0 < 1 + e := by linarith
  have h2 : Real.log (1 + e) ≤ e := by
    have := Real.log_le_sub_one_of_pos h1; linarith
  have h3 : Real.exp (-(a * e)) ≤ ((1 + e) ^ a)⁻¹ := by
    rw [← Real.rpow_neg h1.le, Real.rpow_def_of_pos h1]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right h2 ha
    nlinarith
  have h4 := Real.add_one_le_exp (-(a * e))
  linarith

lemma cot_sub_le {x x' τ : ℝ} (hτ : 0 < τ) (h : ∀ t ∈ uIcc x x', τ / 2 ≤ Real.sin t) :
    |Real.cot x - Real.cot x'| ≤ 4 / τ ^ 2 * |x - x'| := by
  have hd : ∀ t ∈ uIcc x x', HasDerivWithinAt Real.cot (-(1 / Real.sin t ^ 2)) (uIcc x x') t := by
    intro t ht
    have hs : Real.sin t ≠ 0 := by have := h t ht; intro h0; rw [h0] at this; linarith
    have h1 := (Real.hasDerivAt_cos t).div (Real.hasDerivAt_sin t) hs
    have h2 : (-Real.sin t * Real.sin t - Real.cos t * Real.cos t) / Real.sin t ^ 2 = -(1 / Real.sin t ^ 2) := by
      rw [show -Real.sin t * Real.sin t - Real.cos t * Real.cos t = -(Real.sin t ^ 2 + Real.cos t ^ 2) by ring,
        Real.sin_sq_add_cos_sq, neg_div]
    rw [h2] at h1
    have h3 : Real.cot = fun y => Real.cos y / Real.sin y := funext Real.cot_eq_cos_div_sin
    rw [h3]; exact h1.hasDerivWithinAt
  have hb : ∀ t ∈ uIcc x x', ‖-(1 / Real.sin t ^ 2)‖ ≤ 4 / τ ^ 2 := by
    intro t ht
    have h1 := h t ht
    have h2 : (τ / 2) ^ 2 ≤ Real.sin t ^ 2 := by nlinarith
    rw [norm_neg, Real.norm_of_nonneg (by positivity)]
    refine (one_div_le_one_div_of_le (by positivity) h2).trans_eq ?_
    field_simp; ring
  have h := (convex_uIcc x x').norm_image_sub_le_of_norm_hasDerivWithin_le hd hb right_mem_uIcc left_mem_uIcc
  simpa [Real.norm_eq_abs] using h

lemma abs_sin_sub_le (t x : ℝ) : |Real.sin t - Real.sin x| ≤ |t - x| := by
  have h := Real.lipschitzWith_sin.dist_le_mul t x
  simpa [Real.dist_eq] using h

/-! ## A version with good paths -/

lemma exists_good {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (κ : ℝ) :
    ∃ B2 : ℝ≥0 → Ω → ℝ, Good P B2 ∧ ∀ᵐ ω ∂P, QuantumZipper.drive κ B2 ω = QuantumZipper.drive κ B ω := by
  obtain ⟨B1, hB1m, hB1c, hB1⟩ := QuantumZipper.CharFun.exists_good_version hB
  set B2 : ℝ≥0 → Ω → ℝ := fun t ω => B1 t ω - B1 0 ω with hB2
  have heq : ∀ᵐ ω ∂P, ∀ t, B2 t ω = B t ω := by
    filter_upwards [hB1, hB.eval_zero_ae_eq_zero] with ω h h0 t
    simp only [hB2, h t, h 0, h0, sub_zero]
  have hcont : ∀ ω, Continuous (B2 · ω) := fun ω => (hB1c ω).sub continuous_const
  refine ⟨B2,
    { brownian :=
        { toIsPreBrownianReal := hB.toIsPreBrownianReal.congr fun t => by
            filter_upwards [heq] with ω h using (h t).symm
          cont := Eventually.of_forall hcont }
      meas := fun t => (hB1m t).sub (hB1m 0)
      cont := hcont
      zero := fun ω => sub_self _ }, ?_⟩
  filter_upwards [heq] with ω h
  funext u
  simp only [QuantumZipper.drive, h]

/-- Two pre-Brownian motions, on possibly different spaces, have the same path law. -/
lemma map_path_eq_two {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {B : ℝ≥0 → Ω → ℝ} {B' : ℝ≥0 → Ω' → ℝ} (hB : IsPreBrownianReal B P) (hB' : IsPreBrownianReal B' P')
    (hBm : ∀ t, Measurable (B t)) (hBm' : ∀ t, Measurable (B' t)) :
    P.map (fun ω t => B t ω) = P'.map (fun ω t => B' t ω) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have : IsProbabilityMeasure P' := hB'.isGaussianProcess.isProbabilityMeasure
  have h1 : IsProjectiveLimit (P.map fun ω t => B t ω) BrownianReal.projectiveFamily := fun I => by
    rw [Measure.map_map (Finset.measurable_restrict I) (measurable_pi_iff.2 hBm)]
    exact (hB.hasLaw I).map_eq
  have h2 : IsProjectiveLimit (P'.map fun ω t => B' t ω) BrownianReal.projectiveFamily := fun I => by
    rw [Measure.map_map (Finset.measurable_restrict I) (measurable_pi_iff.2 hBm')]
    exact (hB'.hasLaw I).map_eq
  have : ∀ I, IsFiniteMeasure (BrownianReal.projectiveFamily I) := fun I => by
    rw [← (hB.hasLaw I).map_eq]; infer_instance
  exact h1.unique h2

/-! ## The angle and the point of height one -/

lemma arg_cot {x : ℝ} (hx : x ∈ Ioo 0 π) : Complex.arg (Real.cot x + Complex.I) = x ∧ (Real.cot x + Complex.I : ℂ).im = 1 := by
  have hs : 0 < Real.sin x := Real.sin_pos_of_mem_Ioo hx
  refine ⟨?_, by simp [Complex.add_im, Complex.ofReal_im, -Complex.ofReal_cot]⟩
  have h : (Real.cot x + Complex.I : ℂ) = ((Real.sin x)⁻¹ : ℝ) * (Complex.cos x + Complex.sin x * Complex.I) := by
    have hs' : (Real.sin x : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [Real.cot_eq_cos_div_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast at hs' ⊢
    field_simp
  rw [h, Complex.arg_real_mul _ (inv_pos.2 hs), Complex.arg_cos_add_sin_mul_I ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩]

variable {κ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

lemma hitProb_eq_dist (hG : Good P B) (hκ0 : 0 < κ) (hκ8 : κ < 8) {x : ℝ} (hx : x ∈ Ioo 0 π) (r : ℝ) :
    hitProb κ P B x r = P.real {ω | infDist (Real.cot x + Complex.I) (QuantumZipper.sleTrace κ B ω '' Ici 0) < r} := by
  obtain ⟨h1, h2⟩ := arg_cot hx
  have h3 := hit_scale hG hκ0 hκ8 (w := Real.cot x + Complex.I) (by rw [h2]; exact one_pos) r
  rw [h1, real_hit hG hκ0 hκ8, h2, mul_one] at h3
  exact h3.symm

/-- A shift of the angle is a change of the radius. -/
lemma hitProb_shift (hG : Good P B) (hκ0 : 0 < κ) (hκ8 : κ < 8) {x x' : ℝ} (hx : x ∈ Ioo 0 π) (hx' : x' ∈ Ioo 0 π)
    {r h : ℝ} (hh : |Real.cot x - Real.cot x'| ≤ h) : hitProb κ P B x r ≤ hitProb κ P B x' (r + h) := by
  rw [hitProb_eq_dist hG hκ0 hκ8 hx, hitProb_eq_dist hG hκ0 hκ8 hx']
  refine measureReal_mono (fun ω hω => ?_)
  refine lt_of_le_of_lt (infDist_le_infDist_add_dist (y := (Real.cot x + Complex.I : ℂ))) ?_
  refine add_lt_add_of_lt_of_le hω ?_
  rw [dist_eq_norm, add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact hh

/-- The two-sided estimate. -/
lemma two_sided (hG : Good P B) (hκ0 : 0 < κ) (hκ8 : κ < 8) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), Good P B → ∀ r x : ℝ, 0 < r → r < 1 / 2 → x ∈ Ioo 0 π →
        c ≤ F κ P B r x ∧ F κ P B r x ≤ C := by
  obtain ⟨c, C, hc, hC, h⟩ := IGBlueprint.Lib.ExtBeffara.one_point hκ0 hκ8
  refine ⟨c, C, hc, hC, fun {Ω} _ P _ B hG r x hr hr2 hx => ?_⟩
  obtain ⟨h1, h2⟩ := arg_cot hx
  have hs : 0 < Real.sin x := Real.sin_pos_of_mem_Ioo hx
  have h3 := h P B hG.brownian (Real.cot x + Complex.I) (show (0 : ℝ) < _ by rw [h2]; exact one_pos) r hr
    (by rw [h2]; exact hr2)
  rw [h1, h2, div_one] at h3
  have hD : 0 < r ^ (1 - κ / 8) * Real.sin x ^ (8 / κ - 1) :=
    mul_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hs _)
  have hm : P.real {ω | infDist (Real.cot x + Complex.I) (QuantumZipper.sleTrace κ B ω '' Ici 0) < r} =
      hitProb κ P B x r := (hitProb_eq_dist hG hκ0 hκ8 hx r).symm
  have h4 := ENNReal.toReal_mono (measure_ne_top _ _) h3.1
  have h5 := ENNReal.toReal_le_of_le_ofReal
    (show 0 ≤ C * r ^ (1 - κ / 8) * Real.sin x ^ (8 / κ - 1) by
      rw [mul_assoc]; exact mul_nonneg hC.le hD.le) h3.2
  rw [ENNReal.toReal_ofReal (by rw [mul_assoc]; exact mul_nonneg hc.le hD.le)] at h4
  rw [← measureReal_def, hm] at h4 h5
  unfold F
  rw [le_div_iff₀ hD, div_le_iff₀ hD]
  exact ⟨by rwa [← mul_assoc], by rwa [← mul_assoc]⟩

/-! ## The invariant law near the ends -/

lemma tiltLaw_small (hκ0 : 0 < κ) (hκ4 : κ < 4) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → IsProbabilityMeasure (tiltLaw κ) →
      (tiltLaw κ).real {x | Real.sin x < τ} ≤ Z * τ ^ 2 := by
  set μ : Measure ℝ := IGBlueprint.weight (volume.restrict (Ioo 0 π)) fun x => Real.sin x ^ (8 / κ) with hμ
  refine ⟨((μ univ)⁻¹).toReal * π + 1, by positivity, fun τ hτ hτ1 hprob => ?_⟩
  have h2 : (2 : ℝ) ≤ 8 / κ := by rw [le_div_iff₀ hκ0]; linarith
  have hS : MeasurableSet {x : ℝ | Real.sin x < τ} := measurableSet_lt Real.continuous_sin.measurable measurable_const
  have hinv : (μ univ)⁻¹ ≠ ⊤ := by
    intro htop
    have h1 : (tiltLaw κ) univ = 1 := measure_univ
    have h3 : tiltLaw κ = (μ univ)⁻¹ • μ := rfl
    rw [h3, Measure.smul_apply, smul_eq_mul, htop] at h1
    have h4 : μ univ = 0 := ENNReal.inv_eq_top.1 htop
    rw [h4, mul_zero] at h1
    exact zero_ne_one h1
  have h1 : μ {x | Real.sin x < τ} ≤ ENNReal.ofReal (τ ^ 2 * π) := by
    rw [hμ, IGBlueprint.weight, withDensity_apply _ hS, Measure.restrict_restrict hS]
    refine (setLIntegral_mono (g := fun _ => ENNReal.ofReal (τ ^ 2)) measurable_const fun x hx => ?_).trans ?_
    · have hs : 0 ≤ Real.sin x := (Real.sin_pos_of_mem_Ioo hx.2).le
      refine ENNReal.ofReal_le_ofReal ?_
      refine (Real.rpow_le_rpow hs (le_of_lt hx.1) (by positivity)).trans ?_
      refine (Real.rpow_le_rpow_of_exponent_ge hτ hτ1 h2).trans_eq ?_
      exact Real.rpow_two τ
    · rw [setLIntegral_const, ENNReal.ofReal_mul (sq_nonneg τ)]
      gcongr
      refine (measure_mono inter_subset_right).trans_eq ?_
      rw [Real.volume_Ioo, sub_zero]
  have h3 : (tiltLaw κ) {x | Real.sin x < τ} ≤ (μ univ)⁻¹ * ENNReal.ofReal (τ ^ 2 * π) := by
    change ((μ univ)⁻¹ • μ) _ ≤ _
    rw [Measure.smul_apply, smul_eq_mul]
    gcongr
  have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top hinv ENNReal.ofReal_ne_top) h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h4
  rw [measureReal_def]
  refine h4.trans ?_
  nlinarith [sq_nonneg τ]

/-! ## The mean under the invariant law -/

/-- The mean of `F(r, ·)` under the invariant law. -/
def q (κ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (r : ℝ) : ℝ :=
  ∫ x, F κ P B r x ∂tiltLaw κ

lemma tiltLaw_ae (κ : ℝ) : ∀ᵐ x ∂tiltLaw κ, x ∈ Ioo 0 π := by
  have h : tiltLaw κ ≪ volume.restrict (Ioo (0 : ℝ) π) :=
    (Measure.smul_absolutelyContinuous).trans (withDensity_absolutelyContinuous _ _)
  exact h.ae_le (ae_restrict_mem measurableSet_Ioo)

end Rate

open Restart Rate in
set_option maxHeartbeats 6000000 in
/-- **The one-point estimate with a rate**, from the tilt identity, the contraction of two tilted angles with the same noise,
a coupling of the tilted angle with a stationary copy, and the restart. -/
theorem one_point_rate_of_coupling {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 4)
    (htilt : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ z : ℂ, 0 < z.im →
      ∀ {Ω' : Type} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q] (W θ : ℝ≥0 → Ω' → ℝ),
      IsTiltedAngle κ (Complex.arg z) Q W θ → ∀ (s : ℝ≥0) (A : Set ℝ), MeasurableSet A →
      P (angleEvent κ B z s A) =
        ENNReal.ofReal (Real.exp (-(4 / κ - 1 / 2) * s) * Real.sin (Complex.arg z) ^ (8 / κ - 1)) *
          ∫⁻ ω in {ω | θ s ω ∈ A}, ENNReal.ofReal (Real.sin (θ s ω) ^ (1 - 8 / κ)) ∂Q)
    (hmono : ∀ (W θ θ' : ℝ≥0 → ℝ), TiltEq κ W θ → TiltEq κ W θ' → θ 0 ≤ θ' 0 → ∀ s : ℝ≥0,
      θ s ≤ θ' s ∧ θ' s - θ s ≤ Real.exp (-(4 / κ) * s) * (θ' 0 - θ 0))
    (hstat : ∀ x : ℝ, x ∈ Ioo 0 π → ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω')
      (_ : IsProbabilityMeasure Q) (W θ Y : ℝ≥0 → Ω' → ℝ), IsTiltedAngle κ x Q W θ ∧ (∀ s, Measurable (Y s)) ∧
        (∀ᵐ ω ∂Q, TiltEq κ (fun s => W s ω) fun s => Y s ω) ∧ ∀ s, Q.map (Y s) = tiltLaw κ)
    (hres : RestartSandwich κ) :
    ∃ c C β : ℝ, 0 < c ∧ 0 < C ∧ 0 < β ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ z : ℂ, 0 < z.im → ∀ ε : ℝ, 0 < ε → ε < z.im / 2 →
      |P.real {ω | infDist z (QuantumZipper.sleTrace κ B ω '' Ici 0) < ε} -
          c * ((ε / z.im) ^ (1 - κ / 8) * Real.sin (Complex.arg z) ^ (8 / κ - 1))| ≤
        C * ((ε / z.im) ^ (1 - κ / 8) * Real.sin (Complex.arg z) ^ (8 / κ - 1)) * (ε / z.im) ^ β := by
  have hκ0 := hκ.1
  have hκ4 := hκ.2
  have hκ8 : κ < 8 := by linarith
  set d : ℝ := 1 - κ / 8 with hd
  set a : ℝ := 8 / κ - 1 with ha
  have hd0 : 0 < d := by rw [hd]; linarith
  have hd1 : d ≤ 1 := by rw [hd]; linarith
  have ha0 : 0 ≤ a := by
    have : (1 : ℝ) ≤ 8 / κ := by rw [le_div_iff₀ hκ0]; linarith
    rw [ha]; linarith
  obtain ⟨K, v0, hK, hv0, hsand⟩ := hres
  -- one Brownian motion with good paths
  obtain ⟨Ω0, mΩ0, P0, hP0, B0, hG0⟩ : ∃ (Ω0 : Type) (_ : MeasurableSpace Ω0) (P0 : Measure Ω0)
      (_ : IsProbabilityMeasure P0) (B0 : ℝ≥0 → Ω0 → ℝ), Good P0 B0 := by
    obtain ⟨Ω', mΩ, Q, hQ, W, θ, Y, hθ, -⟩ := hstat (π / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩
    obtain ⟨B2, hG, -⟩ := exists_good hθ.brownian κ
    exact ⟨Ω', mΩ, Q, hQ, B2, hG⟩
  -- the law of the stationary copy
  have hprob : IsProbabilityMeasure (tiltLaw κ) := by
    obtain ⟨Ω', mΩ, Q, hQ, W, θ, Y, -, hYm, -, hYlaw⟩ := hstat (π / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩
    rw [← hYlaw 0]
    exact (Measure.isProbabilityMeasure_map_iff (hYm 0).aemeasurable).mpr inferInstance
  obtain ⟨cB, CB, hcB, hCB, htwo⟩ := two_sided hG0 hκ0 hκ8
  obtain ⟨Z, hZ, hsmall⟩ := tiltLaw_small hκ0 hκ4
  have htwo0 := fun r x hr hr2 hx => htwo P0 B0 hG0 r x hr hr2 hx
  have hFm : ∀ r, Measurable fun x => F κ P0 B0 r x := by
    intro r
    exact (measurable_hitProb hG0 hκ0 hκ8 r).div
      (measurable_const.mul (Real.continuous_sin.measurable.pow_const _))
  have hF0 : ∀ r x, 0 < r → x ∈ Ioo 0 π → 0 ≤ F κ P0 B0 r x := fun r x hr hx =>
    div_nonneg measureReal_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _)
      (Real.rpow_nonneg (Real.sin_pos_of_mem_Ioo hx).le _))
  have hFint : ∀ r, 0 < r → r < 1 / 2 → Integrable (fun x => F κ P0 B0 r x) (tiltLaw κ) := by
    intro r hr hr2
    refine Integrable.of_bound (hFm r).aestronglyMeasurable CB ?_
    filter_upwards [tiltLaw_ae κ] with x hx
    rw [Real.norm_of_nonneg (hF0 r x hr hx)]
    exact (htwo0 r x hr hr2 hx).2
  have hqb : ∀ r, 0 < r → r < 1 / 2 → cB ≤ q κ P0 B0 r ∧ q κ P0 B0 r ≤ CB := by
    intro r hr hr2
    constructor
    · have h := integral_mono_ae (integrable_const cB) (hFint r hr hr2) (by
        filter_upwards [tiltLaw_ae κ] with x hx using (htwo0 r x hr hr2 hx).1)
      simpa [q] using h
    · have h := integral_mono_ae (hFint r hr hr2) (integrable_const CB) (by
        filter_upwards [tiltLaw_ae κ] with x hx using (htwo0 r x hr hr2 hx).2)
      simpa [q] using h
  -- the sandwich for `F`
  have hS : ∀ y ∈ Ioo 0 π, ∀ {Ω' : Type} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
      (W θ : ℝ≥0 → Ω' → ℝ), IsTiltedAngle κ y Q W θ → ∀ (s : ℝ≥0) (v : ℝ), 0 < v → v ≤ v0 → K * v ≤ 1 / 2 →
      v ≤ 1 / 4 →
      (1 - K * v) ^ d * ∫ ω, F κ P0 B0 (v * (1 - K * v)) (θ s ω) ∂Q ≤
          F κ P0 B0 (v * Real.exp (-(4 / κ * s))) y ∧
        F κ P0 B0 (v * Real.exp (-(4 / κ * s))) y ≤
          (1 + K * v) ^ d * ∫ ω, F κ P0 B0 (v * (1 + K * v)) (θ s ω) ∂Q := by
    intro y hy Ω' _ Q _ W θ hθ s v hv hvv hKv hv4
    set ρ : ℝ := v * Real.exp (-(4 / κ * s)) with hρ
    have hρ0 : 0 < ρ := mul_pos hv (Real.exp_pos _)
    have hsy : 0 < Real.sin y := Real.sin_pos_of_mem_Ioo hy
    obtain ⟨harg, him⟩ := arg_cot hy
    set z : ℂ := Real.cot y + Complex.I with hz
    have hz0 : 0 < z.im := by rw [him]; exact one_pos
    obtain ⟨-, hall⟩ := hsand P0 B0 hG0.brownian
    obtain ⟨Θ, A, hΘ, hA, hlaw, hsw⟩ := hall z hz0 s
    have hvρ : v = ρ / z.im * Real.exp (4 / κ * s) := by
      rw [him, div_one, hρ, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hsw' := hsw ρ hρ0 v hvρ hvv
    set k : ℝ := Real.exp (-(4 / κ - 1 / 2) * s) * Real.sin y ^ a with hk
    have hk0 : 0 ≤ k := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hsy.le _)
    set D : Ω' → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.sin (θ s ω) ^ (1 - 8 / κ)) with hD
    have hDm : Measurable D := ((Real.continuous_sin.measurable.comp (hθ.measurable s)).pow_const _).ennreal_ofReal
    have hmeas : (P0.restrict A).map Θ = ENNReal.ofReal k • (Q.withDensity D).map (θ s) := by
      ext E hE
      have ht := htilt P0 B0 hG0.brownian z hz0 Q W θ (by rw [harg]; exact hθ) s E hE
      rw [harg] at ht
      rw [Measure.map_apply hΘ hE, Measure.restrict_apply (hΘ hE), inter_comm, ← hlaw E hE, ht,
        Measure.smul_apply, smul_eq_mul, Measure.map_apply (hθ.measurable s) hE,
        withDensity_apply _ (hθ.measurable s hE)]
      rfl
    have hθmem : ∀ᵐ ω ∂Q, θ s ω ∈ Ioo 0 π := by
      filter_upwards [hθ.equation] with ω hω using hω.2.1 s
    have trans : ∀ w : ℝ, 0 < w →
        ∫ ω in A, hitProb κ P0 B0 (Θ ω) w ∂P0 = k * w ^ d * ∫ ω, F κ P0 B0 w (θ s ω) ∂Q := by
      intro w hw
      have hm := measurable_hitProb hG0 hκ0 hκ8 (P := P0) (B := B0) w
      have h1 : ∫ ω in A, hitProb κ P0 B0 (Θ ω) w ∂P0 = ∫ x, hitProb κ P0 B0 x w ∂((P0.restrict A).map Θ) :=
        (integral_map hΘ.aemeasurable hm.aestronglyMeasurable).symm
      rw [h1, hmeas, integral_smul_measure, ENNReal.toReal_ofReal hk0,
        integral_map (hθ.measurable s).aemeasurable hm.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hDm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
        smul_eq_mul, mul_assoc k (w ^ d), ← integral_const_mul (w ^ d)]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hθmem] with ω hω
      have hs : 0 < Real.sin (θ s ω) := Real.sin_pos_of_mem_Ioo hω
      have hsa : 0 < Real.sin (θ s ω) ^ a := Real.rpow_pos_of_pos hs _
      have hwd : 0 < w ^ d := Real.rpow_pos_of_pos hw _
      have hneg : Real.sin (θ s ω) ^ (1 - 8 / κ) = (Real.sin (θ s ω) ^ a)⁻¹ := by
        rw [← Real.rpow_neg hs.le, ha, neg_sub]
      simp only [hD, smul_eq_mul]
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hs.le _), hneg]
      unfold F
      rw [← hd, ← ha]
      field_simp
    have hPz : P0.real {ω | infDist z (QuantumZipper.sleTrace κ B0 ω '' Ici 0) < ρ} =
        ρ ^ d * Real.sin y ^ a * F κ P0 B0 ρ y := by
      rw [← hitProb_eq_dist hG0 hκ0 hκ8 hy ρ]
      unfold F
      rw [← hd, ← ha]
      have h1 : 0 < ρ ^ d * Real.sin y ^ a :=
        mul_pos (Real.rpow_pos_of_pos hρ0 _) (Real.rpow_pos_of_pos hsy _)
      rw [mul_div_cancel₀ _ h1.ne']
    have hpow : ∀ u : ℝ, 0 ≤ u → k * (v * u) ^ d = ρ ^ d * Real.sin y ^ a * u ^ d := by
      intro u hu
      have h1 : Real.exp (-(4 / κ - 1 / 2) * s) = Real.exp (-(4 / κ * s)) ^ d := by
        rw [← Real.exp_mul]
        congr 1
        rw [hd]; field_simp; ring
      rw [hk, h1, Real.mul_rpow hv.le hu, hρ, Real.mul_rpow hv.le (Real.exp_pos _).le]
      ring
    have hD0 : 0 < ρ ^ d * Real.sin y ^ a :=
      mul_pos (Real.rpow_pos_of_pos hρ0 _) (Real.rpow_pos_of_pos hsy _)
    have h1m : 0 < 1 - K * v := by linarith
    have h1p : 0 < 1 + K * v := by have := mul_pos hK hv; linarith
    rw [trans _ (mul_pos hv h1m), trans _ (mul_pos hv h1p), hPz, hpow _ h1m.le, hpow _ h1p.le, mul_assoc,
      mul_assoc (ρ ^ d * Real.sin y ^ a)] at hsw'
    exact ⟨le_of_mul_le_mul_left hsw'.1 hD0, le_of_mul_le_mul_left hsw'.2 hD0⟩
  -- the coupling and the shift of the angle
  have hC : ∀ y ∈ Ioo 0 π, ∀ (s : ℝ≥0) (τ : ℝ), 0 < τ → τ ≤ 1 → π * Real.exp (-(4 / κ) * s) ≤ τ / 2 →
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (_ : IsProbabilityMeasure Q) (W θ Y : ℝ≥0 → Ω' → ℝ),
        IsTiltedAngle κ y Q W θ ∧ Measurable (Y s) ∧ Q.map (Y s) = tiltLaw κ ∧
          ∀ᵐ ω ∂Q, θ s ω ∈ Ioo 0 π ∧ Y s ω ∈ Ioo 0 π ∧ (τ ≤ Real.sin (Y s ω) →
            |Real.cot (θ s ω) - Real.cot (Y s ω)| ≤ 4 * (π * Real.exp (-(4 / κ) * s)) / τ ^ 2 ∧
            Real.sin (Y s ω) * (1 - π * Real.exp (-(4 / κ) * s) / τ) ≤ Real.sin (θ s ω) ∧
            Real.sin (θ s ω) ≤ Real.sin (Y s ω) * (1 + π * Real.exp (-(4 / κ) * s) / τ)) := by
    intro y hy s τ hτ hτ1 hη
    obtain ⟨Ω', mΩ, Q, hQ, W, θ, Y, hθ, hYm, hYeq, hYlaw⟩ := hstat y hy
    refine ⟨Ω', mΩ, Q, hQ, W, θ, Y, hθ, hYm s, hYlaw s, ?_⟩
    filter_upwards [hθ.equation, hYeq] with ω h1 h2
    have m1 := h1.2.1 s
    have m2 := h2.2.1 s
    refine ⟨m1, m2, fun hsinY => ?_⟩
    set x := θ s ω
    set x' := Y s ω
    set η : ℝ := π * Real.exp (-(4 / κ) * s) with hηd
    have hη0 : 0 ≤ η := by positivity
    have hdiff : |x - x'| ≤ η := by
      have h0 : ∀ u v : ℝ, u ∈ Ioo 0 π → v ∈ Ioo 0 π → u ≤ v →
          Real.exp (-(4 / κ) * s) * (v - u) ≤ η := by
        intro u v hu hv huv
        rw [hηd, mul_comm π]
        exact mul_le_mul_of_nonneg_left (by linarith [hu.1, hv.2]) (Real.exp_pos _).le
      rcases le_total (θ 0 ω) (Y 0 ω) with h | h
      · have h3 := hmono _ _ _ h1 h2 h s
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h3.1)]
        exact h3.2.trans (h0 _ _ (h1.2.1 0) (h2.2.1 0) h)
      · have h3 := hmono _ _ _ h2 h1 h s
        rw [abs_of_nonneg (sub_nonneg.2 h3.1)]
        exact h3.2.trans (h0 _ _ (h2.2.1 0) (h1.2.1 0) h)
    have hsin : ∀ t ∈ uIcc x x', τ / 2 ≤ Real.sin t := by
      intro t ht
      have h3 : |t - x'| ≤ η := by
        rw [abs_sub_comm]
        exact (abs_sub_right_of_mem_uIcc ht).trans (by rw [abs_sub_comm]; exact hdiff)
      have h4 := (abs_le.1 ((abs_sin_sub_le t x').trans h3)).1
      linarith
    have h5 := abs_le.1 ((abs_sin_sub_le x x').trans hdiff)
    have h6 : η ≤ Real.sin x' * (η / τ) := by
      rw [← mul_div_assoc, le_div_iff₀ hτ, mul_comm η]
      exact mul_le_mul_of_nonneg_right hsinY hη0
    refine ⟨?_, by linarith [h5.1], by linarith [h5.2]⟩
    refine (cot_sub_le hτ hsin).trans ?_
    rw [show 4 * η / τ ^ 2 = 4 / τ ^ 2 * η by ring]
    exact mul_le_mul_of_nonneg_left hdiff (by positivity)
  -- comparison of `F(ρ, y)` with the mean at a given radius
  set r0 : ℝ := min (min (min v0 (1 / (8 * K))) (1 / 8)) 1 with hr0
  have hr00 : 0 < r0 := lt_min (lt_min (lt_min hv0 (by positivity)) (by norm_num)) one_pos
  have hr0v : r0 ≤ v0 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr0K : K * r0 ≤ 1 / 8 := by
    have h1 := mul_le_mul_of_nonneg_left
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right v0 (1 / (8 * K)))) : r0 ≤ 1 / (8 * K)) hK.le
    exact h1.trans_eq (by field_simp)
  have hr08 : r0 ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  set r1 : ℝ := min (r0 / 2) (1 / (1 + a)) with hr1
  have hr10 : 0 < r1 := lt_min (by positivity) (by positivity)
  set a' : ℝ := 2 * a * Real.exp a / 32 with ha'
  have ha'0 : 0 ≤ a' := by positivity
  set L : ℝ := K + 1 / 4 + a' with hL
  have hL0 : 0 ≤ L := by positivity
  set M : ℝ := CB * (L * Real.exp L + 2 * Z + 2 * K + 1 / 8 + a / 32) with hM
  have hM0 : 0 < M := by
    have h1 : 0 < L * Real.exp L + 2 * Z + 2 * K + 1 / 8 + a / 32 := by
      have := mul_nonneg hL0 (Real.exp_pos L).le
      linarith
    exact mul_pos hCB h1
  have hP : ∀ r : ℝ, 0 < r → r ≤ r1 → ∀ ρ : ℝ, 0 < ρ → ρ ≤ r ^ 4 / (64 * π) → ∀ y ∈ Ioo 0 π,
      |F κ P0 B0 ρ y - q κ P0 B0 r| ≤ M * r := by
    intro r hr hrr ρ hρ hρr y hy
    have hr2 : r ≤ r0 / 2 := hrr.trans (min_le_left _ _)
    have hr08' : r ≤ 1 / 16 := by linarith
    have hr1' : r ≤ 1 := by linarith
    have har : a * r ≤ 1 := by
      have h1 : r ≤ 1 / (1 + a) := hrr.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    have hKr : K * r ≤ 1 / 16 := by
      have := mul_le_mul_of_nonneg_left hr2 hK.le
      linarith
    have hρ4 : π * ρ ≤ r ^ 4 / 64 := by
      have h1 := (le_div_iff₀ (show (0 : ℝ) < 64 * π by positivity)).1 hρr
      linarith
    have hr4 : r ^ 4 ≤ r / 512 := by
      have h1 : r ^ 3 ≤ (1 / 16) ^ 3 := pow_le_pow_left₀ hr.le hr08' 3
      have h2 := mul_le_mul_of_nonneg_left h1 hr.le
      linarith
    have hρr2 : ρ ≤ r / 2 := by
      have h1 : ρ ≤ π * ρ := le_mul_of_one_le_left hρ.le (by linarith [Real.pi_gt_three])
      linarith
    set τ : ℝ := √r with hτ
    have hτ0 : 0 < τ := Real.sqrt_pos.2 hr
    have hτ2 : τ ^ 2 = r := Real.sq_sqrt hr.le
    have hτ1 : τ ≤ 1 := by rw [hτ]; exact Real.sqrt_le_one.2 hr1'
    have hrτ : r ≤ τ := by
      have h1 := mul_le_mul_of_nonneg_left hτ1 hτ0.le
      linarith
    have hq := hqb r hr (by linarith)
    have hq0 : 0 ≤ q κ P0 B0 r := hcB.le.trans hq.1
    -- the facts for one restart radius `v ≥ r / 2`
    have key : ∀ v : ℝ, r / 2 ≤ v → ρ ≤ v → ∃ s : ℝ≥0, v * Real.exp (-(4 / κ * s)) = ρ ∧
        π * Real.exp (-(4 / κ) * s) = π * ρ / v ∧ π * ρ / v ≤ r ^ 3 / 32 := by
      intro v hv hρv
      have hv0' : 0 < v := by linarith
      have hlog : 0 ≤ Real.log (v / ρ) := Real.log_nonneg (by rw [le_div_iff₀ hρ]; linarith)
      set s : ℝ≥0 := (κ / 4 * Real.log (v / ρ)).toNNReal with hs
      have hsr : (s : ℝ) = κ / 4 * Real.log (v / ρ) := Real.coe_toNNReal _ (mul_nonneg (by positivity) hlog)
      have he : Real.exp (-(4 / κ * s)) = ρ / v := by
        have h1 : 4 / κ * (s : ℝ) = Real.log (v / ρ) := by rw [hsr]; field_simp
        rw [h1, Real.exp_neg, Real.exp_log (div_pos hv0' hρ), inv_div]
      refine ⟨s, by rw [he]; field_simp, by rw [neg_mul, he]; ring, ?_⟩
      rw [div_le_iff₀ hv0']
      have h1 := mul_le_mul_of_nonneg_left hv (pow_nonneg hr.le 3)
      linarith [pow_nonneg hr.le 4]
    have hsmallη : ∀ η : ℝ, η ≤ r ^ 3 / 32 → η ≤ τ / 2 ∧ η / τ ≤ r / 32 := by
      intro η hη
      have h1 : r ^ 3 ≤ r ^ 2 := pow_le_pow_of_le_one hr.le hr1' (by norm_num)
      have h2 : r ^ 2 ≤ r := sq_le hr.le hr1'
      refine ⟨by linarith, ?_⟩
      rw [div_le_iff₀ hτ0]
      have h3 := mul_le_mul_of_nonneg_left hrτ hr.le
      linarith
    -- the bad set
    have hbad : ∀ {Ω' : Type} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q] (Y : Ω' → ℝ),
        Measurable Y → Q.map Y = tiltLaw κ →
        ∫ ω, F κ P0 B0 r (Y ω) ∂Q = q κ P0 B0 r ∧ Integrable (fun ω => F κ P0 B0 r (Y ω)) Q ∧
          Q.real {ω | Real.sin (Y ω) < τ} ≤ Z * r := by
      intro Ω' _ Q _ Y hY hlaw
      refine ⟨?_, ?_, ?_⟩
      · rw [q, ← hlaw, integral_map hY.aemeasurable (hFm r).aestronglyMeasurable]
      · have h := hFint r hr (by linarith)
        rw [← hlaw] at h
        exact h.comp_measurable hY
      · have h := hsmall τ hτ0 hτ1 hprob
        rw [← hlaw, map_measureReal_apply hY
          (measurableSet_lt Real.continuous_sin.measurable measurable_const), hτ2] at h
        exact h
    have hupper : F κ P0 B0 ρ y - q κ P0 B0 r ≤ M * r := by
      -- the radius before the restart
      obtain ⟨v, ⟨hv1, hv2⟩, hvr⟩ : ∃ v ∈ Icc (r / 2) r, v * (1 + K * v) + 4 * π * ρ / (v * r) = r := by
        have hc : ContinuousOn (fun v : ℝ => v * (1 + K * v) + 4 * π * ρ / (v * r)) (Icc (r / 2) r) := by
          refine ContinuousOn.add (by fun_prop) (continuousOn_const.div (by fun_prop) fun v hv => ?_)
          have : 0 < v := by linarith [hv.1]
          positivity
        refine intermediate_value_Icc (by linarith) hc ⟨?_, ?_⟩
        · have h1 : 4 * π * ρ / (r / 2 * r) ≤ r / 8 := by
            rw [div_le_iff₀ (by positivity)]
            linarith [mul_le_mul_of_nonneg_left (show r ≤ 1 / 16 from hr08') (pow_nonneg hr.le 3), pow_pos hr 3]
          have h2 := mul_le_mul_of_nonneg_left hKr hr.le
          show r / 2 * (1 + K * (r / 2)) + 4 * π * ρ / (r / 2 * r) ≤ r
          linarith
        · have h1 : 0 ≤ 4 * π * ρ / (r * r) := by positivity
          have h2 : 0 ≤ K * r * r := by positivity
          show r ≤ r * (1 + K * r) + 4 * π * ρ / (r * r)
          linarith
      have hv0' : 0 < v := by linarith
      obtain ⟨s, hs1, hs2, hs3⟩ := key v hv1 (hρr2.trans hv1)
      set η : ℝ := π * ρ / v with hη
      obtain ⟨hη1, hη2⟩ := hsmallη η hs3
      set h : ℝ := 4 * π * ρ / (v * r) with hh
      have hh0 : 0 ≤ h := by positivity
      have hhr : h ≤ r ^ 2 / 8 := by
        rw [hh, div_le_iff₀ (by positivity)]
        have h1 := mul_le_mul_of_nonneg_left hv1 (pow_nonneg hr.le 3)
        linarith
      have h4η : 4 * η / τ ^ 2 = h := by rw [hτ2, hη, hh]; field_simp
      have hKv0 : 0 ≤ K * v := (mul_pos hK hv0').le
      have hKv : K * v ≤ 1 / 16 := (mul_le_mul_of_nonneg_left hv2 hK.le).trans hKr
      set w : ℝ := v * (1 + K * v) with hw
      have hwv : v ≤ w := le_mul_of_one_le_right hv0'.le (by linarith)
      have hw0 : 0 < w := hv0'.trans_le hwv
      have hwr : w + h = r := hvr
      have hw2 : w < 1 / 2 := by linarith
      obtain ⟨Ω', mΩ, Q, hQ, W, θ, Y, hθ, hYm, hYlaw, hae⟩ := hC y hy s τ hτ0 hτ1 (by rw [hs2]; exact hη1)
      have hsand' := (hS y hy Q W θ hθ s v hv0' (by linarith) (by linarith) (by linarith)).2
      rw [hs1, ← hw] at hsand'
      obtain ⟨hint, hintg, hbadm⟩ := hbad Q (Y s) hYm hYlaw
      set e : ℝ := η / τ with he
      have he0 : 0 ≤ e := by positivity
      have he2 : e ≤ 1 / 2 := by linarith
      set k : ℝ := (r / w) ^ d * ((1 - e) ^ a)⁻¹ with hk
      have h1e : 0 < 1 - e := by linarith
      have hk0 : 0 ≤ k := mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (inv_nonneg.2 (Real.rpow_nonneg h1e.le _))
      set bad : Set Ω' := {ω | Real.sin (Y s ω) < τ} with hbaddef
      have hbadS : MeasurableSet bad :=
        measurableSet_lt (Real.continuous_sin.measurable.comp hYm) measurable_const
      have hpt : ∀ᵐ ω ∂Q, F κ P0 B0 w (θ s ω) ≤ k * F κ P0 B0 r (Y s ω) + bad.indicator (fun _ => CB) ω := by
        filter_upwards [hae] with ω hω
        obtain ⟨m1, m2, hgood⟩ := hω
        by_cases hb : ω ∈ bad
        · rw [indicator_of_mem hb]
          have := (htwo0 w _ hw0 hw2 m1).2
          have := mul_nonneg hk0 (hF0 r _ hr m2)
          linarith
        rw [indicator_of_notMem hb, add_zero]
        have hsY : τ ≤ Real.sin (Y s ω) := not_lt.1 hb
        obtain ⟨hcot, hlo, -⟩ := hgood hsY
        rw [hs2, h4η] at hcot
        rw [hs2, ← he] at hlo
        have hsθ : 0 < Real.sin (θ s ω) := Real.sin_pos_of_mem_Ioo m1
        have hsY' : 0 < Real.sin (Y s ω) := Real.sin_pos_of_mem_Ioo m2
        have h1 := hitProb_shift hG0 hκ0 hκ8 (P := P0) (B := B0) m1 m2 (r := w) hcot
        rw [hwr] at h1
        have h2 : Real.sin (Y s ω) ^ a * (1 - e) ^ a ≤ Real.sin (θ s ω) ^ a := by
          rw [← Real.mul_rpow hsY'.le h1e.le]
          exact Real.rpow_le_rpow (mul_nonneg hsY'.le h1e.le) hlo ha0
        have hwd : 0 < w ^ d := Real.rpow_pos_of_pos hw0 _
        have hrd : 0 < r ^ d := Real.rpow_pos_of_pos hr _
        have hsya : 0 < Real.sin (Y s ω) ^ a := Real.rpow_pos_of_pos hsY' _
        have hea : 0 < (1 - e) ^ a := Real.rpow_pos_of_pos h1e _
        have h3 : F κ P0 B0 w (θ s ω) ≤ hitProb κ P0 B0 (Y s ω) r / (w ^ d * (Real.sin (Y s ω) ^ a * (1 - e) ^ a)) := by
          unfold F
          rw [← hd, ← ha]
          exact div_le_div₀ measureReal_nonneg h1 (mul_pos hwd (mul_pos hsya hea))
            (mul_le_mul_of_nonneg_left h2 hwd.le)
        refine h3.trans_eq ?_
        rw [hk, Real.div_rpow hr.le hw0.le]
        unfold F
        rw [← hd, ← ha]
        field_simp <;> ring
      have hint1 : Integrable (fun ω => F κ P0 B0 w (θ s ω)) Q := by
        refine Integrable.of_bound ((hFm w).comp (hθ.measurable s)).aestronglyMeasurable CB ?_
        filter_upwards [hae] with ω hω
        rw [Real.norm_of_nonneg (hF0 w _ hw0 hω.1)]
        exact (htwo0 w _ hw0 hw2 hω.1).2
      have hI : ∫ ω, F κ P0 B0 w (θ s ω) ∂Q ≤ k * q κ P0 B0 r + CB * (Z * r) := by
        have h1 := integral_mono_ae hint1 ((hintg.const_mul k).add ((integrable_const CB).indicator hbadS)) hpt
        rw [integral_add' (hintg.const_mul k) ((integrable_const CB).indicator hbadS), integral_const_mul,
          integral_indicator_const CB hbadS, hint, smul_eq_mul, mul_comm (Q.real bad)] at h1
        exact h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left hbadm hCB.le) _)
      -- the factors
      have hrw : (r / w) ^ d ≤ 1 + r / 4 := by
        have h1 : r / w = 1 + h / w := by rw [← hwr]; field_simp <;> ring
        have h2 : h / w ≤ r / 4 := by
          rw [div_le_iff₀ hw0]
          have h3 := mul_le_mul_of_nonneg_left (hv1.trans hwv) hr.le
          linarith
        rw [h1]
        exact (pow_le_one_add (div_nonneg hh0 hw0.le) hd1).trans (by linarith)
      have hie : ((1 - e) ^ a)⁻¹ ≤ 1 + a' * r := by
        refine (inv_pow_le ha0 he0 he2).trans ?_
        have h1 := mul_le_mul_of_nonneg_left hη2 (show 0 ≤ 2 * a * Real.exp a by positivity)
        rw [ha']
        linarith only [h1, show 2 * a * Real.exp a * (r / 32) = 2 * a * Real.exp a / 32 * r by ring]
      have hKvd : (1 + K * v) ^ d ≤ 1 + K * r :=
        (pow_le_one_add hKv0 hd1).trans (by linarith [mul_le_mul_of_nonneg_left hv2 hK.le])
      have hprod : (1 + K * v) ^ d * k ≤ 1 + L * Real.exp L * r := by
        have h1 : (1 + K * v) ^ d * k ≤ Real.exp (K * r) * (Real.exp (r / 4) * Real.exp (a' * r)) := by
          rw [hk]
          refine mul_le_mul (hKvd.trans (by linarith [Real.add_one_le_exp (K * r)]))
            (mul_le_mul (hrw.trans (by linarith [Real.add_one_le_exp (r / 4)]))
              (hie.trans (by linarith [Real.add_one_le_exp (a' * r)]))
              (inv_nonneg.2 (Real.rpow_nonneg h1e.le _)) (Real.exp_pos _).le) hk0 (Real.exp_pos _).le
        have h2 : Real.exp (K * r) * (Real.exp (r / 4) * Real.exp (a' * r)) = Real.exp (L * r) := by
          rw [← Real.exp_add, ← Real.exp_add, hL]; congr 1; ring
        have h3 : Real.exp (L * r) - 1 ≤ L * r * Real.exp (L * r) := by
          have h4 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(L * r))) (Real.exp_pos (L * r)).le
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h4
          linarith
        have h5 : Real.exp (L * r) ≤ Real.exp L := Real.exp_le_exp.2 (by
          have := mul_le_mul_of_nonneg_left hr1' hL0
          linarith)
        have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hL0 hr.le)
        linarith
      have hfin : F κ P0 B0 ρ y ≤ q κ P0 B0 r + (L * Real.exp L * r) * q κ P0 B0 r +
          (1 + K * v) ^ d * (CB * (Z * r)) := by
        have h1 := hsand'.trans (mul_le_mul_of_nonneg_left hI (Real.rpow_nonneg (by linarith) d))
        have h2 := mul_le_mul_of_nonneg_right hprod hq0
        linarith
      have h1 : (L * Real.exp L * r) * q κ P0 B0 r ≤ (L * Real.exp L * r) * CB :=
        mul_le_mul_of_nonneg_left hq.2 (mul_nonneg (mul_nonneg hL0 (Real.exp_pos _).le) hr.le)
      have h2 : (1 + K * v) ^ d * (CB * (Z * r)) ≤ 2 * (CB * (Z * r)) :=
        mul_le_mul_of_nonneg_right (hKvd.trans (by linarith)) (mul_nonneg hCB.le (mul_nonneg hZ.le hr.le))
      have h3 : 0 ≤ CB * (2 * K + 1 / 8 + a / 32) * r := by
        have : 0 ≤ 2 * K + 1 / 8 + a / 32 := by linarith
        exact mul_nonneg (mul_nonneg hCB.le this) hr.le
      have h4 : M * r = (L * Real.exp L * r) * CB + 2 * (CB * (Z * r)) + CB * (2 * K + 1 / 8 + a / 32) * r := by
        rw [hM]; ring
      linarith
    have hlower : q κ P0 B0 r - F κ P0 B0 ρ y ≤ M * r := by
      obtain ⟨v, ⟨hv1, hv2⟩, hvr⟩ : ∃ v ∈ Icc r (2 * r), v * (1 - K * v) - 4 * π * ρ / (v * r) = r := by
        have hc : ContinuousOn (fun v : ℝ => v * (1 - K * v) - 4 * π * ρ / (v * r)) (Icc r (2 * r)) := by
          refine ContinuousOn.sub (by fun_prop) (continuousOn_const.div (by fun_prop) fun v hv => ?_)
          have : 0 < v := hr.trans_le hv.1
          positivity
        refine intermediate_value_Icc (by linarith) hc ⟨?_, ?_⟩
        · have h1 : 0 ≤ 4 * π * ρ / (r * r) := by positivity
          have h2 : 0 ≤ K * r * r := by positivity
          show r * (1 - K * r) - 4 * π * ρ / (r * r) ≤ r
          linarith
        · have h1 : 4 * π * ρ / (2 * r * r) ≤ r / 8 := by
            rw [div_le_iff₀ (by positivity)]
            linarith [mul_le_mul_of_nonneg_left (show r ≤ 1 / 16 from hr08') (pow_nonneg hr.le 3), pow_pos hr 3]
          have h2 := mul_le_mul_of_nonneg_left hKr hr.le
          show r ≤ 2 * r * (1 - K * (2 * r)) - 4 * π * ρ / (2 * r * r)
          linarith
      have hv0' : 0 < v := hr.trans_le hv1
      have hρv : ρ ≤ v := (hρr2.trans (by linarith)).trans hv1
      obtain ⟨s, hs1, hs2, hs3⟩ := key v (by linarith) hρv
      set η : ℝ := π * ρ / v with hη
      obtain ⟨hη1, hη2⟩ := hsmallη η hs3
      set h : ℝ := 4 * π * ρ / (v * r) with hh
      have hh0 : 0 ≤ h := by positivity
      have hhr : h ≤ r ^ 2 / 8 := by
        rw [hh, div_le_iff₀ (by positivity)]
        have h1 := mul_le_mul_of_nonneg_left hv1 (pow_nonneg hr.le 3)
        linarith [pow_nonneg hr.le 4]
      have h4η : 4 * η / τ ^ 2 = h := by rw [hτ2, hη, hh]; field_simp
      have hKv0 : 0 ≤ K * v := (mul_pos hK hv0').le
      have hKv : K * v ≤ 1 / 8 := by
        have := mul_le_mul_of_nonneg_left hv2 hK.le
        linarith
      set w : ℝ := v * (1 - K * v) with hw
      have hw0 : 0 < w := mul_pos hv0' (by linarith)
      have hwv : w ≤ v := mul_le_of_le_one_right hv0'.le (by linarith)
      have hwr : r + h = w := by linarith
      have hw2 : w < 1 / 2 := by linarith
      obtain ⟨Ω', mΩ, Q, hQ, W, θ, Y, hθ, hYm, hYlaw, hae⟩ := hC y hy s τ hτ0 hτ1 (by rw [hs2]; exact hη1)
      have hsand' := (hS y hy Q W θ hθ s v hv0' (by linarith) (by linarith) (by linarith)).1
      rw [hs1, ← hw] at hsand'
      obtain ⟨hint, hintg, hbadm⟩ := hbad Q (Y s) hYm hYlaw
      set e : ℝ := η / τ with he
      have he0 : 0 ≤ e := by positivity
      set k : ℝ := (r / w) ^ d * ((1 + e) ^ a)⁻¹ with hk
      have h1e : 0 < 1 + e := by linarith
      have hrw0 : 0 < r / w := div_pos hr hw0
      have hrw1 : r / w ≤ 1 := by rw [div_le_one hw0]; linarith
      have hk0 : 0 ≤ k := mul_nonneg (Real.rpow_nonneg hrw0.le _)
        (inv_nonneg.2 (Real.rpow_nonneg h1e.le _))
      have hk1 : k ≤ 1 := by
        have h1 : (r / w) ^ d ≤ 1 := Real.rpow_le_one hrw0.le hrw1 hd0.le
        have h2 : ((1 + e) ^ a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) ha0)
        exact (mul_le_mul h1 h2 (inv_nonneg.2 (Real.rpow_nonneg h1e.le _)) zero_le_one).trans_eq (one_mul _)
      set bad : Set Ω' := {ω | Real.sin (Y s ω) < τ} with hbaddef
      have hbadS : MeasurableSet bad :=
        measurableSet_lt (Real.continuous_sin.measurable.comp hYm) measurable_const
      have hpt : ∀ᵐ ω ∂Q, k * F κ P0 B0 r (Y s ω) - bad.indicator (fun _ => CB) ω ≤ F κ P0 B0 w (θ s ω) := by
        filter_upwards [hae] with ω hω
        obtain ⟨m1, m2, hgood⟩ := hω
        by_cases hb : ω ∈ bad
        · rw [indicator_of_mem hb]
          have h1 := (htwo0 r _ hr (by linarith) m2).2
          have h2 := mul_le_mul hk1 h1 (hF0 r _ hr m2) zero_le_one
          have := hF0 w _ hw0 m1
          linarith
        rw [indicator_of_notMem hb, sub_zero]
        have hsY : τ ≤ Real.sin (Y s ω) := not_lt.1 hb
        obtain ⟨hcot, -, hhi⟩ := hgood hsY
        rw [hs2, h4η, abs_sub_comm] at hcot
        rw [hs2, ← he] at hhi
        have hsθ : 0 < Real.sin (θ s ω) := Real.sin_pos_of_mem_Ioo m1
        have hsY' : 0 < Real.sin (Y s ω) := Real.sin_pos_of_mem_Ioo m2
        have h1 := hitProb_shift hG0 hκ0 hκ8 (P := P0) (B := B0) m2 m1 (r := r) hcot
        rw [hwr] at h1
        have h2 : Real.sin (θ s ω) ^ a ≤ Real.sin (Y s ω) ^ a * (1 + e) ^ a := by
          rw [← Real.mul_rpow hsY'.le h1e.le]
          exact Real.rpow_le_rpow hsθ.le hhi ha0
        have hwd : 0 < w ^ d := Real.rpow_pos_of_pos hw0 _
        have hrd : 0 < r ^ d := Real.rpow_pos_of_pos hr _
        have hsya : 0 < Real.sin (Y s ω) ^ a := Real.rpow_pos_of_pos hsY' _
        have hsθa : 0 < Real.sin (θ s ω) ^ a := Real.rpow_pos_of_pos hsθ _
        have hea : 0 < (1 + e) ^ a := Real.rpow_pos_of_pos h1e _
        have h3 : hitProb κ P0 B0 (Y s ω) r / (w ^ d * (Real.sin (Y s ω) ^ a * (1 + e) ^ a)) ≤
            F κ P0 B0 w (θ s ω) := by
          unfold F
          rw [← hd, ← ha]
          exact div_le_div₀ measureReal_nonneg h1 (mul_pos hwd hsθa) (mul_le_mul_of_nonneg_left h2 hwd.le)
        refine le_trans (le_of_eq ?_) h3
        rw [hk, Real.div_rpow hr.le hw0.le]
        unfold F
        rw [← hd, ← ha]
        field_simp <;> ring
      have hint1 : Integrable (fun ω => F κ P0 B0 w (θ s ω)) Q := by
        refine Integrable.of_bound ((hFm w).comp (hθ.measurable s)).aestronglyMeasurable CB ?_
        filter_upwards [hae] with ω hω
        rw [Real.norm_of_nonneg (hF0 w _ hw0 hω.1)]
        exact (htwo0 w _ hw0 hw2 hω.1).2
      have hI : k * q κ P0 B0 r - CB * (Z * r) ≤ ∫ ω, F κ P0 B0 w (θ s ω) ∂Q := by
        have h1 := integral_mono_ae ((hintg.const_mul k).sub ((integrable_const CB).indicator hbadS)) hint1 hpt
        rw [integral_sub' (hintg.const_mul k) ((integrable_const CB).indicator hbadS), integral_const_mul,
          integral_indicator_const CB hbadS, hint, smul_eq_mul, mul_comm (Q.real bad)] at h1
        exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hbadm hCB.le) _) h1
      -- the factors
      have hrw : 1 - r / 8 ≤ (r / w) ^ d := by
        have h1 : r / w = 1 - h / w := by rw [← hwr]; field_simp <;> ring
        have h2 : h / w ≤ r / 8 := by
          rw [div_le_iff₀ hw0]
          have h3 := mul_le_mul_of_nonneg_left (show r ≤ w by linarith) hr.le
          linarith
        have h3 : h / w < 1 := by linarith
        rw [h1]
        exact le_trans (by linarith) (one_sub_le_pow h3 (div_nonneg hh0 hw0.le) hd1)
      have hie : 1 - a * r / 32 ≤ ((1 + e) ^ a)⁻¹ := by
        refine le_trans ?_ (one_sub_le_inv_pow ha0 he0)
        have := mul_le_mul_of_nonneg_left hη2 ha0
        linarith
      have hKvd : 1 - K * v ≤ (1 - K * v) ^ d := one_sub_le_pow (by linarith) hKv0 hd1
      have hKvd1 : (1 - K * v) ^ d ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hd0.le
      have hprod : 1 - (2 * K + 1 / 8 + a / 32) * r ≤ (1 - K * v) ^ d * k := by
        have hx : 0 ≤ 1 - K * v := by linarith
        have hy' : 0 ≤ 1 - r / 8 := by linarith
        have hz' : 0 ≤ 1 - a * r / 32 := by linarith
        have h1 : (1 - K * v) * ((1 - r / 8) * (1 - a * r / 32)) ≤ (1 - K * v) ^ d * k := by
          rw [hk]
          exact mul_le_mul hKvd (mul_le_mul hrw hie hz' (Real.rpow_nonneg hrw0.le _)) (mul_nonneg hy' hz')
            (Real.rpow_nonneg hx _)
        have h2 : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x ≤ 1 → y ≤ 1 → z ≤ 1 →
            1 - ((1 - x) + (1 - y) + (1 - z)) ≤ x * (y * z) := by
          intro x y z hx0 hy0 hz0 hx1 hy1 hz1
          have h3 : 1 - ((1 - y) + (1 - z)) ≤ y * z := by
            linarith [mul_nonneg (sub_nonneg.2 hy1) (sub_nonneg.2 hz1)]
          have h4 : x + y * z - 1 ≤ x * (y * z) := by
            have h5 : y * z ≤ 1 := by
              have := mul_le_mul hy1 hz1 hz0 zero_le_one
              linarith
            linarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 h5)]
          linarith
        have har0 : 0 ≤ a * r := mul_nonneg ha0 hr.le
        have h3 := h2 (1 - K * v) (1 - r / 8) (1 - a * r / 32) hx hy' hz' (by linarith) (by linarith) (by linarith)
        have h4 := mul_le_mul_of_nonneg_left hv2 hK.le
        refine le_trans ?_ (h3.trans h1)
        linarith
      have hfin : (1 - (2 * K + 1 / 8 + a / 32) * r) * q κ P0 B0 r - CB * (Z * r) ≤ F κ P0 B0 ρ y := by
        have h1 := (mul_le_mul_of_nonneg_left hI (Real.rpow_nonneg (show 0 ≤ 1 - K * v by linarith) d)).trans hsand'
        have h2 := mul_le_mul_of_nonneg_right hprod hq0
        have h3 := mul_le_mul_of_nonneg_right hKvd1 (show 0 ≤ CB * (Z * r) from
          mul_nonneg hCB.le (mul_nonneg hZ.le hr.le))
        linarith
      have h1 : (2 * K + 1 / 8 + a / 32) * r * q κ P0 B0 r ≤ (2 * K + 1 / 8 + a / 32) * r * CB := by
        have : 0 ≤ 2 * K + 1 / 8 + a / 32 := by linarith
        exact mul_le_mul_of_nonneg_left hq.2 (mul_nonneg this hr.le)
      have h3 : 0 ≤ CB * (L * Real.exp L + Z) * r :=
        mul_nonneg (mul_nonneg hCB.le (add_nonneg (mul_nonneg hL0 (Real.exp_pos _).le) hZ.le)) hr.le
      have h4 : M * r = (2 * K + 1 / 8 + a / 32) * r * CB + CB * (Z * r) + CB * (L * Real.exp L + Z) * r := by
        rw [hM]; ring
      linarith
    exact abs_le.2 ⟨by linarith, hupper⟩
  -- the mean converges
  have hsm : ∀ r : ℝ, 0 < r → r ≤ r1 → 0 < r ^ 4 / (64 * π) ∧ r ^ 4 / (64 * π) < 1 / 2 := by
    intro r hr hrr
    have h1 : r ≤ r0 / 2 := hrr.trans (min_le_left _ _)
    have h2 : r ^ 4 ≤ 1 := pow_le_one₀ hr.le (by linarith)
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    linarith [Real.pi_gt_three]
  have hqq : ∀ r : ℝ, 0 < r → r ≤ r1 → ∀ ρ : ℝ, 0 < ρ → ρ ≤ r ^ 4 / (64 * π) →
      |q κ P0 B0 ρ - q κ P0 B0 r| ≤ M * r := by
    intro r hr hrr ρ hρ hρr
    have hρ2 : ρ < 1 / 2 := hρr.trans_lt (hsm r hr hrr).2
    have h1 : q κ P0 B0 ρ - q κ P0 B0 r = ∫ x, (F κ P0 B0 ρ x - q κ P0 B0 r) ∂tiltLaw κ := by
      rw [integral_sub (hFint ρ hρ hρ2) (integrable_const _)]
      simp [q]
    rw [h1, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := M * r) ?_).trans_eq (by simp)
    filter_upwards [tiltLaw_ae κ] with x hx
    rw [Real.norm_eq_abs]
    exact hP r hr hrr ρ hρ hρr x hx
  have htri : ∀ r r' : ℝ, 0 < r → r ≤ r1 → 0 < r' → r' ≤ r1 → |q κ P0 B0 r - q κ P0 B0 r'| ≤ M * (r + r') := by
    intro r r' hr hrr hr' hrr'
    set ρ : ℝ := min (r ^ 4 / (64 * π)) (r' ^ 4 / (64 * π)) with hρ
    have hρ0 : 0 < ρ := lt_min (hsm r hr hrr).1 (hsm r' hr' hrr').1
    have h1 := hqq r hr hrr ρ hρ0 (min_le_left _ _)
    have h2 := hqq r' hr' hrr' ρ hρ0 (min_le_right _ _)
    rw [abs_sub_comm] at h1
    exact (abs_sub_le _ (q κ P0 B0 ρ) _).trans (by linarith)
  set rn : ℕ → ℝ := fun n => r1 * (1 / 2) ^ n with hrn
  have hrn0 : ∀ n, 0 < rn n := fun n => mul_pos hr10 (by positivity)
  have hrn1 : ∀ n, rn n ≤ r1 := fun n =>
    mul_le_of_le_one_right hr10.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hrnt : Tendsto rn atTop (𝓝 0) := by
    simpa [hrn] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul r1
  have hcau : CauchySeq fun n => q κ P0 B0 (rn n) := by
    refine cauchySeq_of_le_tendsto_0 (fun N => M * (2 * rn N)) (fun n m N hn hm => ?_) ?_
    · have hanti : ∀ k, N ≤ k → rn k ≤ rn N := fun k hk =>
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) hr10.le
      rw [Real.dist_eq]
      refine (htri _ _ (hrn0 n) (hrn1 n) (hrn0 m) (hrn1 m)).trans (mul_le_mul_of_nonneg_left ?_ hM0.le)
      linarith [hanti n hn, hanti m hm]
    · simpa using (hrnt.const_mul 2).const_mul M
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcau
  have hhalf : ∀ n, rn n < 1 / 2 := fun n => by
    have h1 : r1 ≤ r0 / 2 := min_le_left _ _
    linarith [hrn1 n]
  have hcB' : cB ≤ c := ge_of_tendsto' hc fun n => (hqb _ (hrn0 n) (hhalf n)).1
  have hCB' : c ≤ CB := le_of_tendsto' hc fun n => (hqb _ (hrn0 n) (hhalf n)).2
  have hqc : ∀ r : ℝ, 0 < r → r ≤ r1 → |q κ P0 B0 r - c| ≤ M * r := by
    intro r hr hrr
    have h1 : Tendsto (fun n => |q κ P0 B0 r - q κ P0 B0 (rn n)|) atTop (𝓝 |q κ P0 B0 r - c|) :=
      (tendsto_const_nhds.sub hc).abs
    have h2 : Tendsto (fun n => M * (r + rn n)) atTop (𝓝 (M * r)) := by
      simpa using (hrnt.const_add r).const_mul M
    exact le_of_tendsto_of_tendsto' h1 h2 fun n => htri _ _ hr hrr (hrn0 n) (hrn1 n)
  -- the rate for every radius
  set ρ1 : ℝ := r1 ^ 4 / (64 * π) with hρ1
  have hρ10 : 0 < ρ1 := (hsm r1 hr10 le_rfl).1
  set β : ℝ := 1 / 4 with hβ
  set C : ℝ := 2 * M * (64 * π) ^ β + 2 * CB / ρ1 ^ β with hCdef
  have hC1 : 0 < 2 * M * (64 * π) ^ β := by positivity
  have hC2 : 0 ≤ 2 * CB / ρ1 ^ β := div_nonneg (by linarith) (Real.rpow_nonneg hρ10.le _)
  have hC0 : 0 < C := by rw [hCdef]; linarith
  have hrate : ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 2 → ∀ y ∈ Ioo 0 π, |F κ P0 B0 ρ y - c| ≤ C * ρ ^ β := by
    intro ρ hρ hρ2 y hy
    have hρβ : 0 < ρ ^ β := Real.rpow_pos_of_pos hρ _
    rcases le_or_gt ρ ρ1 with h | h
    · set r : ℝ := (64 * π * ρ) ^ β with hr
      have hr0' : 0 < r := Real.rpow_pos_of_pos (by positivity) _
      have hr4 : r ^ 4 = 64 * π * ρ := by
        rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hβ]
        norm_num
      have hrr : r ≤ r1 := by
        refine (pow_le_pow_iff_left₀ hr0'.le hr10.le (n := 4) (by norm_num)).1 ?_
        rw [hr4]
        have h1 := (le_div_iff₀ (show (0 : ℝ) < 64 * π by positivity)).1 h
        linarith
      have hρr : ρ ≤ r ^ 4 / (64 * π) := by
        rw [hr4, mul_div_cancel_left₀ ρ (show (64 * π : ℝ) ≠ 0 by positivity)]
      have h1 := hP r hr0' hrr ρ hρ hρr y hy
      have h2 := hqc r hr0' hrr
      have h3 : M * r + M * r = 2 * M * (64 * π) ^ β * ρ ^ β := by
        rw [hr, Real.mul_rpow (by positivity) hρ.le]; ring
      refine (abs_sub_le _ (q κ P0 B0 r) _).trans ((add_le_add h1 h2).trans ?_)
      rw [h3, hCdef]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC2) hρβ.le
    · have h1 := htwo0 ρ y hρ hρ2 hy
      have h2 : |F κ P0 B0 ρ y - c| ≤ 2 * CB := by
        rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
      have h3 : ρ1 ^ β ≤ ρ ^ β := Real.rpow_le_rpow hρ10.le h.le (by rw [hβ]; norm_num)
      have h4 : 2 * CB ≤ 2 * CB / ρ1 ^ β * ρ ^ β := by
        have h5 := mul_le_mul_of_nonneg_left h3 hC2
        rwa [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hρ10 _).ne'] at h5
      refine h2.trans (h4.trans ?_)
      rw [hCdef]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC1.le) hρβ.le
  refine ⟨c, C, β, hcB.trans_le hcB', hC0, by rw [hβ]; norm_num, ?_⟩
  intro Ω _ P _ B hB z hz ε hε hεz
  set ρ : ℝ := ε / z.im with hρ
  have hρ0 : 0 < ρ := div_pos hε hz
  have hρ2 : ρ < 1 / 2 := by rw [hρ, div_lt_iff₀ hz]; linarith
  set y : ℝ := Complex.arg z with hy
  have hsiny : 0 < Real.sin y := by
    rw [hy, Complex.sin_arg]
    exact div_pos hz (norm_pos_iff.2 fun h => by rw [h] at hz; simp at hz)
  have hyI : y ∈ Ioo 0 π := by
    refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz.le) fun h => ?_,
      lt_of_le_of_ne (Complex.arg_le_pi z) fun h => ?_⟩
    · rw [← h, Real.sin_zero] at hsiny; exact lt_irrefl _ hsiny
    · rw [h, Real.sin_pi] at hsiny; exact lt_irrefl _ hsiny
  obtain ⟨B2, hG2, hdr⟩ := exists_good hB κ
  have h1 : P.real {ω | infDist z (QuantumZipper.sleTrace κ B ω '' Ici 0) < ε} =
      hitProb κ P B2 y ρ := by
    have h2 : P.real {ω | infDist z (QuantumZipper.sleTrace κ B ω '' Ici 0) < ε} =
        P.real {ω | infDist z (QuantumZipper.sleTrace κ B2 ω '' Ici 0) < ρ * z.im} := by
      refine measureReal_congr ?_
      filter_upwards [hdr] with ω h
      refine propext ?_
      change infDist z (QuantumZipper.trace (QuantumZipper.drive κ B ω) '' Ici 0) < ε ↔
        infDist z (QuantumZipper.trace (QuantumZipper.drive κ B2 ω) '' Ici 0) < ρ * z.im
      rw [h, hρ, div_mul_cancel₀ _ hz.ne']
    rw [h2, ← real_hit hG2 hκ0 hκ8, hit_scale hG2 hκ0 hκ8 hz, hy]
  have h2 : hitProb κ P B2 y ρ = hitProb κ P0 B0 y ρ := by
    rw [hitProb_eq hG2 hκ0 hκ8, hitProb_eq hG0 hκ0 hκ8,
      map_path_eq_two hG2.brownian.toIsPreBrownianReal
        hG0.brownian.toIsPreBrownianReal hG2.meas hG0.meas]
  have hD : 0 < ρ ^ d * Real.sin y ^ a :=
    mul_pos (Real.rpow_pos_of_pos hρ0 _) (Real.rpow_pos_of_pos hsiny _)
  have h3 : hitProb κ P0 B0 y ρ = ρ ^ d * Real.sin y ^ a * F κ P0 B0 ρ y := by
    unfold F
    rw [← hd, ← ha, mul_div_cancel₀ _ hD.ne']
  rw [h1, h2, h3, show ρ ^ d * Real.sin y ^ a * F κ P0 B0 ρ y - c * (ρ ^ d * Real.sin y ^ a) =
    ρ ^ d * Real.sin y ^ a * (F κ P0 B0 ρ y - c) by ring, abs_mul, abs_of_pos hD,
    show C * (ρ ^ d * Real.sin y ^ a) * ρ ^ β = ρ ^ d * Real.sin y ^ a * (C * ρ ^ β) by ring]
  exact mul_le_mul_of_nonneg_left (hrate ρ hρ0 hρ2 y hyI) hD.le

/-- The same estimate with the distortion bound of conformal maps in place of the restart. -/
theorem one_point_rate_of_distortion {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 4)
    (htilt : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ z : ℂ, 0 < z.im →
      ∀ {Ω' : Type} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q] (W θ : ℝ≥0 → Ω' → ℝ),
      IsTiltedAngle κ (Complex.arg z) Q W θ → ∀ (s : ℝ≥0) (A : Set ℝ), MeasurableSet A →
      P (angleEvent κ B z s A) =
        ENNReal.ofReal (Real.exp (-(4 / κ - 1 / 2) * s) * Real.sin (Complex.arg z) ^ (8 / κ - 1)) *
          ∫⁻ ω in {ω | θ s ω ∈ A}, ENNReal.ofReal (Real.sin (θ s ω) ^ (1 - 8 / κ)) ∂Q)
    (hmono : ∀ (W θ θ' : ℝ≥0 → ℝ), TiltEq κ W θ → TiltEq κ W θ' → θ 0 ≤ θ' 0 → ∀ s : ℝ≥0,
      θ s ≤ θ' s ∧ θ' s - θ s ≤ Real.exp (-(4 / κ) * s) * (θ' 0 - θ 0))
    (hstat : ∀ x : ℝ, x ∈ Ioo 0 π → ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω')
      (_ : IsProbabilityMeasure Q) (W θ Y : ℝ≥0 → Ω' → ℝ), IsTiltedAngle κ x Q W θ ∧ (∀ s, Measurable (Y s)) ∧
        (∀ᵐ ω ∂Q, TiltEq κ (fun s => W s ω) fun s => Y s ω) ∧ ∀ s, Q.map (Y s) = tiltLaw κ)
    (h5 : ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ) (z : ℂ) (R : ℝ), 0 < R → DifferentiableOn ℂ f (ball z R) →
      InjOn f (ball z R) →
      (∀ w ∈ closedBall z (R / 2), ‖f w - f z - deriv f z * (w - z)‖ ≤ C * ‖deriv f z‖ * ‖w - z‖ ^ 2 / R) ∧
      ∀ e : ℝ, 0 < e → e ≤ R / 2 →
        ball (f z) (‖deriv f z‖ * e * (1 - C * e / R)) ⊆ f '' ball z e ∧
          f '' ball z e ⊆ ball (f z) (‖deriv f z‖ * e * (1 + C * e / R))) :
    ∃ c C β : ℝ, 0 < c ∧ 0 < C ∧ 0 < β ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ z : ℂ, 0 < z.im → ∀ ε : ℝ, 0 < ε → ε < z.im / 2 →
      |P.real {ω | infDist z (QuantumZipper.sleTrace κ B ω '' Ici 0) < ε} -
          c * ((ε / z.im) ^ (1 - κ / 8) * Real.sin (Complex.arg z) ^ (8 / κ - 1))| ≤
        C * ((ε / z.im) ^ (1 - κ / 8) * Real.sin (Complex.arg z) ^ (8 / κ - 1)) * (ε / z.im) ^ β :=
  one_point_rate_of_coupling hκ htilt hmono hstat (restartSandwich_of_distortion hκ h5)

end MoT.N23
