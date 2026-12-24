import MoT.LevConeDef

/-!
# 24.J2: calculus

* `angular`: `∫_0^π sin² ψ / |1 + q e^{iψ}|² dψ = π/2` for `0 ≤ q < 1` (mean value of `(1-z²)/(1+qz)` on the unit circle);
  `angular2`: `∫_0^π a² sin² ψ / |a e^{iψ} + R|² dψ = (π/2) min(a,R)²/R²`.
* `radial`: `∫_0^∞ min(s,r)^{2p} s e^{-s²/2t} ds = p t^{p+1} r^{2p} ∫_t^∞ u^{-p-1} e^{-r²/2u} du`.
* `lintegral_sector`: polar coordinates on the sector.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S24J

/-! ## The integral over the angle -/

lemma den_pos {q : ℝ} (hq : 0 ≤ q ∧ q < 1) (ψ : ℝ) : 0 < 1 + 2 * q * Real.cos ψ + q ^ 2 := by
  nlinarith [Real.neg_one_le_cos ψ, mul_nonneg hq.1 (by linarith [Real.neg_one_le_cos ψ] : 0 ≤ Real.cos ψ + 1), sq_pos_of_pos (sub_pos.2 hq.2)]

lemma continuous_ang {q : ℝ} (hq : 0 ≤ q ∧ q < 1) : Continuous fun ψ : ℝ => Real.sin ψ ^ 2 / (1 + 2 * q * Real.cos ψ + q ^ 2) :=
  (by fun_prop : Continuous fun ψ : ℝ => Real.sin ψ ^ 2).div (by fun_prop) fun ψ => (den_pos hq ψ).ne'

theorem angular {q : ℝ} (hq : 0 ≤ q ∧ q < 1) : ∫ ψ in (0 : ℝ)..π, Real.sin ψ ^ 2 / (1 + 2 * q * Real.cos ψ + q ^ 2) = π / 2 := by
  have hne : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 + (q : ℂ) * z ≠ 0 := fun z hz h => by
    have h1 : ‖(q : ℂ) * z‖ = 1 := by rw [show (q : ℂ) * z = -1 by linear_combination h, norm_neg, norm_one]
    rw [norm_mul, Complex.norm_of_nonneg hq.1] at h1
    nlinarith [hq.1, hq.2, norm_nonneg z]
  have hd : DiffContOnCl ℂ (fun z : ℂ => (1 - z ^ 2) / (1 + q * z)) (Metric.ball 0 |1|) := by
    refine DifferentiableOn.diffContOnCl fun z hz => DifferentiableAt.differentiableWithinAt ?_
    rw [abs_one, closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hz
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) (hne z hz)
  have h := hd.circleAverage
  rw [Real.circleAverage, intervalIntegral.integral_of_le Real.two_pi_pos.le] at h
  have hre := congrArg Complex.re h
  rw [Complex.smul_re] at hre
  have hc : Continuous fun θ : ℝ => (1 - circleMap 0 1 θ ^ 2) / (1 + (q : ℂ) * circleMap 0 1 θ) :=
    Continuous.div (by fun_prop) (by fun_prop) fun θ => hne _ (by simp)
  have hi : Integrable (fun θ : ℝ => (1 - circleMap 0 1 θ ^ 2) / (1 + (q : ℂ) * circleMap 0 1 θ)) (volume.restrict (Ioc 0 (2 * π))) :=
    (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have e1 := integral_re hi
  simp only [RCLike.re_eq_complex_re] at e1
  rw [← e1, ← intervalIntegral.integral_of_le Real.two_pi_pos.le] at hre
  have e2 : ∀ θ : ℝ, ((1 - circleMap 0 1 θ ^ 2) / (1 + (q : ℂ) * circleMap 0 1 θ)).re =
      2 * (Real.sin θ ^ 2 / (1 + 2 * q * Real.cos θ + q ^ 2)) := fun θ => by
    have e3 : circleMap 0 1 θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [circleMap, Complex.exp_mul_I]; simp
    have hs := Real.sin_sq_add_cos_sq θ
    have hD := (den_pos hq θ).ne'
    have hN : Complex.normSq (1 + (q : ℂ) * circleMap 0 1 θ) = 1 + 2 * q * Real.cos θ + q ^ 2 := by
      rw [e3, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im,
        Complex.one_im, Complex.mul_im]
      linear_combination q ^ 2 * hs
    rw [Complex.div_re, hN, e3]
    simp only [pow_two, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.one_im, Complex.mul_im, Complex.sub_re, Complex.sub_im]
    rw [pow_two] at hD
    rw [← add_div, ← mul_div_assoc, div_left_inj' hD]
    linear_combination (-1 - q * Real.cos θ) * hs
  simp only [e2] at hre
  rw [intervalIntegral.integral_const_mul] at hre
  have hg := continuous_ang hq
  have e4 : ∫ ψ in π..2 * π, Real.sin ψ ^ 2 / (1 + 2 * q * Real.cos ψ + q ^ 2) =
      ∫ ψ in (0 : ℝ)..π, Real.sin ψ ^ 2 / (1 + 2 * q * Real.cos ψ + q ^ 2) := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) (fun ψ => Real.sin ψ ^ 2 / (1 + 2 * q * Real.cos ψ + q ^ 2)) (2 * π)
    rw [show 2 * π - π = π by ring, sub_zero] at this
    rw [← this]
    simp only [Real.sin_two_pi_sub, Real.cos_two_pi_sub, neg_sq]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 π) (hg.intervalIntegrable π (2 * π)), e4] at hre
  have hpi := Real.pi_pos
  simp at hre
  field_simp at hre
  linarith

/-- The angular integral with the two sizes. -/
theorem angular2 {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hne : a ≠ R) :
    ∫ ψ in (0 : ℝ)..π, a ^ 2 * Real.sin ψ ^ 2 / (a ^ 2 + 2 * a * R * Real.cos ψ + R ^ 2) = π / 2 * (min a R ^ 2 / R ^ 2) := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le, ← angular (q := a / R) ⟨by positivity, (div_lt_one hR).2 h⟩, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun ψ _ => ?_
    have e : 1 + 2 * (a / R) * Real.cos ψ + (a / R) ^ 2 = (a ^ 2 + 2 * a * R * Real.cos ψ + R ^ 2) / R ^ 2 := by field_simp; ring
    have hD := den_pos (q := a / R) ⟨by positivity, (div_lt_one hR).2 h⟩ ψ
    rw [e] at hD
    have hD' : 0 < a ^ 2 + 2 * a * R * Real.cos ψ + R ^ 2 := (div_pos_iff_of_pos_right (by positivity)).1 hD
    simp only [e]
    field_simp
  · rw [min_eq_right h.le, div_self (by positivity), mul_one, ← angular (q := R / a) ⟨by positivity, (div_lt_one ha).2 h⟩]
    refine intervalIntegral.integral_congr fun ψ _ => ?_
    have e : 1 + 2 * (R / a) * Real.cos ψ + (R / a) ^ 2 = (a ^ 2 + 2 * a * R * Real.cos ψ + R ^ 2) / a ^ 2 := by field_simp
    have hD := den_pos (q := R / a) ⟨by positivity, (div_lt_one ha).2 h⟩ ψ
    rw [e] at hD
    have hD' : 0 < a ^ 2 + 2 * a * R * Real.cos ψ + R ^ 2 := (div_pos_iff_of_pos_right (by positivity)).1 hD
    simp only [e]
    field_simp

/-! ## The integral over the radius -/

/-- The derivative of `-t e^{-s²/2t}`. -/
lemma hasDerivAt_gauss {t : ℝ} (ht : 0 < t) (s : ℝ) :
    HasDerivAt (fun s : ℝ => -(t * Real.exp (-s ^ 2 / (2 * t)))) (s * Real.exp (-s ^ 2 / (2 * t))) s := by
  have h1 : HasDerivAt (fun s : ℝ => -s ^ 2 / (2 * t)) (-(2 * s) / (2 * t)) s := by
    simpa using ((hasDerivAt_pow 2 s).neg.div_const (2 * t))
  refine (h1.exp.const_mul t).neg.congr_deriv ?_
  field_simp

lemma tail {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    ∫⁻ s in Ioi r, ENNReal.ofReal (s * Real.exp (-s ^ 2 / (2 * t))) = ENNReal.ofReal (t * Real.exp (-r ^ 2 / (2 * t))) := by
  have hlim : Tendsto (fun s : ℝ => -(t * Real.exp (-s ^ 2 / (2 * t)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => s ^ 2 / (2 * t)) atTop atTop := (tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity)
    have h2 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul t).neg
    simpa [Function.comp_def, neg_div] using h2
  have hpos : ∀ s ∈ Ioi r, 0 ≤ s * Real.exp (-s ^ 2 / (2 * t)) := fun s hs => mul_nonneg (hr.trans hs).le (Real.exp_pos _).le
  have hi := integrableOn_Ioi_deriv_of_nonneg' (fun s _ => hasDerivAt_gauss ht s) hpos hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hpos)),
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => hasDerivAt_gauss ht s) hi hlim]
  simp

/-- Integration by parts. -/
lemma radial_parts {p t r : ℝ} (hp : 1 ≤ p) (ht : 0 < t) (hr : 0 < r) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (min s r ^ (2 * p) * (s * Real.exp (-s ^ 2 / (2 * t)))) =
      ∫⁻ s in Ioo 0 r, ENNReal.ofReal (2 * p * t * (s ^ (2 * p - 1) * Real.exp (-s ^ 2 / (2 * t)))) := by
  have hE : Continuous fun s : ℝ => Real.exp (-s ^ 2 / (2 * t)) := by fun_prop
  have c1 : Continuous fun s : ℝ => s ^ (2 * p) * (s * Real.exp (-s ^ 2 / (2 * t))) :=
    (Real.continuous_rpow_const (by linarith)).mul (continuous_id.mul hE)
  have c2 : Continuous fun s : ℝ => 2 * p * t * (s ^ (2 * p - 1) * Real.exp (-s ^ 2 / (2 * t))) :=
    ((Real.continuous_rpow_const (by linarith)).mul hE).const_mul _
  have hR : (0 : ℝ) ≤ r ^ (2 * p) := (Real.rpow_pos_of_pos hr _).le
  have h0 : ∀ {f : ℝ → ℝ}, Continuous f → (∀ s ∈ Ioo 0 r, 0 ≤ f s) →
      ∫⁻ s in Ioo 0 r, ENNReal.ofReal (f s) = ENNReal.ofReal (∫ s in (0 : ℝ)..r, f s) := fun {f} hf hn => by
    rw [intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal
      (hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self) ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hn))]
  rw [← Ioo_union_Ici_eq_Ioi hr, lintegral_union measurableSet_Ici (disjoint_left.2 fun s h1 h2 => absurd h1.2 (not_lt.2 h2)),
    setLIntegral_congr (Ioi_ae_eq_Ici (a := r)).symm]
  have e1 : ∫⁻ s in Ioo 0 r, ENNReal.ofReal (min s r ^ (2 * p) * (s * Real.exp (-s ^ 2 / (2 * t)))) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..r, s ^ (2 * p) * (s * Real.exp (-s ^ 2 / (2 * t)))) := by
    rw [← h0 c1 fun s hs => mul_nonneg (Real.rpow_nonneg hs.1.le _) (mul_nonneg hs.1.le (Real.exp_pos _).le)]
    exact setLIntegral_congr_fun measurableSet_Ioo fun s hs => by rw [min_eq_left hs.2.le]
  have e2 : ∫⁻ s in Ioi r, ENNReal.ofReal (min s r ^ (2 * p) * (s * Real.exp (-s ^ 2 / (2 * t)))) =
      ENNReal.ofReal (r ^ (2 * p) * (t * Real.exp (-r ^ 2 / (2 * t)))) := by
    rw [ENNReal.ofReal_mul hR, ← tail ht hr, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun measurableSet_Ioi fun s hs => by rw [min_eq_right (le_of_lt hs), ENNReal.ofReal_mul hR]
  rw [e1, e2, h0 c2 fun s hs => by have := hs.1; positivity, ← ENNReal.ofReal_add
    (intervalIntegral.integral_nonneg hr.le fun s hs => mul_nonneg (Real.rpow_nonneg hs.1 _) (mul_nonneg hs.1 (Real.exp_pos _).le))
    (by positivity)]
  congr 1
  have hd : ∀ s ∈ uIcc 0 r, HasDerivAt (fun s : ℝ => s ^ (2 * p) * -(t * Real.exp (-s ^ 2 / (2 * t))))
      (s ^ (2 * p) * (s * Real.exp (-s ^ 2 / (2 * t))) - 2 * p * t * (s ^ (2 * p - 1) * Real.exp (-s ^ 2 / (2 * t)))) s := fun s _ => by
    refine ((Real.hasDerivAt_rpow_const (p := 2 * p) (Or.inr (by linarith))).mul (hasDerivAt_gauss ht s)).congr_deriv ?_
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((c1.sub c2).intervalIntegrable 0 r)
  rw [intervalIntegral.integral_sub (c1.intervalIntegrable 0 r) (c2.intervalIntegrable 0 r), Real.zero_rpow (by linarith), zero_mul] at h
  linarith

/-- The substitution `s = r √(t/u)`. -/
lemma radial_subst {p t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    ∫⁻ s in Ioo 0 r, ENNReal.ofReal (2 * p * t * (s ^ (2 * p - 1) * Real.exp (-s ^ 2 / (2 * t)))) =
      ∫⁻ u in Ioi t, ENNReal.ofReal (p * t ^ (p + 1) * r ^ (2 * p) * (u ^ (-p - 1) * Real.exp (-r ^ 2 / (2 * u)))) := by
  set c : ℝ := r * t ^ (1 / 2 : ℝ) with hc
  have hth : (0 : ℝ) < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht _
  have hc0 : 0 < c := mul_pos hr hth
  have hv : ∀ u, 0 < u → 0 < c * u ^ (-1 / 2 : ℝ) := fun u hu => mul_pos hc0 (Real.rpow_pos_of_pos hu _)
  have hsq : ∀ u, 0 < u → (c * u ^ (-1 / 2 : ℝ)) ^ 2 = r ^ 2 * t / u := fun u hu => by
    have a1 : (t ^ (1 / 2 : ℝ)) ^ 2 = t := by rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
    have a2 : (u ^ (-1 / 2 : ℝ)) ^ 2 = u⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le, ← Real.rpow_neg_one]; norm_num
    rw [hc, mul_pow, mul_pow, a1, a2, div_eq_mul_inv]
  have himg : (fun u : ℝ => c * u ^ (-1 / 2 : ℝ)) '' Ioi t = Ioo 0 r := by
    ext s
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu0 : 0 < u := ht.trans hu
      refine ⟨hv u hu0, (pow_lt_pow_iff_left₀ (hv u hu0).le hr.le two_ne_zero).1 ?_⟩
      rw [hsq u hu0, div_lt_iff₀ hu0]
      exact mul_lt_mul_of_pos_left hu (by positivity)
    · intro hs
      have hs0 := hs.1
      have hu : t < r ^ 2 * t / s ^ 2 := by
        rw [lt_div_iff₀ (by positivity), mul_comm]
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hs.2 hs.1.le two_ne_zero) ht
      refine ⟨r ^ 2 * t / s ^ 2, hu, (pow_left_inj₀ (hv _ (ht.trans hu)).le hs.1.le two_ne_zero).1 ?_⟩
      rw [hsq _ (ht.trans hu)]
      field_simp
  have hder : ∀ u ∈ Ioi t, HasDerivWithinAt (fun u : ℝ => c * u ^ (-1 / 2 : ℝ)) (c * (-1 / 2 * u ^ ((-1 / 2 : ℝ) - 1))) (Ioi t) u := fun u hu =>
    ((Real.hasDerivAt_rpow_const (Or.inl (ht.trans hu).ne')).const_mul c).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ => c * u ^ (-1 / 2 : ℝ)) (Ioi t) := fun u hu v hv' h => by
    have hu0 : 0 < u := ht.trans hu
    have hv0 : 0 < v := ht.trans hv'
    have h2 := congrArg (· ^ 2) h
    simp only [hsq u hu0, hsq v hv0] at h2
    field_simp at h2
    exact h2.symm
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hder hinj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : 0 < u := ht.trans hu
  rw [← ENNReal.ofReal_mul (abs_nonneg _), hsq u hu0]
  congr 1
  have b1 : -(r ^ 2 * t / u) / (2 * t) = -r ^ 2 / (2 * u) := by field_simp
  have b2 : |c * (-1 / 2 * u ^ ((-1 / 2 : ℝ) - 1))| = c * (1 / 2 * u ^ (-3 / 2 : ℝ)) := by
    have h3 : 0 < u ^ (-3 / 2 : ℝ) := Real.rpow_pos_of_pos hu0 _
    rw [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num, show c * (-1 / 2 * u ^ (-3 / 2 : ℝ)) = -(c * (1 / 2 * u ^ (-3 / 2 : ℝ))) by ring, abs_neg,
      abs_of_pos (by positivity)]
  have b3 : (c * u ^ (-1 / 2 : ℝ)) ^ (2 * p - 1) = r ^ (2 * p) / r * (t ^ p / t ^ (1 / 2 : ℝ)) * u ^ (-p + 1 / 2) := by
    rw [hc, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hr.le hth.le, ← Real.rpow_mul ht.le, ← Real.rpow_mul hu0.le,
      Real.rpow_sub hr, Real.rpow_one, ← Real.rpow_sub ht]
    congr 3 <;> ring
  have b4 : u ^ (-3 / 2 : ℝ) * u ^ (-p + 1 / 2) = u ^ (-p - 1) := by
    rw [← Real.rpow_add hu0]; congr 1; ring
  rw [b1, b2, b3, ← b4, Real.rpow_add ht, Real.rpow_one, hc]
  field_simp

theorem radial {p t r : ℝ} (hp : 1 ≤ p) (ht : 0 < t) (hr : 0 < r) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (min s r ^ (2 * p) * (s * Real.exp (-s ^ 2 / (2 * t)))) =
      ∫⁻ u in Ioi t, ENNReal.ofReal (p * t ^ (p + 1) * r ^ (2 * p) * (u ^ (-p - 1) * Real.exp (-r ^ 2 / (2 * u)))) :=
  (radial_parts hp ht hr).trans (radial_subst ht hr)

/-! ## Polar coordinates on the sector -/

theorem lintegral_sector {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y in Lev.sector θ, F y = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ φ in Ioo 0 θ,
      ENNReal.ofReal s * F ((s : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I)) := by
  have hSm : MeasurableSet (Lev.sector θ) := (measurableSet_lt measurable_const Complex.measurable_arg).inter
    (measurableSet_lt Complex.measurable_arg measurable_const)
  rw [← lintegral_indicator hSm, ← Complex.lintegral_comp_polarCoord_symm]
  let G : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal q.1 * F ((q.1 : ℂ) * (Complex.cos q.2 + Complex.sin q.2 * Complex.I))
  have hG : Measurable G := by
    have : Measurable fun q : ℝ × ℝ => (q.1 : ℂ) * (Complex.cos q.2 + Complex.sin q.2 * Complex.I) := by fun_prop
    exact measurable_fst.ennreal_ofReal.mul (hF.comp this)
  have key : ∀ q ∈ polarCoord.target, ENNReal.ofReal q.1 • (Lev.sector θ).indicator F (Complex.polarCoord.symm q)
      = (Ioi (0 : ℝ) ×ˢ Ioo 0 θ).indicator G q := by
    intro q hq
    rw [polarCoord_target] at hq
    obtain ⟨hr, hφ⟩ := hq
    have hsymm : Complex.polarCoord.symm q = (q.1 : ℂ) * (Complex.cos q.2 + Complex.sin q.2 * Complex.I) := by
      rw [Complex.polarCoord_symm_apply, Complex.ofReal_cos, Complex.ofReal_sin]
    have harg : (Complex.polarCoord.symm q).arg = q.2 := by
      rw [hsymm]
      exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨hφ.1, hφ.2.le⟩
    have hiff : Complex.polarCoord.symm q ∈ Lev.sector θ ↔ q ∈ Ioi (0 : ℝ) ×ˢ Ioo 0 θ := by
      show 0 < _ ∧ _ < θ ↔ _
      rw [harg]
      exact ⟨fun h' => ⟨hr, h'⟩, fun h' => h'.2⟩
    by_cases hm : q ∈ Ioi (0 : ℝ) ×ˢ Ioo 0 θ
    · rw [indicator_of_mem (hiff.2 hm), indicator_of_mem hm, smul_eq_mul, hsymm]
    · rw [indicator_of_notMem (mt hiff.1 hm), indicator_of_notMem hm, smul_zero]
  have hsub : Ioi (0 : ℝ) ×ˢ Ioo 0 θ ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact Set.prod_mono subset_rfl (Ioo_subset_Ioo (by linarith [Real.pi_pos]) hθ.2.le)
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet key, setLIntegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
    inter_eq_left.2 hsub, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hG.aemeasurable]

end MoT.S24J
