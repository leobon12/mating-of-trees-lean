import InteractingSLE.Foundations.Harmonic.PoissonH
import MoT.Pf.S02_C2iii

/-!
# 24.N5a, part B: the exit density against the test functions

For the point `ξ ≠ 0` of the side `arg = θ`, `r = |ξ|`, `ν = j π/θ`, `d > 0`:
`∫_G J_ξ(y) |y|^ν sin(ν arg y) e^{-d|y|²/2} dy = (1/2) ∫_0^∞ D_{ν,d}(s) ds`, where `D` is the inward derivative at `ξ` of the solution `testFn ν d s` of the
heat equation (`exit_test`). In polar coordinates the angular integral is the Fourier coefficient of the Poisson kernel (`angular`); the radial one is elementary.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.S24N5A

open MoT.Pf.S02_C2i MoT.Pf.S02_C2ii MoT.Pf.S02_C2iii

/-- The Poisson kernel in the angle `ψ`, with the factor `q sin ψ`. -/
def pk (q ψ : ℝ) : ℝ := q * Real.sin ψ / (1 + 2 * q * Real.cos ψ + q ^ 2)

lemma pk_den {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (ψ : ℝ) : 0 < 1 + 2 * q * Real.cos ψ + q ^ 2 := by
  nlinarith [Real.neg_one_le_cos ψ, mul_nonneg hq (by linarith [Real.neg_one_le_cos ψ] : 0 ≤ Real.cos ψ + 1), sq_pos_of_pos (sub_pos.2 hq1)]

lemma pk_hasSum {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (ψ : ℝ) :
    HasSum (fun n : ℕ => (-1) ^ n * q ^ (n + 1) * Real.sin (((n : ℝ) + 1) * ψ)) (pk q ψ) := by
  set w : ℂ := (q : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) with hw
  have hn : ‖-w‖ < 1 := by rw [norm_neg, hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hq]; exact hq1
  have h := Complex.hasSum_im ((hasSum_geometric_of_norm_lt_one hn).mul_left w)
  have e1 : ∀ n : ℕ, (w * (-w) ^ n).im = (-1) ^ n * q ^ (n + 1) * Real.sin (((n : ℝ) + 1) * ψ) := fun n => by
    have : w * (-w) ^ n = (((-1) ^ n * q ^ (n + 1) : ℝ) : ℂ) * Complex.exp ((((n : ℝ) + 1) * ψ : ℝ) * Complex.I) := by
      rw [neg_pow, mul_left_comm, ← pow_succ', hw, mul_pow, ← Complex.exp_nat_mul]
      push_cast
      rw [mul_assoc]
      congr 3
      ring
    rw [this, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hre : w.re = q * Real.cos ψ := by rw [hw, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : w.im = q * Real.sin ψ := by rw [hw, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have e2 : (w * (1 - -w)⁻¹).im = pk q ψ := by
    have hs := Real.sin_sq_add_cos_sq ψ
    rw [sub_neg_eq_add, Complex.mul_im, Complex.inv_im, Complex.inv_re, Complex.normSq_apply, pk]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, hre, him, zero_add]
    have e : (1 + q * Real.cos ψ) * (1 + q * Real.cos ψ) + q * Real.sin ψ * (q * Real.sin ψ) = 1 + 2 * q * Real.cos ψ + q ^ 2 := by
      linear_combination q ^ 2 * hs
    rw [e]
    ring
  rw [e2] at h
  exact h.congr_fun fun n => (e1 n).symm

/-- **The Fourier coefficients of the Poisson kernel.** -/
theorem angular {θ q : ℝ} (hθ : 0 < θ) (hq : 0 ≤ q) (hq1 : q < 1) {j : ℕ} (hj : 1 ≤ j) :
    ∫ φ in Ioo 0 θ, pk q (π / θ * φ) * Real.sin (j * (π / θ) * φ) = (-1) ^ (j + 1) * q ^ j * (θ / 2) := by
  set F : ℕ → ℝ → ℝ := fun n φ => (-1) ^ n * q ^ (n + 1) * Real.sin (((n : ℝ) + 1) * (π / θ * φ)) * Real.sin (j * (π / θ) * φ) with hF
  have hs : ∀ φ, HasSum (fun n => F n φ) (pk q (π / θ * φ) * Real.sin (j * (π / θ) * φ)) := fun φ => (pk_hasSum hq hq1 _).mul_right _
  have hc : ∀ n, Continuous (F n) := fun n => by simp only [hF]; fun_prop
  have hb : ∀ n φ, ‖F n φ‖ ≤ q ^ (n + 1) := fun n φ => by
    simp only [hF, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs, abs_of_nonneg hq]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))
  have hsum : Summable fun n : ℕ => q ^ (n + 1) := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hq hq1)
  have hv : (volume : Measure ℝ) (Ioo 0 θ) ≠ ⊤ := measure_Ioo_lt_top.ne
  have hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 θ)) := ⟨by rw [Measure.restrict_apply_univ]; exact hv.lt_top⟩
  have hI : ∀ n, Integrable (F n) (volume.restrict (Ioo 0 θ)) := fun n =>
    Integrable.of_bound (hc n).aestronglyMeasurable _ (Eventually.of_forall (hb n))
  have h := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioo 0 θ)) (F := F) (fun n _ => q ^ (n + 1))
    (fun n => (hc n).aestronglyMeasurable) (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall fun _ => hsum)
    (integrable_const _) (Eventually.of_forall hs)
  have e : ∀ n, ∫ φ in Ioo 0 θ, F n φ = if n = j - 1 then (-1) ^ (j + 1) * q ^ j * (θ / 2) else 0 := fun n => by
    have h1 := integral_sin_mul_sin hθ (j := n + 1) (k := j) hj
    have e1 : ∀ φ, F n φ = (-1) ^ n * q ^ (n + 1) * (Real.sin (((n + 1 : ℕ) : ℝ) * (π / θ) * φ) * Real.sin (j * (π / θ) * φ)) := fun φ => by
      simp only [hF]; push_cast; rw [mul_assoc ((n : ℝ) + 1)]; ring
    simp only [e1]
    rw [integral_const_mul, h1]
    by_cases hn : n = j - 1
    · have : n + 1 = j := by omega
      rw [ite_eq_left hn, ite_eq_left this, ← this, pow_add (-1 : ℝ) (n + 1) 1, pow_succ (-1 : ℝ) n]; ring
    · have : n + 1 ≠ j := by omega
      rw [ite_eq_right hn, ite_eq_right this, mul_zero]
  simp only [e] at h
  exact h.unique (hasSum_ite_eq (j - 1) _)

/-! ## The exit density in polar coordinates -/

/-- `min(ρ,r)/max(ρ,r)`. -/
def rat (ρ r : ℝ) : ℝ := min ρ r / max ρ r

lemma rat_mem {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hne : ρ ≠ r) : 0 < rat ρ r ∧ rat ρ r < 1 := by
  have h1 : 0 < max ρ r := lt_max_of_lt_left hρ
  exact ⟨div_pos (lt_min hρ hr) h1, (div_lt_one h1).2 (min_lt_max.2 hne)⟩

variable {θ : ℝ} {ξ : ℂ}

lemma exit_polar (hθ : θ ∈ Ioo 0 π) (hξ : ξ ≠ 0) (ha : ξ.arg = θ) {ρ : ℝ} (hρ : 0 < ρ) (hne : ρ ≠ ‖ξ‖) {φ : ℝ} (hφ : φ ∈ Ioo 0 θ) :
    exitDens (π / θ) ξ ((ρ : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I)) = π / θ / (π * ‖ξ‖) * pk (rat ρ ‖ξ‖ ^ (π / θ)) (π / θ * φ) := by
  set r := ‖ξ‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hξ
  set y : ℂ := (ρ : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I) with hy
  have hp : 0 < π / θ := div_pos Real.pi_pos hθ.1
  set p := π / θ with hpd
  have hya : y.arg = φ := Complex.arg_mul_cos_add_sin_mul_I hρ ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, hθ.2]⟩
  have hyn : ‖y‖ = ρ := by
    rw [hy, ← Complex.exp_mul_I, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hρ.le]
  set a := ρ ^ p with had
  set b := r ^ p with hbd
  have ha0 : 0 < a := Real.rpow_pos_of_pos hρ p
  have hb0 : 0 < b := Real.rpow_pos_of_pos hr0 p
  have hpt : θ * p = π := by rw [hpd]; field_simp [hθ.1.ne']
  have hN : ‖y ^ (p : ℂ) - ξ ^ (p : ℂ)‖ ^ 2 = a ^ 2 + 2 * a * b * Real.cos (p * φ) + b ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.cpow_ofReal_re, Complex.cpow_ofReal_im,
      Complex.cpow_ofReal_re, Complex.cpow_ofReal_im, hya, hyn, ha, hpt, Real.cos_pi, Real.sin_pi, mul_comm φ p]
    have := Real.sin_sq_add_cos_sq (p * φ)
    linear_combination a ^ 2 * this
  have hH : harm p y = a * Real.sin (p * φ) := by rw [harm, hya, hyn]
  have hb1 : r ^ (p - 1) = b / r := by rw [Real.rpow_sub_one hr0.ne']
  rw [exitDens, hN, hH, ← hr, hb1]
  have hπ := Real.pi_pos
  rcases lt_or_gt_of_ne hne with h | h
  · have hq : rat ρ r ^ p = a / b := by rw [rat, min_eq_left h.le, max_eq_right h.le, Real.div_rpow hρ.le hr0.le]
    have hab : a < b := Real.rpow_lt_rpow hρ.le h hp
    have hd := pk_den (q := a / b) (by positivity) ((div_lt_one hb0).2 hab) (p * φ)
    have hd' : a ^ 2 + 2 * a * b * Real.cos (p * φ) + b ^ 2 = b ^ 2 * (1 + 2 * (a / b) * Real.cos (p * φ) + (a / b) ^ 2) := by field_simp; ring
    rw [hq, pk, hd']
    have := hd.ne'
    field_simp
  · have hq : rat ρ r ^ p = b / a := by rw [rat, min_eq_right h.le, max_eq_left h.le, Real.div_rpow hr0.le hρ.le]
    have hab : b < a := Real.rpow_lt_rpow hr0.le h hp
    have hd := pk_den (q := b / a) (by positivity) ((div_lt_one ha0).2 hab) (p * φ)
    have hd' : a ^ 2 + 2 * a * b * Real.cos (p * φ) + b ^ 2 = a ^ 2 * (1 + 2 * (b / a) * Real.cos (p * φ) + (b / a) ^ 2) := by field_simp
    rw [hq, pk, hd']
    have := hd.ne'
    field_simp

/-! ## The radial integral -/

lemma int_gauss {m d : ℝ} (hm : 0 ≤ m) (hd : 0 < d) : IntegrableOn (fun ρ : ℝ => ρ ^ m * Real.exp (-d * ρ ^ 2 / 2)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := d / 2) (by positivity) (s := m) (by linarith)
  exact h.congr_fun (fun ρ _ => by simp only; congr 2; ring) measurableSet_Ioi

lemma hasDerivAt_exp2 (d ρ : ℝ) : HasDerivAt (fun ρ : ℝ => Real.exp (-d * ρ ^ 2 / 2)) (-d * ρ * Real.exp (-d * ρ ^ 2 / 2)) ρ := by
  have h : HasDerivAt (fun ρ : ℝ => -d * ρ ^ 2 / 2) (-d * ρ) ρ :=
    (((hasDerivAt_pow 2 ρ).const_mul (-d)).div_const 2).congr_deriv (by push_cast; ring)
  exact h.exp.congr_deriv (by ring)

lemma tendsto_exp2 {d : ℝ} (hd : 0 < d) : Tendsto (fun ρ : ℝ => Real.exp (-d * ρ ^ 2 / 2)) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  have h : Tendsto (fun ρ : ℝ => d / 2 * ρ ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by positivity)
  exact (tendsto_neg_atTop_atBot.comp h).congr fun ρ => by simp only [Function.comp]; ring

/-- `∫_r^∞ ρ e^{-dρ²/2} dρ = e^{-dr²/2}/d`. -/
lemma radial_out {d : ℝ} (hd : 0 < d) (r : ℝ) (hr : 0 < r) : ∫ ρ in Ioi r, ρ * Real.exp (-d * ρ ^ 2 / 2) = Real.exp (-d * r ^ 2 / 2) / d := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := r) (m := 0) (f := fun ρ => -(Real.exp (-d * ρ ^ 2 / 2) / d))
    (f' := fun ρ => ρ * Real.exp (-d * ρ ^ 2 / 2)) (by fun_prop)
    (fun ρ _ => ((hasDerivAt_exp2 d ρ).div_const d).neg.congr_deriv (by field_simp))
    (((int_gauss zero_le_one hd).mono_set (Ioi_subset_Ioi hr.le)).congr_fun (fun ρ _ => by simp only [Real.rpow_one]) measurableSet_Ioi)
    (by simpa using ((tendsto_exp2 hd).div_const d).neg)
  rw [h]; ring

/-- Integration by parts on `(0,r)`. -/
lemma radial_in {d ν : ℝ} (hd : 0 < d) (hν : 1 ≤ ν) {r : ℝ} (hr : 0 < r) :
    ∫ ρ in (0 : ℝ)..r, ρ ^ (2 * ν + 1) * Real.exp (-d * ρ ^ 2 / 2) =
      2 * ν / d * (∫ ρ in (0 : ℝ)..r, ρ ^ (2 * ν - 1) * Real.exp (-d * ρ ^ 2 / 2)) - r ^ (2 * ν) * Real.exp (-d * r ^ 2 / 2) / d := by
  have c1 : Continuous fun ρ : ℝ => ρ ^ (2 * ν + 1) * Real.exp (-d * ρ ^ 2 / 2) :=
    (Real.continuous_rpow_const (by linarith)).mul (by fun_prop)
  have c2 : Continuous fun ρ : ℝ => ρ ^ (2 * ν - 1) * Real.exp (-d * ρ ^ 2 / 2) :=
    (Real.continuous_rpow_const (by linarith)).mul (by fun_prop)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := r) (f := fun ρ : ℝ => -(ρ ^ (2 * ν) * Real.exp (-d * ρ ^ 2 / 2) / d))
    (f' := fun ρ => ρ ^ (2 * ν + 1) * Real.exp (-d * ρ ^ 2 / 2) - 2 * ν / d * (ρ ^ (2 * ν - 1) * Real.exp (-d * ρ ^ 2 / 2))) (fun ρ hρ => by
      rw [uIcc_of_le hr.le] at hρ
      have h1 := (((Real.hasDerivAt_rpow_const (x := ρ) (p := 2 * ν) (Or.inr (by linarith))).mul (hasDerivAt_exp2 d ρ)).div_const d).neg
      refine h1.congr_deriv ?_
      have e : ρ ^ (2 * ν + 1) = ρ ^ (2 * ν) * ρ := Real.rpow_add_one' hρ.1 (by linarith)
      rw [e]; field_simp; ring)
    ((c1.sub (c2.const_mul _)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (c1.intervalIntegrable _ _) ((c2.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    Real.zero_rpow (by linarith)] at h
  linear_combination h

/-- The inward derivative at `ξ`, `|ξ| = r`, of the solution of the heat equation, without the sign. -/
def Dt (ν d r s : ℝ) : ℝ := ν * r ^ (ν - 1) * (1 + d * s) ^ (-1 - ν) * Real.exp (-d * r ^ 2 / (2 * (1 + d * s)))

/-- The substitution `ρ = r (1+ds)^{-1/2}`. -/
lemma time_int {d ν : ℝ} (hd : 0 < d) (hν : 1 ≤ ν) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (Dt ν d r) (Ioi 0) ∧
    ∫ s in Ioi (0 : ℝ), Dt ν d r s = 2 * ν / d * r ^ (-ν - 1) * ∫ ρ in (0 : ℝ)..r, ρ ^ (2 * ν - 1) * Real.exp (-d * ρ ^ 2 / 2) := by
  have c2 : Continuous fun ρ : ℝ => ρ ^ (2 * ν - 1) * Real.exp (-d * ρ ^ 2 / 2) :=
    (Real.continuous_rpow_const (by linarith)).mul (by fun_prop)
  set Q : ℝ → ℝ := fun x => ∫ ρ in (0 : ℝ)..x, ρ ^ (2 * ν - 1) * Real.exp (-d * ρ ^ 2 / 2) with hQ
  have hQd : ∀ x, HasDerivAt Q (x ^ (2 * ν - 1) * Real.exp (-d * x ^ 2 / 2)) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (c2.intervalIntegrable _ _) (c2.stronglyMeasurableAtFilter _ _) c2.continuousAt
  set c := 2 * ν / d * r ^ (-ν - 1) with hc
  set x : ℝ → ℝ := fun s => r * (1 + d * s) ^ (-(1 / 2) : ℝ) with hx
  have hder : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (fun s => -(c * Q (x s))) (Dt ν d r s) s := by
    intro s hs
    have h0 : 0 < 1 + d * s := by have := mul_nonneg hd.le hs; linarith
    have h1 : HasDerivAt (fun s : ℝ => 1 + d * s) d s := by simpa using ((hasDerivAt_id s).const_mul d).const_add 1
    have h2 : HasDerivAt x (r * (d * (-(1 / 2)) * (1 + d * s) ^ (-(1 / 2) - 1 : ℝ))) s := (h1.rpow_const (Or.inl h0.ne')).const_mul r
    refine ((((hQd (x s)).comp s h2).const_mul c).neg).congr_deriv ?_
    have hx2 : x s ^ 2 = r ^ 2 / (1 + d * s) := by
      simp only [hx]
      rw [mul_pow, ← Real.rpow_natCast ((1 + d * s) ^ (-(1 / 2) : ℝ)) 2, ← Real.rpow_mul h0.le]
      norm_num
      rw [Real.rpow_neg_one, div_eq_mul_inv]
    have hx3 : x s ^ (2 * ν - 1) = r ^ (2 * ν - 1) * (1 + d * s) ^ (-(1 / 2) * (2 * ν - 1)) := by
      simp only [hx]
      rw [Real.mul_rpow hr.le (Real.rpow_nonneg h0.le _), ← Real.rpow_mul h0.le]
    have e1 : (1 + d * s) ^ (-1 - ν) = (1 + d * s) ^ (-(1 / 2) * (2 * ν - 1)) * (1 + d * s) ^ (-(1 / 2) - 1 : ℝ) := by
      rw [← Real.rpow_add h0]; congr 1; ring
    have e2 : r ^ (ν - 1) = r ^ (-ν - 1) * r ^ (2 * ν - 1) * r := by
      rw [← Real.rpow_add hr, ← Real.rpow_add_one hr.ne']; congr 1; ring
    have e3 : -d * r ^ 2 / (2 * (1 + d * s)) = -d * (r ^ 2 / (1 + d * s)) / 2 := by field_simp
    rw [Dt, hx2, hx3, e1, e2, e3, hc]
    field_simp
  have hpos : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ Dt ν d r s := fun s hs => by
    have h0 : 0 < 1 + d * s := by have := mul_pos hd hs; linarith
    unfold Dt; positivity
  have hlim : Tendsto (fun s => -(c * Q (x s))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => 1 + d * s) atTop atTop := tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hd)
    have h2 : Tendsto x atTop (𝓝 0) := by
      have h := ((tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).comp h1).const_mul r
      rw [mul_zero] at h
      exact h
    have h3 := ((hQd 0).continuousAt.tendsto.comp h2).const_mul c
    have h4 : Q 0 = 0 := intervalIntegral.integral_same
    rw [h4, mul_zero] at h3
    simpa using h3.neg
  have hi := integrableOn_Ioi_deriv_of_nonneg' hder hpos hlim
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hder hi hlim]
  simp only [hx, mul_zero, add_zero, Real.one_rpow, mul_one]
  ring

/-- **The radial integral.** -/
theorem radial {d p r : ℝ} (hd : 0 < d) {j : ℕ} (hν : 1 ≤ j * p) (hr : 0 < r) :
    ∫ ρ in Ioi (0 : ℝ), ρ ^ (j * p + 1) * Real.exp (-d * ρ ^ 2 / 2) * (rat ρ r ^ p) ^ j = r * ∫ s in Ioi (0 : ℝ), Dt (j * p) d r s := by
  set ν := j * p with hνd
  have hrp : ∀ ρ, 0 < ρ → (rat ρ r ^ p) ^ j = rat ρ r ^ ν := fun ρ hρ => by
    have : 0 ≤ rat ρ r := div_nonneg (le_min hρ.le hr.le) (hρ.le.trans (le_max_left _ _))
    rw [← Real.rpow_natCast, ← Real.rpow_mul this, hνd, mul_comm]
  have e1 : ∀ ρ ∈ Ioc (0 : ℝ) r, ρ ^ (ν + 1) * Real.exp (-d * ρ ^ 2 / 2) * (rat ρ r ^ p) ^ j = r ^ (-ν) * (ρ ^ (2 * ν + 1) * Real.exp (-d * ρ ^ 2 / 2)) := by
    intro ρ hρ
    rw [hrp ρ hρ.1, rat, min_eq_left hρ.2, max_eq_right hρ.2, Real.div_rpow hρ.1.le hr.le, Real.rpow_neg hr.le,
      show 2 * ν + 1 = (ν + 1) + ν by ring, Real.rpow_add hρ.1 (ν + 1) ν]
    ring
  have e2 : ∀ ρ ∈ Ioi r, ρ ^ (ν + 1) * Real.exp (-d * ρ ^ 2 / 2) * (rat ρ r ^ p) ^ j = r ^ ν * (ρ * Real.exp (-d * ρ ^ 2 / 2)) := by
    intro ρ hρ
    have h0 : 0 < ρ := hr.trans hρ
    have hρ' : r ≤ ρ := le_of_lt hρ
    rw [hrp ρ h0, rat, min_eq_right hρ', max_eq_left hρ', Real.div_rpow hr.le h0.le, Real.rpow_add_one h0.ne']
    have := (Real.rpow_pos_of_pos h0 ν).ne'
    field_simp
  have i1 : IntegrableOn (fun ρ : ℝ => ρ ^ (ν + 1) * Real.exp (-d * ρ ^ 2 / 2) * (rat ρ r ^ p) ^ j) (Ioc 0 r) :=
    IntegrableOn.congr_fun (f := fun ρ : ℝ => r ^ (-ν) * (ρ ^ (2 * ν + 1) * Real.exp (-d * ρ ^ 2 / 2)))
      (((int_gauss (m := 2 * ν + 1) (by linarith) hd).mono_set Ioc_subset_Ioi_self).const_mul _) (fun ρ hρ => (e1 ρ hρ).symm) measurableSet_Ioc
  have i2 : IntegrableOn (fun ρ : ℝ => ρ ^ (ν + 1) * Real.exp (-d * ρ ^ 2 / 2) * (rat ρ r ^ p) ^ j) (Ioi r) := by
    refine IntegrableOn.congr_fun (f := fun ρ : ℝ => r ^ ν * (ρ ^ (1 : ℝ) * Real.exp (-d * ρ ^ 2 / 2)))
      (((int_gauss zero_le_one hd).mono_set (Ioi_subset_Ioi hr.le)).const_mul _) (fun ρ hρ => ?_) measurableSet_Ioi
    simp only [Real.rpow_one]; exact (e2 ρ hρ).symm
  rw [← Ioc_union_Ioi_eq_Ioi hr.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 i2, setIntegral_congr_fun measurableSet_Ioc e1,
    setIntegral_congr_fun measurableSet_Ioi e2, integral_const_mul, integral_const_mul, radial_out hd r hr, ← intervalIntegral.integral_of_le hr.le,
    radial_in hd hν hr, Ioc_union_Ioi_eq_Ioi hr.le, (time_int hd hν hr).2]
  have h1 : r ^ (2 * ν) = r ^ ν * r ^ ν := by rw [← Real.rpow_add hr]; congr 1; ring
  have h2 : r ^ (-ν) * r ^ ν = 1 := by rw [← Real.rpow_add hr]; simp
  have h3 : r ^ (-ν) = r * r ^ (-ν - 1) := by rw [mul_comm, ← Real.rpow_add_one hr.ne']; congr 1; ring
  rw [h1]
  set I := ∫ ρ in (0 : ℝ)..r, ρ ^ (2 * ν - 1) * Real.exp (-d * ρ ^ 2 / 2)
  linear_combination (-(r ^ ν * Real.exp (-d * r ^ 2 / 2) / d)) * h2 + 2 * ν / d * I * h3

end MoT.S24N5A
