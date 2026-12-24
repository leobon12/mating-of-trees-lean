import MoT.Pf.S02_C3b
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Number 2.C3: consequences of the series of the killed kernel

The limit of `P_t(x,y)/h(x)` at the vertex, the bound by `h(x)` times a Gaussian, survival from the bisector, the
semigroup and integral identities of the entrance density, and the derivative of the kernel on the sides (the last one in `S02_C3b`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real ComplexConjugate

universe u

namespace MoT.Pf.S02_C3

open MoT.Lev InteractingSLE MoT.Pf.S02_C2i MoT.Pf.S02_C2ii MoT.Pf.S02_C2iii MoT.Pf.S02_C3a

local notation:10000 n " !" => Nat.factorial n

/-! ## (b): the bound by `h(x)` times a Gaussian -/

lemma abs_sin_nat_mul_le (n : ℕ) (x : ℝ) : |Real.sin (n * x)| ≤ n * |Real.sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℝ) * x = n * x + x := by push_cast; ring
    rw [e, Real.sin_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    push_cast
    rw [add_mul, one_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))

lemma sin_expo_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {x : ℂ} (hx : x ∈ sector θ) : 0 < Real.sin (π / θ * x.arg) := by
  have hθ0 := hθ.1
  refine Real.sin_pos_of_pos_of_lt_pi (mul_pos (div_pos Real.pi_pos hθ0) hx.1) ?_
  refine (mul_lt_mul_of_pos_left hx.2 (div_pos Real.pi_pos hθ0)).trans_eq ?_
  field_simp

lemma norm_pos_of_mem {θ : ℝ} {x : ℂ} (hx : x ∈ sector θ) : 0 < ‖x‖ := by
  refine norm_pos_iff.2 fun h => ?_
  have := hx.1
  rw [h, Complex.arg_zero] at this
  exact lt_irrefl _ this

lemma harm_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {x : ℂ} (hx : x ∈ sector θ) : 0 < harm (π / θ) x :=
  mul_pos (Real.rpow_pos_of_pos (norm_pos_of_mem hx) _) (sin_expo_pos hθ hx)

/-- `∑ n a^{np} / Γ(1+np) ≤ C (1+a²) e^a`. -/
lemma gamma_one_le {p : ℝ} (hp : 1 ≤ p) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 ≤ a →
    Summable (fun j : ℕ => ((j : ℝ) + 1) * a ^ (((j : ℝ) + 1) * p) / Real.Gamma (1 + ((j : ℝ) + 1) * p)) ∧
      ∑' j : ℕ, ((j : ℝ) + 1) * a ^ (((j : ℝ) + 1) * p) / Real.Gamma (1 + ((j : ℝ) + 1) * p)
        ≤ C * (1 + a ^ 2) * Real.exp a := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨C, hC0, hC⟩ := gammaSeries_bounds hp (show 1 ≤ 2 by norm_num)
  refine ⟨C, hC0, fun a ha => ?_⟩
  obtain ⟨hs, h1, h2⟩ := hC a ha
  simp only [pow_one] at hs h1 h2
  refine ⟨hs, ?_⟩
  have he : 1 ≤ Real.exp a := Real.one_le_exp ha
  rcases le_total 1 a with h | h
  · refine (h1 h).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC0) (Real.exp_pos _).le
    norm_num
  · refine (h2 h).trans ?_
    have h3 : a ^ p ≤ 1 := Real.rpow_le_one ha h hp0
    have h4 : (1 : ℝ) ≤ (1 + a ^ 2) * Real.exp a :=
      one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (sq_nonneg a)) he
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h3.trans h4) hC0

/-- One term of the series, divided by nothing: bounded by `h(x)` times a term free of `x`. -/
lemma abs_term_harm {θ t : ℝ} (hθ : θ ∈ Ioo 0 π) (ht : 0 < t) {x y : ℂ} (hx : x ∈ sector θ) (j m : ℕ)
    (hm : (m : ℝ) * (π / θ) ≤ (j : ℝ) * (π / θ)) (hx1 : ‖x‖ ≤ 1) :
    |besselI (((j : ℝ) + 1) * (π / θ)) (‖x‖ * ‖y‖ / t) * Real.sin (((j : ℝ) + 1) * (π / θ) * x.arg) *
        Real.sin (((j : ℝ) + 1) * (π / θ) * y.arg)|
      ≤ ‖x‖ ^ (((m : ℝ) + 1) * (π / θ)) * Real.sin (π / θ * x.arg) * Real.exp (‖y‖ / t) *
        (((j : ℝ) + 1) * (‖y‖ / (2 * t)) ^ (((j : ℝ) + 1) * (π / θ)) / Real.Gamma (1 + ((j : ℝ) + 1) * (π / θ))) := by
  have hp := one_le_expo hθ
  have hp0 : 0 ≤ π / θ := le_trans zero_le_one hp
  set ν : ℝ := ((j : ℝ) + 1) * (π / θ) with hν
  have hν0 : 0 ≤ ν := mul_nonneg (by positivity) hp0
  have hG : 0 < Real.Gamma (1 + ν) := Real.Gamma_pos_of_pos (by linarith)
  have hr := norm_pos_of_mem hx
  have hsin := sin_expo_pos hθ hx
  have hz : 0 ≤ ‖x‖ * ‖y‖ / t := by positivity
  have hb := besselI_bounds hν0 hz
  have hI : besselI ν (‖x‖ * ‖y‖ / t)
      ≤ ‖x‖ ^ (((m : ℝ) + 1) * (π / θ)) * (‖y‖ / (2 * t)) ^ ν * Real.exp (‖y‖ / t) / Real.Gamma (1 + ν) := by
    refine hb.2.2.trans (div_le_div_of_nonneg_right (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)) hG.le)
    · have e : ‖x‖ * ‖y‖ / t / 2 = ‖x‖ * (‖y‖ / (2 * t)) := by ring
      rw [e, Real.mul_rpow hr.le (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine Real.rpow_le_rpow_of_exponent_ge hr hx1 ?_
      rw [hν]
      linarith
    · refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ ht.le)
      exact mul_le_of_le_one_left (norm_nonneg _) hx1
  have hs : |Real.sin (ν * x.arg)| ≤ ((j : ℝ) + 1) * Real.sin (π / θ * x.arg) := by
    have := abs_sin_nat_mul_le (j + 1) (π / θ * x.arg)
    rw [abs_of_pos hsin] at this
    push_cast at this
    rwa [hν, mul_assoc]
  rw [abs_mul, abs_mul, abs_of_nonneg hb.2.1]
  refine (mul_le_of_le_one_right (mul_nonneg hb.2.1 (abs_nonneg _)) (Real.abs_sin_le_one _)).trans ?_
  refine (mul_le_mul hI hs (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

lemma abs_coneKernel_le_harm {θ t₀ t₁ : ℝ} (hθ : θ ∈ Ioo 0 π) (h₀ : 0 < t₀) (h₁ : t₀ ≤ t₁) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ t ∈ Icc t₀ t₁, ∀ x ∈ sector θ, ‖x‖ ≤ 1 → ∀ y : ℂ,
      |coneKernel θ t x y| ≤ C * harm (π / θ) x * Real.exp (-c * ‖y‖ ^ 2) := by
  have hθ0 := hθ.1
  have hp := one_le_expo hθ
  have hp0 : 0 ≤ π / θ := le_trans zero_le_one hp
  have ht₁ : 0 < t₁ := h₀.trans_le h₁
  obtain ⟨C, hC0, hC⟩ := gamma_one_le hp
  set b : ℝ := 5 / (2 * t₀) with hb
  refine ⟨2 / (θ * t₀) * C * Real.exp (b ^ 2 * t₁), 1 / (4 * t₁), by positivity, by positivity,
    fun t ht x hx hx1 y => ?_⟩
  have ht0 : 0 < t := h₀.trans_le ht.1
  set s := ‖y‖ with hs
  have hs0 : 0 ≤ s := norm_nonneg _
  set a : ℝ := s / (2 * t) with ha
  have ha0 : 0 ≤ a := by positivity
  have hh := harm_pos hθ hx
  obtain ⟨hsum, hle⟩ := hC a ha0
  set S : ℝ := ∑' j : ℕ, besselI (((j : ℝ) + 1) * (π / θ)) (‖x‖ * s / t) * Real.sin (((j : ℝ) + 1) * (π / θ) * x.arg) *
    Real.sin (((j : ℝ) + 1) * (π / θ) * y.arg) with hS
  have hSle : |S| ≤ harm (π / θ) x * Real.exp (s / t) * (C * (1 + a ^ 2) * Real.exp a) := by
    have hbound : ∀ j : ℕ, ‖besselI (((j : ℝ) + 1) * (π / θ)) (‖x‖ * s / t) *
        Real.sin (((j : ℝ) + 1) * (π / θ) * x.arg) * Real.sin (((j : ℝ) + 1) * (π / θ) * y.arg)‖
        ≤ harm (π / θ) x * Real.exp (s / t) *
          (((j : ℝ) + 1) * a ^ (((j : ℝ) + 1) * (π / θ)) / Real.Gamma (1 + ((j : ℝ) + 1) * (π / θ))) := by
      intro j
      have := abs_term_harm hθ ht0 hx (y := y) j 0 (by
        rw [Nat.cast_zero, zero_mul]
        exact mul_nonneg (Nat.cast_nonneg _) hp0) hx1
      rw [Nat.cast_zero, zero_add, one_mul] at this
      rw [Real.norm_eq_abs]
      exact this
    have h1 := tsum_of_norm_bounded ((hsum.hasSum).mul_left (harm (π / θ) x * Real.exp (s / t))) hbound
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hle (mul_nonneg hh.le (Real.exp_pos _).le))
  have hpre : 2 / (θ * t) ≤ 2 / (θ * t₀) := by
    refine div_le_div_of_nonneg_left (by norm_num) (mul_pos hθ0 h₀) ?_
    exact mul_le_mul_of_nonneg_left ht.1 hθ0.le
  have hexp : Real.exp (-(‖x‖ ^ 2 + s ^ 2) / (2 * t)) * (Real.exp (s / t) * ((1 + a ^ 2) * Real.exp a))
      ≤ Real.exp (b ^ 2 * t₁) * Real.exp (-(1 / (4 * t₁)) * s ^ 2) := by
    have h1 : 1 + a ^ 2 ≤ Real.exp (2 * a) := by
      have h2 := Real.add_one_le_exp a
      have h3 : (1 + a) ^ 2 ≤ Real.exp a ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      rw [← Real.exp_nat_mul] at h3
      push_cast at h3
      nlinarith
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
      (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
    simp only [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e1 : -(‖x‖ ^ 2 + s ^ 2) / (2 * t) ≤ -(s ^ 2) / (2 * t₁) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div₀ (by positivity) (le_add_of_nonneg_left (sq_nonneg _)) (by positivity) (by linarith [ht.2])
    have e2 : s / t + (2 * a + a) ≤ b * s := by
      have e3 : s / t + (2 * a + a) = 5 / 2 * s / t := by rw [ha]; field_simp; ring
      have e4 : b * s = 5 / 2 * s / t₀ := by rw [hb]; field_simp
      rw [e3, e4]
      exact div_le_div_of_nonneg_left (by positivity) h₀ ht.1
    have e5 : b * s - s ^ 2 / (2 * t₁) ≤ b ^ 2 * t₁ - 1 / (4 * t₁) * s ^ 2 := by
      have h : 0 ≤ (s / (2 * t₁) - b) ^ 2 * t₁ := mul_nonneg (sq_nonneg _) ht₁.le
      have e : (s / (2 * t₁) - b) ^ 2 * t₁
          = (b ^ 2 * t₁ - 1 / (4 * t₁) * s ^ 2) - (b * s - s ^ 2 / (2 * t₁)) := by
        field_simp
        ring
      linarith
    have e6 : -(s ^ 2) / (2 * t₁) = -(s ^ 2 / (2 * t₁)) := neg_div _ _
    linarith
  unfold coneKernel
  rw [← hs, ← hS, abs_mul, abs_of_nonneg (by positivity)]
  calc 2 / (θ * t) * Real.exp (-(‖x‖ ^ 2 + s ^ 2) / (2 * t)) * |S|
      ≤ 2 / (θ * t₀) * Real.exp (-(‖x‖ ^ 2 + s ^ 2) / (2 * t)) *
          (harm (π / θ) x * Real.exp (s / t) * (C * (1 + a ^ 2) * Real.exp a)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hpre (Real.exp_pos _).le) hSle (abs_nonneg _) (by positivity)
    _ = 2 / (θ * t₀) * C * harm (π / θ) x *
          (Real.exp (-(‖x‖ ^ 2 + s ^ 2) / (2 * t)) * (Real.exp (s / t) * ((1 + a ^ 2) * Real.exp a))) := by ring
    _ ≤ 2 / (θ * t₀) * C * harm (π / θ) x * (Real.exp (b ^ 2 * t₁) * Real.exp (-(1 / (4 * t₁)) * s ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg (by positivity) hh.le)
    _ = _ := by ring

/-- (b) The bound by `h(x)` times a Gaussian in `y`. -/
theorem coneKernel_le_harm {θ t₀ t₁ : ℝ} (hθ : θ ∈ Ioo 0 π) (h₀ : 0 < t₀) (h₁ : t₀ ≤ t₁) :
    ∃ C c : ℝ, 0 < c ∧ ∀ t ∈ Icc t₀ t₁, ∀ x ∈ sector θ, ‖x‖ ≤ 1 → ∀ y ∈ sector θ,
      coneKernel θ t x y ≤ C * harm (π / θ) x * Real.exp (-c * ‖y‖ ^ 2) := by
  obtain ⟨C, c, _, hc, h⟩ := abs_coneKernel_le_harm hθ h₀ h₁
  exact ⟨C, c, hc, fun t ht x hx hx1 y _ => (le_abs_self _).trans (h t ht x hx hx1 y)⟩

/-! ## (a): the limit at the vertex -/

lemma besselI_ge {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 ≤ z) : (z / 2) ^ ν / Real.Gamma (ν + 1) ≤ besselI ν z := by
  have h := (besselI_bounds hν hz).1.le_tsum 0 (fun m _ => term_nonneg hν hz m)
  simpa [besselI] using h

lemma entrance_eq {θ t : ℝ} (hθ : θ ∈ Ioo 0 π) (ht : 0 < t) (y : ℂ) :
    entrance (π / θ) t y = 2 / (θ * t) * Real.exp (-‖y‖ ^ 2 / (2 * t)) *
      ((‖y‖ / (2 * t)) ^ (π / θ) / Real.Gamma (π / θ + 1)) * Real.sin (π / θ * y.arg) := by
  have hθ0 := hθ.1.ne'
  have hp : 0 ≤ π / θ := le_trans zero_le_one (one_le_expo hθ)
  have hG : Real.Gamma (π / θ + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2t : 0 < 2 * t := by positivity
  have h2 : (2 : ℝ) ^ (π / θ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have htp : t ^ (π / θ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have e1 : t ^ (-(π / θ) - 1) = (t ^ (π / θ))⁻¹ * t⁻¹ := by
    rw [Real.rpow_sub ht, Real.rpow_neg ht.le, Real.rpow_one, div_eq_mul_inv]
  have e2 : (‖y‖ / (2 * t)) ^ (π / θ) = ‖y‖ ^ (π / θ) / (2 ^ (π / θ) * t ^ (π / θ)) := by
    rw [Real.div_rpow (norm_nonneg _) h2t.le, Real.mul_rpow two_pos.le ht.le]
  unfold entrance bConst harm
  rw [e1, e2]
  have hπ := Real.pi_ne_zero
  field_simp

/-- (a) `P_t(x,y)/h(x) → f_t(y)` as `x → 0` in the sector, uniformly for `t` in a compact set and `y` bounded. -/
theorem tendsto_coneKernel_div_harm {θ t₀ t₁ R : ℝ} (hθ : θ ∈ Ioo 0 π) (h₀ : 0 < t₀) :
    TendstoUniformlyOn (fun (x : ℂ) (q : ℝ × ℂ) => coneKernel θ q.1 x q.2 / harm (π / θ) x)
      (fun q => entrance (π / θ) q.1 q.2) (𝓝[sector θ] 0)
      (Icc t₀ t₁ ×ˢ {y : ℂ | y ∈ sector θ ∧ ‖y‖ ≤ R}) := by
  have hθ0 := hθ.1
  have hp := one_le_expo hθ
  set p : ℝ := π / θ with hpdef
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hpne : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  obtain ⟨C, hC0, hC⟩ := gamma_one_le hp
  set R' : ℝ := max R 0 with hR'
  have hR0 : 0 ≤ R' := le_max_right _ _
  set A : ℝ := R' / (2 * t₀) with hA
  have hA0 : 0 ≤ A := by positivity
  set S : ℝ := ∑' j : ℕ, ((j : ℝ) + 1) * A ^ (((j : ℝ) + 1) * p) / Real.Gamma (1 + ((j : ℝ) + 1) * p) with hSdef
  have hGp : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by linarith)
  set g : ℝ → ℝ := fun r => 2 / (θ * t₀) * (A ^ p / Real.Gamma (p + 1) *
    ((1 - Real.exp (-r ^ 2 / (2 * t₀))) + (Real.exp (r * R' / t₀) - 1)) + Real.exp (R' / t₀) * S * r ^ p) with hg
  have hg0 : Tendsto (fun x : ℂ => g ‖x‖) (𝓝[sector θ] 0) (𝓝 0) := by
    have hc : Continuous g := by
      have h1 : Continuous fun r : ℝ => r ^ p := Real.continuous_rpow_const hp0
      fun_prop
    have h0 : g 0 = 0 := by simp [hg, Real.zero_rpow hpne]
    have := (hc.comp continuous_norm).tendsto (0 : ℂ)
    simp only [Function.comp_def, norm_zero, h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  have h1 : ∀ᶠ x : ℂ in 𝓝[sector θ] 0, ‖x‖ ≤ 1 := by
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with x hx
    simpa using hx
  filter_upwards [hg0.eventually (Iio_mem_nhds hε), h1, self_mem_nhdsWithin] with x hxg hx1 hx
  rintro ⟨t, y⟩ ⟨ht, hy, hyR⟩
  refine lt_of_le_of_lt ?_ hxg
  have ht0 : 0 < t := h₀.trans_le ht.1
  have hr := norm_pos_of_mem hx
  have hh := harm_pos hθ hx
  have hsin := sin_expo_pos hθ hx
  rw [← hpdef] at hh hsin
  set r := ‖x‖ with hrdef
  set s := ‖y‖ with hsdef
  have hs0 : 0 ≤ s := norm_nonneg _
  have hsR : s ≤ R' := hyR.trans (le_max_left _ _)
  set a : ℝ := s / (2 * t) with ha
  have ha0 : 0 ≤ a := by positivity
  have haA : a ≤ A := div_le_div₀ hR0 hsR (by positivity) (by linarith [ht.1])
  set z : ℝ := r * s / t with hz
  have hz0 : 0 ≤ z := by positivity
  have hzR : z ≤ r * R' / t₀ :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsR hr.le) h₀ ht.1
  set f : ℕ → ℝ := fun j => besselI (((j : ℝ) + 1) * p) z * Real.sin (((j : ℝ) + 1) * p * x.arg) *
    Real.sin (((j : ℝ) + 1) * p * y.arg) with hf
  have hfs : Summable f := (summable_coneKernel hθ ht0 x y).of_abs
  set T : ℝ := ∑' j : ℕ, f (j + 1) with hT
  have hsplit : ∑' j, f j = besselI p z * Real.sin (p * x.arg) * Real.sin (p * y.arg) + T := by
    rw [hfs.tsum_eq_zero_add]
    simp only [hf, hT, Nat.cast_zero, zero_add, one_mul]
  have hTle : |T| ≤ r ^ p * Real.sin (p * x.arg) * (r ^ p * Real.exp (R' / t₀) * S) := by
    obtain ⟨hsum, _⟩ := hC A hA0
    have hbound : ∀ j : ℕ, ‖f (j + 1)‖ ≤ r ^ (2 * p) * Real.sin (p * x.arg) * Real.exp (R' / t₀) *
        ((((j + 1 : ℕ) : ℝ) + 1) * A ^ ((((j + 1 : ℕ) : ℝ) + 1) * p) /
          Real.Gamma (1 + (((j + 1 : ℕ) : ℝ) + 1) * p)) := by
      intro j
      have hm : ((1 : ℕ) : ℝ) * (π / θ) ≤ ((j + 1 : ℕ) : ℝ) * (π / θ) := by
        rw [← hpdef]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)) hp0
      have := abs_term_harm hθ ht0 hx (y := y) (j + 1) 1 hm hx1
      rw [← hpdef, ← hrdef, ← hsdef] at this
      rw [Real.norm_eq_abs]
      refine this.trans ?_
      have e : (((1 : ℕ) : ℝ) + 1) * p = 2 * p := by norm_num
      rw [e, ← ha]
      have hG : 0 < Real.Gamma (1 + (((j + 1 : ℕ) : ℝ) + 1) * p) :=
        Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by positivity) hp0))
      have hexp : Real.exp (s / t) ≤ Real.exp (R' / t₀) := Real.exp_le_exp.2 (div_le_div₀ hR0 hsR h₀ ht.1)
      have hpow : a ^ ((((j + 1 : ℕ) : ℝ) + 1) * p) ≤ A ^ ((((j + 1 : ℕ) : ℝ) + 1) * p) :=
        Real.rpow_le_rpow ha0 haA (mul_nonneg (by positivity) hp0)
      refine mul_le_mul (mul_le_mul_of_nonneg_left hexp (mul_nonneg (by positivity) hsin.le)) ?_ ?_
        (mul_nonneg (mul_nonneg (by positivity) hsin.le) (Real.exp_pos _).le)
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hG.le
      · exact div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ha0 _)) hG.le
    have htail : Summable (fun j : ℕ => ((((j + 1 : ℕ) : ℝ) + 1) * A ^ ((((j + 1 : ℕ) : ℝ) + 1) * p) /
        Real.Gamma (1 + (((j + 1 : ℕ) : ℝ) + 1) * p))) := (summable_nat_add_iff 1).2 hsum
    have htle : ∑' j : ℕ, ((((j + 1 : ℕ) : ℝ) + 1) * A ^ ((((j + 1 : ℕ) : ℝ) + 1) * p) /
        Real.Gamma (1 + (((j + 1 : ℕ) : ℝ) + 1) * p)) ≤ S := by
      rw [hSdef, hsum.tsum_eq_zero_add]
      refine le_add_of_nonneg_left (div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hA0 _)) ?_)
      exact (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by positivity) hp0))).le
    have h2 := tsum_of_norm_bounded (htail.hasSum.mul_left (r ^ (2 * p) * Real.sin (p * x.arg) * Real.exp (R' / t₀)))
      hbound
    rw [Real.norm_eq_abs] at h2
    refine h2.trans ((mul_le_mul_of_nonneg_left htle
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) hsin.le) (Real.exp_pos _).le)).trans_eq ?_)
    rw [two_mul, Real.rpow_add hr]
    ring
  set D : ℝ := Real.exp (-r ^ 2 / (2 * t)) * (besselI p z / r ^ p) - a ^ p / Real.Gamma (p + 1) with hD
  have hrp : 0 < r ^ p := Real.rpow_pos_of_pos hr _
  have hDle : |D| ≤ A ^ p / Real.Gamma (p + 1) *
      ((1 - Real.exp (-r ^ 2 / (2 * t₀))) + (Real.exp (r * R' / t₀) - 1)) := by
    have hzr : (z / 2) ^ p = r ^ p * a ^ p := by
      have e : z / 2 = r * a := by rw [hz, ha]; ring
      rw [e, Real.mul_rpow hr.le ha0]
    set c : ℝ := a ^ p / Real.Gamma (p + 1) with hc
    have hc0 : 0 ≤ c := div_nonneg (Real.rpow_nonneg ha0 _) hGp.le
    have hcA : c ≤ A ^ p / Real.Gamma (p + 1) :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow ha0 haA hp0) hGp.le
    have hlow : c ≤ besselI p z / r ^ p := by
      rw [le_div_iff₀ hrp]
      refine le_of_eq_of_le ?_ (besselI_ge hp0 hz0)
      rw [hzr, hc]
      ring
    have hupp : besselI p z / r ^ p ≤ c * Real.exp (r * R' / t₀) := by
      rw [div_le_iff₀ hrp]
      refine (besselI_bounds hp0 hz0).2.2.trans ?_
      rw [hzr, add_comm 1 p]
      have e : r ^ p * a ^ p * Real.exp z / Real.Gamma (p + 1) = c * Real.exp z * r ^ p := by rw [hc]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hzR) hc0) hrp.le
    have he1 : Real.exp (-r ^ 2 / (2 * t)) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity))
    have he2 : Real.exp (-r ^ 2 / (2 * t₀)) ≤ Real.exp (-r ^ 2 / (2 * t)) := by
      refine Real.exp_le_exp.2 ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [ht.1])
    have he3 : 1 ≤ Real.exp (r * R' / t₀) := Real.one_le_exp (by positivity)
    have he4 : Real.exp (-r ^ 2 / (2 * t₀)) ≤ 1 := he2.trans he1
    have hI0 : 0 ≤ besselI p z / r ^ p := hc0.trans hlow
    have hup : D ≤ c * (Real.exp (r * R' / t₀) - 1) := by
      have := (mul_le_of_le_one_left hI0 he1).trans hupp
      rw [hD]
      linarith
    have hdown : -(c * (1 - Real.exp (-r ^ 2 / (2 * t₀)))) ≤ D := by
      have := mul_le_mul he2 hlow hc0 (Real.exp_pos _).le
      rw [hD]
      linarith
    have hn1 : 0 ≤ c * (1 - Real.exp (-r ^ 2 / (2 * t₀))) := mul_nonneg hc0 (by linarith)
    have hn2 : 0 ≤ c * (Real.exp (r * R' / t₀) - 1) := mul_nonneg hc0 (by linarith)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hcA (by linarith))
    rw [mul_add, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hdiff : coneKernel θ t x y / harm p x - entrance p t y
      = 2 / (θ * t) * Real.exp (-s ^ 2 / (2 * t)) * Real.sin (p * y.arg) * D +
        2 / (θ * t) * Real.exp (-(r ^ 2 + s ^ 2) / (2 * t)) * (T / harm p x) := by
    have hk : coneKernel θ t x y = 2 / (θ * t) * Real.exp (-(r ^ 2 + s ^ 2) / (2 * t)) * ∑' j, f j := rfl
    have he : Real.exp (-(r ^ 2 + s ^ 2) / (2 * t))
        = Real.exp (-r ^ 2 / (2 * t)) * Real.exp (-s ^ 2 / (2 * t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hent := entrance_eq hθ ht0 y
    rw [← hpdef, ← hsdef, ← ha] at hent
    have hsx := hsin.ne'
    have hrx := hrp.ne'
    rw [hk, hsplit, hent, he, hD]
    unfold harm
    rw [← hrdef]
    field_simp
    ring
  have hfirst : |2 / (θ * t) * Real.exp (-s ^ 2 / (2 * t)) * Real.sin (p * y.arg) * D|
      ≤ 2 / (θ * t₀) * (A ^ p / Real.Gamma (p + 1) *
        ((1 - Real.exp (-r ^ 2 / (2 * t₀))) + (Real.exp (r * R' / t₀) - 1))) := by
    have he : Real.exp (-s ^ 2 / (2 * t)) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity))
    have hpre : 2 / (θ * t) ≤ 2 / (θ * t₀) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos hθ0 h₀) (mul_le_mul_of_nonneg_left ht.1 hθ0.le)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (θ * t) * Real.exp (-s ^ 2 / (2 * t)))]
    refine mul_le_mul ?_ hDle (abs_nonneg _) (by positivity)
    refine (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans ?_
    exact (mul_le_of_le_one_right (by positivity) he).trans hpre
  have hsecond : |2 / (θ * t) * Real.exp (-(r ^ 2 + s ^ 2) / (2 * t)) * (T / harm p x)|
      ≤ 2 / (θ * t₀) * (Real.exp (R' / t₀) * S * r ^ p) := by
    have he : Real.exp (-(r ^ 2 + s ^ 2) / (2 * t)) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) (by positivity))
    have hpre : 2 / (θ * t) ≤ 2 / (θ * t₀) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos hθ0 h₀) (mul_le_mul_of_nonneg_left ht.1 hθ0.le)
    have hT' : |T / harm p x| ≤ Real.exp (R' / t₀) * S * r ^ p := by
      rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
      refine hTle.trans_eq ?_
      unfold harm
      rw [← hrdef]
      ring
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (θ * t) * Real.exp (-(r ^ 2 + s ^ 2) / (2 * t)))]
    refine mul_le_mul ?_ hT' (abs_nonneg _) (by positivity)
    exact (mul_le_of_le_one_right (by positivity) he).trans hpre
  rw [dist_comm, Real.dist_eq, hdiff]
  refine (abs_add_le _ _).trans ((add_le_add hfirst hsecond).trans_eq ?_)
  simp only [hg]
  ring

/-! ## (a'): the limit in `L¹` -/

lemma measurable_entrance (p t : ℝ) : Measurable (entrance p t) := by
  unfold entrance harm
  fun_prop

lemma eventually_norm_le_one (θ : ℝ) : ∀ᶠ x : ℂ in 𝓝[sector θ] 0, x ∈ sector θ ∧ ‖x‖ ≤ 1 := by
  have h1 : ∀ᶠ x : ℂ in 𝓝[sector θ] 0, ‖x‖ ≤ 1 := by
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with x hx
    simpa using hx
  filter_upwards [self_mem_nhdsWithin, h1] with x hx hx1 using ⟨hx, hx1⟩

lemma neBot_vertex {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : (𝓝[sector θ] (0 : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  have htend : Tendsto (fun r : ℝ => (r : ℂ) * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun r : ℝ => (r : ℂ) * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h1 := hθ.1
  have h2 := hθ.2
  have harg : ((r : ℂ) * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)).arg = θ / 2 := by
    rw [Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith [Real.pi_pos], by linarith⟩
  exact ⟨by rw [harg]; linarith, by rw [harg]; linarith⟩

/-- The entrance density obeys the Gaussian bound of the kernel. -/
lemma abs_entrance_le {θ t C c : ℝ} (hθ : θ ∈ Ioo 0 π) (ht : 0 < t)
    (hC : ∀ x ∈ sector θ, ‖x‖ ≤ 1 → ∀ y : ℂ, |coneKernel θ t x y| ≤ C * harm (π / θ) x * Real.exp (-c * ‖y‖ ^ 2))
    {y : ℂ} (hy : y ∈ sector θ) :
    Tendsto (fun x => coneKernel θ t x y / harm (π / θ) x) (𝓝[sector θ] 0) (𝓝 (entrance (π / θ) t y)) ∧
      |entrance (π / θ) t y| ≤ C * Real.exp (-c * ‖y‖ ^ 2) := by
  have h1 : Tendsto (fun x => coneKernel θ t x y / harm (π / θ) x) (𝓝[sector θ] 0) (𝓝 (entrance (π / θ) t y)) :=
    (tendsto_coneKernel_div_harm (t₀ := t) (t₁ := t) (R := ‖y‖) hθ ht).tendsto_at
      (x := (t, y)) ⟨⟨le_rfl, le_rfl⟩, hy, le_rfl⟩
  refine ⟨h1, ?_⟩
  have := neBot_vertex hθ
  refine le_of_tendsto h1.abs ?_
  filter_upwards [eventually_norm_le_one θ] with x hx
  have hh := harm_pos hθ hx.1
  rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
  refine (hC x hx.1 hx.2 y).trans_eq ?_
  ring

/-- (a') The limit of (a) also holds in `L¹(dy)`. -/
theorem tendsto_integral_coneKernel_div_harm {θ t : ℝ} (hθ : θ ∈ Ioo 0 π) (ht : 0 < t) :
    Tendsto (fun x : ℂ => ∫ y in sector θ, |coneKernel θ t x y / harm (π / θ) x - entrance (π / θ) t y|)
      (𝓝[sector θ] 0) (𝓝 0) := by
  obtain ⟨C, c, _, hc, h⟩ := abs_coneKernel_le_harm hθ ht le_rfl
  have hC := h t ⟨le_rfl, le_rfl⟩
  have hSm := (isOpen_sector hθ).measurableSet
  have hDCT := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[sector θ] (0 : ℂ))
    (μ := volume.restrict (sector θ))
    (F := fun x y => |coneKernel θ t x y / harm (π / θ) x - entrance (π / θ) t y|) (f := fun _ => (0 : ℝ))
    (fun y => 2 * (C * Real.exp (-c * ‖y‖ ^ 2)))
    (Eventually.of_forall fun x => by
      simp only [← Real.norm_eq_abs]
      exact (((measurable_coneKernel hθ x).div_const _).sub (measurable_entrance _ _)).norm.aestronglyMeasurable)
    (by
      filter_upwards [eventually_norm_le_one θ] with x hx
      refine (ae_restrict_iff' hSm).2 (Eventually.of_forall fun y hy => ?_)
      have hh := harm_pos hθ hx.1
      have h1 : |coneKernel θ t x y / harm (π / θ) x| ≤ C * Real.exp (-c * ‖y‖ ^ 2) := by
        rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
        refine (hC x hx.1 hx.2 y).trans_eq ?_
        ring
      have h2 := (abs_entrance_le hθ ht hC hy).2
      rw [Real.norm_eq_abs, abs_abs, two_mul]
      exact (abs_sub _ _).trans (add_le_add h1 h2))
    (((integrable_gauss_complex hc).const_mul C).const_mul 2).integrableOn
    ((ae_restrict_iff' hSm).2 (Eventually.of_forall fun y hy => by
      have h1 := ((abs_entrance_le hθ ht hC hy).1.sub_const (entrance (π / θ) t y)).abs
      rwa [sub_self, abs_zero] at h1))
  simpa using hDCT

/-! ## (d): identities of the entrance density -/

lemma coneKernel_comm (θ t : ℝ) (x y : ℂ) : coneKernel θ t x y = coneKernel θ t y x := by
  unfold coneKernel
  rw [mul_comm ‖x‖, add_comm (‖x‖ ^ 2)]
  congr 1
  exact tsum_congr fun j => by ring

/-- (d) `f_s P_t = f_{s+t}`. -/
theorem entrance_semigroup {θ s t : ℝ} (hθ : θ ∈ Ioo 0 π) (hs : 0 < s) (ht : 0 < t) {z : ℂ} (hz : z ∈ sector θ) :
    ∫ y in sector θ, entrance (π / θ) s y * coneKernel θ t y z = entrance (π / θ) (s + t) z := by
  set p : ℝ := π / θ with hp
  have h := integral_coneKernel_testFn (d := 1 / s) hθ ht (by positivity) 1 le_rfl hz
  simp only [Nat.cast_one, one_mul, ← hp] at h
  have e1 : ∀ y : ℂ, entrance p s y * coneKernel θ t y z
      = bConst p * s ^ (-p - 1) * (coneKernel θ t z y * testFn p (1 / s) 0 y) := by
    intro y
    have e : -‖y‖ ^ 2 / (2 * s) = -(1 / s) * ‖y‖ ^ 2 / (2 * (1 + 1 / s * 0)) := by
      rw [mul_zero, add_zero, mul_one]
      field_simp
    rw [coneKernel_comm θ t y z]
    unfold entrance harm testFn
    rw [← e, mul_zero, add_zero, Real.one_rpow, one_mul]
    ring
  simp only [e1]
  rw [integral_const_mul, h]
  have h1 : (0 : ℝ) < 1 + 1 / s * t := by positivity
  have e2 : s ^ (-p - 1) * (1 + 1 / s * t) ^ (-1 - p) = (s + t) ^ (-p - 1) := by
    have e3 : -1 - p = -p - 1 := by ring
    rw [e3, ← Real.mul_rpow hs.le h1.le]
    congr 1
    field_simp
  have e4 : -(1 / s) * ‖z‖ ^ 2 / (2 * (1 + 1 / s * t)) = -‖z‖ ^ 2 / (2 * (s + t)) := by
    have : s + t ≠ 0 := (add_pos hs ht).ne'
    field_simp
  unfold testFn entrance harm
  rw [e4, ← e2]
  ring

/-- An integral over the sector in polar coordinates, for a product. -/
lemma integral_sector_prod {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (F : ℂ → ℝ) (g k : ℝ → ℝ)
    (h : ∀ r : ℝ, 0 < r → ∀ φ ∈ Ioo 0 θ,
      r * F ((r : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I)) = g r * k φ) :
    ∫ y in sector θ, F y = (∫ r in Ioi (0 : ℝ), g r) * ∫ φ in Ioo 0 θ, k φ := by
  have hSm := (isOpen_sector hθ).measurableSet
  rw [← integral_indicator hSm, ← Complex.integral_comp_polarCoord_symm]
  have key : ∀ q ∈ polarCoord.target, q.1 • (sector θ).indicator F (Complex.polarCoord.symm q)
      = (Ioi (0 : ℝ) ×ˢ Ioo 0 θ).indicator (fun q => g q.1 * k q.2) q := by
    intro q hq
    rw [polarCoord_target] at hq
    obtain ⟨hr, hφ⟩ := hq
    have hsymm : Complex.polarCoord.symm q = (q.1 : ℂ) * (Complex.cos q.2 + Complex.sin q.2 * Complex.I) := by
      rw [Complex.polarCoord_symm_apply, Complex.ofReal_cos, Complex.ofReal_sin]
    have harg : (Complex.polarCoord.symm q).arg = q.2 := by
      rw [hsymm]
      exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨hφ.1, hφ.2.le⟩
    have hiff : Complex.polarCoord.symm q ∈ sector θ ↔ q ∈ Ioi (0 : ℝ) ×ˢ Ioo 0 θ := by
      show 0 < _ ∧ _ < θ ↔ _
      rw [harg]
      exact ⟨fun h' => ⟨hr, h'⟩, fun h' => h'.2⟩
    by_cases hm : q ∈ Ioi (0 : ℝ) ×ˢ Ioo 0 θ
    · rw [indicator_of_mem (hiff.2 hm), indicator_of_mem hm, smul_eq_mul, hsymm]
      exact h q.1 hm.1 q.2 hm.2
    · rw [indicator_of_notMem (mt hiff.1 hm), indicator_of_notMem hm, smul_zero]
  have hsub : Ioi (0 : ℝ) ×ˢ Ioo 0 θ ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact Set.prod_mono subset_rfl (Ioo_subset_Ioo (by linarith [Real.pi_pos]) hθ.2.le)
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet key,
    setIntegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo), inter_eq_right.2 hsub,
    Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_mul]

lemma integral_sin_sq_expo {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : ∫ φ in Ioo 0 θ, Real.sin (π / θ * φ) ^ 2 = θ / 2 := by
  have hθ0 := hθ.1.ne'
  have hp : π / θ ≠ 0 := div_ne_zero Real.pi_ne_zero hθ0
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hθ.1.le,
    intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) hp, mul_zero, div_mul_cancel₀ π hθ0,
    integral_sin_sq]
  simp only [Real.sin_zero, Real.sin_pi, zero_mul, sub_zero, zero_add, smul_eq_mul]
  field_simp

/-- (d) `∫ f_t h = 1`. -/
theorem integral_entrance_harm {θ t : ℝ} (hθ : θ ∈ Ioo 0 π) (ht : 0 < t) :
    ∫ y in sector θ, entrance (π / θ) t y * harm (π / θ) y = 1 := by
  have hθ0 := hθ.1.ne'
  set p : ℝ := π / θ with hp
  have hp0 : 0 ≤ p := le_trans zero_le_one (one_le_expo hθ)
  have hG : Real.Gamma (p + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h := integral_sector_prod hθ (fun y => entrance p t y * harm p y)
    (fun r => bConst p * t ^ (-p - 1) * (r ^ (2 * p + 1) * Real.exp (-(1 / (2 * t)) * r ^ (2 : ℝ))))
    (fun φ => Real.sin (p * φ) ^ 2) (fun r hr φ hφ => by
      have hπ := hθ.2
      have harg : ((r : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I)).arg = φ :=
        Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith [Real.pi_pos, hφ.1], by linarith [hφ.2]⟩
      have hn : ‖(r : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I)‖ = r := by
        rw [norm_mul, Complex.norm_cos_add_sin_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
      have e1 : r ^ (2 * p + 1) = r ^ p * r ^ p * r := by
        rw [Real.rpow_add hr, two_mul, Real.rpow_add hr, Real.rpow_one]
      have e2 : -r ^ 2 / (2 * t) = -(1 / (2 * t)) * r ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        ring
      unfold entrance harm
      rw [harg, hn, e1, e2]
      ring)
  rw [h, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2 * p + 1) (b := 1 / (2 * t)) two_pos (by linarith)
      (by positivity), integral_sin_sq_expo hθ]
  have h2t : (0 : ℝ) < 2 * t := by positivity
  have e1 : (2 * p + 1 + 1) / 2 = p + 1 := by ring
  have e2 : (1 / (2 * t)) ^ (-(2 * p + 1 + 1) / 2) = 2 ^ p * t ^ p * (2 * t) := by
    have e3 : -(2 * p + 1 + 1) / 2 = -(p + 1) := by ring
    rw [e3, one_div, Real.inv_rpow h2t.le, ← Real.rpow_neg h2t.le, neg_neg, Real.rpow_add h2t, Real.rpow_one,
      Real.mul_rpow two_pos.le ht.le]
  have e4 : t ^ (-p - 1) = (t ^ p)⁻¹ * t⁻¹ := by
    rw [Real.rpow_sub ht, Real.rpow_neg ht.le, Real.rpow_one, div_eq_mul_inv]
  have h2 : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have htp : t ^ p ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have htn := ht.ne'
  have eθ : θ = π / p := by rw [hp]; field_simp
  have hpn : p ≠ 0 := (lt_of_lt_of_le one_pos (one_le_expo hθ)).ne'
  have hπ := Real.pi_ne_zero
  rw [e1, e2, e4, eθ]
  unfold bConst
  field_simp

/-- (d) `∫₀^∞ f_t dt = (2/π) h / |y|^{2p}`. -/
theorem integral_entrance_time {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {y : ℂ} (hy : y ∈ sector θ) :
    ∫ t in Ioi (0 : ℝ), entrance (π / θ) t y = 2 / π * harm (π / θ) y / ‖y‖ ^ (2 * (π / θ)) := by
  set p : ℝ := π / θ with hp
  have hp0 : 0 < p := lt_of_lt_of_le one_pos (one_le_expo hθ)
  have hs := norm_pos_of_mem hy
  set a : ℝ := ‖y‖ ^ 2 / 2 with ha
  have ha0 : 0 < a := by positivity
  have hI : ∫ t in Ioi (0 : ℝ), t ^ (-p - 1) * Real.exp (-‖y‖ ^ 2 / (2 * t)) = (1 / a) ^ p * Real.Gamma p := by
    rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hp0 ha0,
      ← integral_comp_rpow_Ioi (fun u => u ^ (p - 1) * Real.exp (-(a * u))) (p := -1) (by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := ht
    have e1 : t ^ ((-1 : ℝ) - 1) * (t ^ (-1 : ℝ)) ^ (p - 1) = t ^ (-p - 1) := by
      rw [← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
      congr 1
      ring
    have e2 : -(a * t ^ (-1 : ℝ)) = -‖y‖ ^ 2 / (2 * t) := by
      rw [Real.rpow_neg_one, ha]
      field_simp
    simp only [smul_eq_mul, abs_neg, abs_one, one_mul]
    rw [e2, ← e1]
    ring
  have e : ∀ t : ℝ, entrance p t y = bConst p * harm p y * (t ^ (-p - 1) * Real.exp (-‖y‖ ^ 2 / (2 * t))) := by
    intro t
    unfold entrance
    ring
  simp only [e]
  rw [integral_const_mul, hI]
  have h1 : (1 / a) ^ p = 2 ^ p / ‖y‖ ^ (2 * p) := by
    have e1 : 1 / a = 2 / ‖y‖ ^ 2 := by rw [ha]; field_simp
    rw [e1, Real.div_rpow two_pos.le (sq_nonneg _), ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul hs.le]
    norm_num
  have h2 : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have h3 : ‖y‖ ^ (2 * p) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  have hG : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp0).ne'
  have hπ := Real.pi_ne_zero
  rw [h1]
  unfold bConst
  rw [Real.Gamma_add_one hp0.ne']
  field_simp

/-! ## (c): survival from the bisector -/

/-- The sector as an intersection of two half-planes. -/
lemma mem_sector_iff {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (z : ℂ) : z ∈ sector θ ↔ 0 < z.im ∧ 0 < (refl θ z).im := by
  constructor
  · intro h
    exact ⟨im_pos_of_sector hθ h, im_pos_of_sector hθ (refl_mem hθ h).1⟩
  · rintro ⟨h1, h2⟩
    have hz0 : z ≠ 0 := fun h => by rw [h] at h1; simp at h1
    have ha0 : 0 < z.arg := by
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h1.le) fun h => ?_
      exact h1.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
    have haπ : z.arg ≤ π := Complex.arg_le_pi z
    refine ⟨ha0, not_le.1 fun h => not_le.2 h2 ?_⟩
    rw [refl_polar, Complex.im_ofReal_mul]
    refine mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) ?_
    rw [Complex.add_im, Complex.mul_I_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re, zero_add]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [hθ.1])

lemma add_smul_mem_sector {θ a : ℝ} (hθ : θ ∈ Ioo 0 π) {z w : ℂ} (hz : z ∈ sector θ) (hw : w ∈ sector θ)
    (ha : 0 ≤ a) : z + (a : ℂ) * w ∈ sector θ := by
  rw [mem_sector_iff hθ] at hz hw ⊢
  have e : refl θ (z + (a : ℂ) * w) = refl θ z + (a : ℂ) * refl θ w := by
    unfold refl
    rw [map_add, map_mul, Complex.conj_ofReal]
    ring
  rw [e]
  simp only [Complex.add_im, Complex.im_ofReal_mul]
  exact ⟨add_pos_of_pos_of_nonneg hz.1 (mul_nonneg ha hw.1.le),
    add_pos_of_pos_of_nonneg hz.2 (mul_nonneg ha hw.2.le)⟩

lemma smul_mem_sector_iff {θ c : ℝ} (hc : 0 < c) (z : ℂ) : (c : ℂ) * z ∈ sector θ ↔ z ∈ sector θ := by
  show 0 < _ ∧ _ < θ ↔ 0 < _ ∧ _ < θ
  rw [Complex.arg_real_mul z hc]

lemma coneKernel_scale {θ t : ℝ} (ht : 0 < t) (x y : ℂ) :
    coneKernel θ t x y
      = t⁻¹ * coneKernel θ 1 (((Real.sqrt t)⁻¹ : ℝ) * x) (((Real.sqrt t)⁻¹ : ℝ) * y) := by
  have hr : 0 < (Real.sqrt t)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 ht)
  have hs : (Real.sqrt t)⁻¹ ^ 2 = t⁻¹ := by rw [inv_pow, Real.sq_sqrt ht.le]
  have hn : ∀ z : ℂ, ‖(((Real.sqrt t)⁻¹ : ℝ) : ℂ) * z‖ = (Real.sqrt t)⁻¹ * ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have e1 : -(((Real.sqrt t)⁻¹ * ‖x‖) ^ 2 + ((Real.sqrt t)⁻¹ * ‖y‖) ^ 2) / (2 * 1)
      = -(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * t) := by
    rw [mul_pow, mul_pow, hs]
    field_simp
  have e2 : (Real.sqrt t)⁻¹ * ‖x‖ * ((Real.sqrt t)⁻¹ * ‖y‖) / 1 = ‖x‖ * ‖y‖ / t := by
    rw [div_one, mul_mul_mul_comm, ← pow_two, hs]
    ring
  unfold coneKernel
  simp only [hn, Complex.arg_real_mul _ hr, e1, e2]
  ring

/-- The survival probability at time `1` as an integral. -/
def surv (θ : ℝ) (x : ℂ) : ℝ := ∫ y in sector θ, coneKernel θ 1 x y

lemma integral_coneKernel_scale {θ t : ℝ} (hθ : θ ∈ Ioo 0 π) (ht : 0 < t) (x : ℂ) :
    ∫ y in sector θ, coneKernel θ t x y = surv θ (((Real.sqrt t)⁻¹ : ℝ) * x) := by
  have hSm := (isOpen_sector hθ).measurableSet
  set c : ℝ := (Real.sqrt t)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (Real.sqrt_pos.2 ht)
  have hc2 : c ^ 2 = t⁻¹ := by rw [hc, inv_pow, Real.sq_sqrt ht.le]
  set G : ℂ → ℝ := (sector θ).indicator (coneKernel θ 1 ((c : ℂ) * x)) with hG
  have e : (sector θ).indicator (coneKernel θ t x) = fun y => t⁻¹ * G (c • y) := by
    funext y
    have hiff : c • y ∈ sector θ ↔ y ∈ sector θ := by
      rw [Complex.real_smul]
      exact smul_mem_sector_iff hc0 y
    by_cases hy : y ∈ sector θ
    · rw [indicator_of_mem hy, hG, indicator_of_mem (hiff.2 hy), coneKernel_scale ht, Complex.real_smul]
    · rw [indicator_of_notMem hy, hG, indicator_of_notMem (mt hiff.1 hy), mul_zero]
  have h1 := Measure.integral_comp_smul (volume : Measure ℂ) G c
  rw [Complex.finrank_real_complex, hc2, inv_inv, abs_of_pos ht, smul_eq_mul] at h1
  rw [← integral_indicator hSm, e, integral_const_mul, h1, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul, hG,
    integral_indicator hSm, surv]

/-- The survival probability of a planar Brownian motion, as an integral of the kernel. -/
lemma survival_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {B : ℝ≥0 → Ω → ℂ} (hB : IsPlanarBrownian 𝓕 B P) {x : ℂ} (hx : ∀ ω, B 0 ω = x)
    (hxG : x ∈ sector θ) (t : ℝ≥0) (ht : 0 < t) :
    P.real {ω | (t : ℝ≥0∞) < exitTime (sector θ) (B · ω)} = surv θ (((Real.sqrt t)⁻¹ : ℝ) * x) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hSm := (isOpen_sector hθ).measurableSet
  have hden := C2_killed_density hθ hB hx hxG t ht
  have h1 := congrArg (fun μ : Measure ℂ => μ univ) hden
  simp only [Measure.map_apply (hB.measurable' t) MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have h0 : 0 ≤ᵐ[volume.restrict (sector θ)] coneKernel θ t x :=
    (ae_restrict_iff' hSm).2 (Eventually.of_forall fun y hy => coneKernel_nonneg hθ ht' hxG hy)
  rw [measureReal_def, h1, ← integral_eq_lintegral_of_nonneg_ae h0 (measurable_coneKernel hθ x).aestronglyMeasurable,
    integral_coneKernel_scale hθ ht']

/-- Survival increases along the bisector. -/
lemma surv_mono {θ a b : ℝ} (hθ : θ ∈ Ioo 0 π) {w : ℂ} (hw : w ∈ sector θ) (ha : 0 < a) (hab : a ≤ b) :
    surv θ ((a : ℂ) * w) ≤ surv θ ((b : ℂ) * w) := by
  obtain ⟨Ω, mΩ, P, 𝓕, B, hB, h0⟩ := exists_isPlanarBrownian ((a : ℂ) * w)
  have := hB.isProbabilityMeasure
  set v : ℂ := ((b - a : ℝ) : ℂ) * w with hv
  have hB' : IsPlanarBrownian 𝓕 (fun t ω => B t ω + v) P := by
    refine ⟨fun t => (hB.measurable t).add_const v, fun ω => (hB.continuous ω).add continuous_const,
      fun s t hst => ?_, fun s t hst => ?_⟩
    · simp only [add_sub_add_right_eq_sub]
      exact hB.indep s t hst
    · simp only [add_sub_add_right_eq_sub]
      exact hB.map_sub s t hst
  have haw : (a : ℂ) * w ∈ sector θ := (smul_mem_sector_iff ha w).2 hw
  have hbw : (b : ℂ) * w ∈ sector θ := (smul_mem_sector_iff (ha.trans_le hab) w).2 hw
  have h0' : ∀ ω, B 0 ω + v = (b : ℂ) * w := fun ω => by
    rw [h0, hv]
    push_cast
    ring
  have h1 := survival_eq hθ hB h0 haw 1 one_pos
  have h2 := survival_eq hθ hB' h0' hbw 1 one_pos
  simp only [NNReal.coe_one, Real.sqrt_one, inv_one, Complex.ofReal_one, one_mul] at h1 h2
  rw [← h1, ← h2]
  refine measureReal_mono (fun ω hω =>
    lt_of_lt_of_le (show ((1 : ℝ≥0) : ℝ≥0∞) < exitTime (sector θ) (fun t => B t ω) from hω) ?_)
  refine le_iInf₂ fun t ht => iInf₂_le t fun h => ht ?_
  exact add_smul_mem_sector hθ h hw (sub_nonneg.2 hab)

/-- (c) Survival from the point `ε w` of the bisector is of order `1 ∧ (ε/√t)^p`. -/
theorem survival_bisector {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ)
      (B : ℝ≥0 → Ω → ℂ), IsPlanarBrownian 𝓕 B P → ∀ ε : ℝ, 0 < ε →
      (∀ ω, B 0 ω = (ε : ℂ) * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) → ∀ t : ℝ≥0, 0 < t →
        c * min 1 ((ε / Real.sqrt t) ^ (π / θ)) ≤ P.real {ω | (t : ℝ≥0∞) < exitTime (sector θ) (B · ω)} ∧
          P.real {ω | (t : ℝ≥0∞) < exitTime (sector θ) (B · ω)} ≤ C * min 1 ((ε / Real.sqrt t) ^ (π / θ)) := by
  have hθ0 := hθ.1
  have hθπ := hθ.2
  have hSm := (isOpen_sector hθ).measurableSet
  set p : ℝ := π / θ with hp
  have hp0 : 0 < p := lt_of_lt_of_le one_pos (one_le_expo hθ)
  set w : ℂ := Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) with hwdef
  have hwarg : w.arg = θ / 2 := by
    rw [hwdef, Complex.exp_mul_I]
    have := Complex.arg_mul_cos_add_sin_mul_I (r := 1) one_pos (θ := θ / 2) ⟨by linarith [Real.pi_pos], by linarith⟩
    rwa [Complex.ofReal_one, one_mul] at this
  have hw : w ∈ sector θ := ⟨by rw [hwarg]; linarith, by rw [hwarg]; linarith⟩
  have hwn : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hmem : ∀ δ : ℝ, 0 < δ → (δ : ℂ) * w ∈ sector θ := fun δ hδ => (smul_mem_sector_iff hδ w).2 hw
  have hharm : ∀ δ : ℝ, 0 < δ → harm p ((δ : ℂ) * w) = δ ^ p := by
    intro δ hδ
    have hs : p * (θ / 2) = π / 2 := by rw [hp]; field_simp
    unfold harm
    rw [norm_mul, hwn, mul_one, Complex.norm_real, Real.norm_of_nonneg hδ.le, Complex.arg_real_mul w hδ, hwarg, hs,
      Real.sin_pi_div_two, mul_one]
  -- the limit of `surv (δ w) / δ^p`
  obtain ⟨C, c, _, hc, h⟩ := abs_coneKernel_le_harm hθ one_pos le_rfl
  have hC := h 1 ⟨le_rfl, le_rfl⟩
  have hgauss : Integrable (fun y : ℂ => C * Real.exp (-c * ‖y‖ ^ 2)) (volume.restrict (sector θ)) :=
    ((integrable_gauss_complex hc).const_mul C).integrableOn
  have hfi : Integrable (entrance p 1) (volume.restrict (sector θ)) := by
    refine hgauss.mono' (measurable_entrance _ _).aestronglyMeasurable ((ae_restrict_iff' hSm).2
      (Eventually.of_forall fun y hy => ?_))
    rw [Real.norm_eq_abs]
    exact (abs_entrance_le hθ one_pos hC hy).2
  set L : ℝ := ∫ y in sector θ, entrance p 1 y with hL
  have hLpos : 0 < L := by
    have hpos : ∀ y ∈ sector θ, 0 < entrance p 1 y := by
      intro y hy
      have hh := harm_pos hθ hy
      rw [← hp] at hh
      have hb : 0 < bConst p := by
        unfold bConst
        have := Real.Gamma_pos_of_pos (show 0 < p + 1 by linarith)
        have := Real.pi_pos
        positivity
      unfold entrance
      rw [Real.one_rpow, mul_one]
      exact mul_pos (mul_pos hb hh) (Real.exp_pos _)
    rw [hL, setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' hSm).2 (Eventually.of_forall fun y hy => (hpos y hy).le)) hfi]
    have hsub : sector θ ⊆ Function.support (entrance p 1) ∩ sector θ := fun y hy => ⟨(hpos y hy).ne', hy⟩
    exact ((isOpen_sector hθ).measure_pos volume ⟨w, hw⟩).trans_le (measure_mono hsub)
  have htend : Tendsto (fun δ : ℝ => surv θ ((δ : ℂ) * w) / δ ^ p) (𝓝[>] 0) (𝓝 L) := by
    have hx : Tendsto (fun δ : ℝ => (δ : ℂ) * w) (𝓝[>] 0) (𝓝[sector θ] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun δ : ℝ => (δ : ℂ) * w := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with δ hδ using hmem δ hδ
    have h1 := (tendsto_integral_coneKernel_div_harm hθ one_pos).comp hx
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1)
    have h2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ 1 := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)
    filter_upwards [self_mem_nhdsWithin, h2] with δ (hδ : 0 < δ) hδ1
    have hn : ‖(δ : ℂ) * w‖ ≤ 1 := by
      rwa [norm_mul, hwn, mul_one, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    have hi : Integrable (fun y => coneKernel θ 1 ((δ : ℂ) * w) y / δ ^ p) (volume.restrict (sector θ)) := by
      refine hgauss.mono' ((measurable_coneKernel hθ _).div_const _).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      have hh : 0 < δ ^ p := Real.rpow_pos_of_pos hδ _
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hh, div_le_iff₀ hh]
      refine (hC _ (hmem δ hδ) hn y).trans_eq ?_
      rw [← hp, hharm δ hδ]
      ring
    simp only [Function.comp_def, ← hp, hharm δ hδ]
    rw [surv, ← integral_div, hL, ← integral_sub hi hfi]
    exact norm_integral_le_integral_norm _
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, L / 2 < surv θ ((δ : ℂ) * w) / δ ^ p ∧ surv θ ((δ : ℂ) * w) / δ ^ p < 2 * L :=
    htend.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨u₀, hu₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  set δ₀ : ℝ := min u₀ 1 with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min hu₀ one_pos
  have hsmall : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      L / 2 * δ ^ p ≤ surv θ ((δ : ℂ) * w) ∧ surv θ ((δ : ℂ) * w) ≤ 2 * L * δ ^ p := by
    intro δ hδ hle
    have h1 := hsub ⟨hδ, hle.trans (min_le_left _ _)⟩
    have hh : 0 < δ ^ p := Real.rpow_pos_of_pos hδ _
    exact ⟨((lt_div_iff₀ hh).1 h1.1).le, ((div_lt_iff₀ hh).1 h1.2).le⟩
  set m : ℝ := δ₀ ^ p with hm
  have hm0 : 0 < m := Real.rpow_pos_of_pos hδ₀0 _
  have hm1 : m ≤ 1 := Real.rpow_le_one hδ₀0.le (min_le_right _ _) hp0.le
  refine ⟨L / 2 * m, max (2 * L) m⁻¹, by positivity, lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * L) (le_max_left _ _),
    fun Ω mΩ P 𝓕 B hB ε hε hB0 t ht => ?_⟩
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have := hB.isProbabilityMeasure
  set δ : ℝ := ε / Real.sqrt t with hδ
  have hδ0 : 0 < δ := div_pos hε (Real.sqrt_pos.2 ht')
  have hS : P.real {ω | (t : ℝ≥0∞) < exitTime (sector θ) (B · ω)} = surv θ ((δ : ℂ) * w) := by
    rw [survival_eq hθ hB hB0 (hmem ε hε) t ht, ← mul_assoc, ← Complex.ofReal_mul, hδ, div_eq_inv_mul]
  rw [hS]
  rcases le_or_gt δ δ₀ with hle | hgt
  · have h1 : δ ^ p ≤ 1 := Real.rpow_le_one hδ0.le (hle.trans (min_le_right _ _)) hp0.le
    have hh : 0 ≤ δ ^ p := Real.rpow_nonneg hδ0.le _
    rw [min_eq_right h1]
    have h2 := hsmall δ hδ0 hle
    refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ hh) h2.1, h2.2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hh)⟩
    exact mul_le_of_le_one_right (by positivity) hm1
  · have h1 : m ≤ min 1 (δ ^ p) := le_min hm1 (Real.rpow_le_rpow hδ₀0.le hgt.le hp0.le)
    have h2 : surv θ ((δ : ℂ) * w) ≤ 1 := hS ▸ measureReal_le_one
    refine ⟨?_, ?_⟩
    · refine le_trans (mul_le_of_le_one_right (by positivity) (min_le_left _ _)) ?_
      exact (hsmall δ₀ hδ₀0 le_rfl).1.trans (surv_mono hθ hw hδ₀0 hgt.le)
    · have h3 : m⁻¹ * m = 1 := inv_mul_cancel₀ hm0.ne'
      refine h2.trans (h3.symm.le.trans ?_)
      exact mul_le_mul (le_max_right _ _) h1 hm0.le (le_trans (by positivity) (le_max_right _ _))

end MoT.Pf.S02_C3
