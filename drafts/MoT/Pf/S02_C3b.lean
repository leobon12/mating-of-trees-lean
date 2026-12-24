import MoT.Pf.S02_C3a

/-!
# Number 2.C3, second part: the derivative of the kernel on the sides

Formula (e): `P_t(y,z)/dist(z,∂G)` converges at the inner points of the two sides, with a bound.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real ComplexConjugate

universe u

namespace MoT.Pf.S02_C3

open MoT.Lev InteractingSLE MoT.Pf.S02_C2i MoT.Pf.S02_C2ii MoT.Pf.S02_C2iii MoT.Pf.S02_C3a

local notation:10000 n " !" => Nat.factorial n

/-- The derivative of the kernel in the second point, along the inward normal, at the point `ξ ≠ 0` of a side. -/
def sideDeriv (θ t : ℝ) (y ξ : ℂ) : ℝ :=
  2 / (θ * t * ‖ξ‖) * Real.exp (-(‖y‖ ^ 2 + ‖ξ‖ ^ 2) / (2 * t)) * (if ξ.arg = 0 then 1 else -1) *
    ∑' j : ℕ, besselI (((j : ℝ) + 1) * (π / θ)) (‖y‖ * ‖ξ‖ / t) * Real.sin (((j : ℝ) + 1) * (π / θ) * y.arg) *
      ((((j : ℝ) + 1) * (π / θ)) * Real.cos (((j : ℝ) + 1) * (π / θ) * ξ.arg))

/-! ## The series `∑ n I_{np}(R)` -/

lemma summable_mul_besselI {p R : ℝ} (hp : 1 ≤ p) (hR : 0 ≤ R) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) * besselI (((j : ℝ) + 1) * p) R) := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨C, _, hC⟩ := gammaSeries_bounds hp (show 1 ≤ 2 by norm_num)
  have h := (hC (R / 2) (by linarith)).1
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) (h.mul_right (Real.exp R))
  · exact mul_nonneg (by positivity) (besselI_bounds (by positivity) hR).2.1
  · have hb := (besselI_bounds (ν := ((j : ℝ) + 1) * p) (by positivity) hR).2.2
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
    rw [pow_one]
    ring

/-! ## (e): the derivative on the side of angle zero -/

lemma arg_pos_of_mem {θ : ℝ} {z : ℂ} (hz : z ∈ sector θ) : 0 < z.arg := hz.1

/-- Near a point of the positive axis the distance to the complement of the sector is the height. -/
lemma eventually_infDist_side {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {ξ : ℂ} (hξ : ξ ≠ 0) (h0 : ξ.arg = 0) :
    ∀ᶠ z in 𝓝[sector θ] ξ, Metric.infDist z (sector θ)ᶜ = z.im := by
  obtain ⟨hre, him⟩ := Complex.arg_eq_zero_iff.1 h0
  have hre' : 0 < ξ.re := by
    refine lt_of_le_of_ne hre fun h => hξ ?_
    exact Complex.ext h.symm him
  have hslit : ξ ∈ Complex.slitPlane := Or.inl hre'
  have hev : ∀ᶠ w in 𝓝 ξ, w.arg < θ :=
    (Complex.continuousAt_arg hslit).eventually (Iio_mem_nhds (by rw [h0]; exact hθ.1))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have h1 : ∀ᶠ z in 𝓝 ξ, dist z ξ < r / 3 := Metric.ball_mem_nhds ξ (by positivity)
  have h2 : ∀ᶠ z : ℂ in 𝓝 ξ, z.im < r / 3 :=
    Complex.continuous_im.continuousAt.eventually (Iio_mem_nhds (by rw [him]; positivity))
  have h3 : ∀ᶠ z : ℂ in 𝓝 ξ, 0 < z.re := Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds hre')
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, mem_nhdsWithin_of_mem_nhds h2, mem_nhdsWithin_of_mem_nhds h3,
    self_mem_nhdsWithin] with z hz1 hz2 hz3 hz
  have hzim := im_pos_of_sector hθ hz
  have hfoot : ((z.re : ℝ) : ℂ) ∈ (sector θ)ᶜ := fun h => by
    have := h.1
    rw [Complex.arg_ofReal_of_nonneg hz3.le] at this
    exact lt_irrefl _ this
  refine le_antisymm ?_ ?_
  · refine (Metric.infDist_le_dist_of_mem hfoot).trans_eq ?_
    rw [Complex.dist_of_re_eq (by simp), Complex.ofReal_im, Real.dist_eq, sub_zero, abs_of_pos hzim]
  · refine (Metric.le_infDist ⟨_, hfoot⟩).2 fun w hw => ?_
    by_cases hwim : w.im ≤ 0
    · have h4 := Complex.abs_im_le_norm (z - w)
      rw [Complex.sub_im, ← dist_eq_norm] at h4
      exact le_trans (by linarith [le_abs_self (z.im - w.im)]) h4
    · have hwim' : 0 < w.im := not_le.1 hwim
      have harg : θ ≤ w.arg := by
        refine not_lt.1 fun h => hw ⟨?_, h⟩
        refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hwim'.le) fun h' => ?_
        exact hwim'.ne' (Complex.arg_eq_zero_iff.1 h'.symm).2
      have hfar : r ≤ dist w ξ := not_lt.1 fun h => not_lt.2 harg (hball h)
      have h5 := dist_triangle w z ξ
      rw [dist_comm w z] at h5
      linarith

/-- The kernel of the half-plane divided by the height tends to its derivative. -/
lemma tendsto_hk_div_im {θ t : ℝ} (ht : 0 < t) (y : ℂ) {ξ : ℂ} (hθ : θ ∈ Ioo 0 π) (him : ξ.im = 0) :
    Tendsto (fun z => hk t y z / z.im) (𝓝[sector θ] ξ)
      (𝓝 (y.im / (π * t ^ 2) * Real.exp (-((ξ.re - y.re) ^ 2 + y.im ^ 2) / (2 * t)))) := by
  set f : ℝ → ℝ := fun b => Real.exp (b * (y.im / t)) - Real.exp (-(b * (y.im / t))) with hf
  have hfd : HasDerivAt f (2 * (y.im / t)) 0 := by
    have h1 : HasDerivAt (fun b : ℝ => b * (y.im / t)) (y.im / t) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (y.im / t)
    refine (h1.exp.sub h1.neg.exp).congr_deriv ?_
    simp only [Pi.neg_apply, zero_mul, neg_zero, Real.exp_zero]
    ring
  have hslope : Tendsto (fun b => f b / b) (𝓝[≠] 0) (𝓝 (2 * (y.im / t))) := by
    refine (hasDerivAt_iff_tendsto_slope.1 hfd).congr fun b => ?_
    simp [slope_def_field, hf]
  have him0 : Tendsto (fun z : ℂ => z.im) (𝓝[sector θ] ξ) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (Complex.continuous_im.tendsto ξ).mono_left (nhdsWithin_le_nhds (s := sector θ))
      rwa [him] at this
    · filter_upwards [self_mem_nhdsWithin] with z hz using (im_pos_of_sector hθ hz).ne'
  set g : ℂ → ℝ := fun z => (2 * π * t)⁻¹ * Real.exp (-((z.re - y.re) ^ 2 + z.im ^ 2 + y.im ^ 2) / (2 * t)) with hg
  have hgc : Tendsto g (𝓝[sector θ] ξ) (𝓝 (g ξ)) := by
    have : Continuous g := by fun_prop
    exact (this.tendsto ξ).mono_left nhdsWithin_le_nhds
  have hprod := hgc.mul (hslope.comp him0)
  have hval : g ξ * (2 * (y.im / t)) = y.im / (π * t ^ 2) * Real.exp (-((ξ.re - y.re) ^ 2 + y.im ^ 2) / (2 * t)) := by
    have : (ξ.re - y.re) ^ 2 + ξ.im ^ 2 + y.im ^ 2 = (ξ.re - y.re) ^ 2 + y.im ^ 2 := by rw [him]; ring
    simp only [hg, this]
    field_simp
  rw [hval] at hprod
  refine hprod.congr fun z => ?_
  have e1 : -((z.re - y.re) ^ 2 + (z.im - y.im) ^ 2) / (2 * t)
      = -((z.re - y.re) ^ 2 + z.im ^ 2 + y.im ^ 2) / (2 * t) + z.im * (y.im / t) := by
    field_simp
    ring
  have e2 : -((z.re - y.re) ^ 2 + (z.im + y.im) ^ 2) / (2 * t)
      = -((z.re - y.re) ^ 2 + z.im ^ 2 + y.im ^ 2) / (2 * t) + -(z.im * (y.im / t)) := by
    field_simp
    ring
  simp only [hg, hf, hk, Function.comp_def, e1, e2, Real.exp_add]
  ring

lemma abs_sin_nat_div_le {ν α : ℝ} (hν : 0 ≤ ν) (hα : 0 < α) (hα' : α ≤ π / 2) :
    |Real.sin (ν * α) / Real.sin α| ≤ ν * (π / 2) := by
  have h1 : 2 / π * α ≤ Real.sin α := Real.mul_le_sin hα.le hα'
  have h2 : 0 < 2 / π * α := by positivity
  have h3 : |Real.sin (ν * α)| ≤ ν * α := by
    have := Real.abs_sin_le_abs (x := ν * α)
    rwa [abs_of_nonneg (mul_nonneg hν hα.le)] at this
  rw [abs_div, abs_of_pos (h2.trans_le h1), div_le_iff₀ (h2.trans_le h1)]
  refine h3.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ν * (π / 2))))
  field_simp

lemma tendsto_coneKernel_side_zero {θ t : ℝ} (hθ : θ ∈ Ioo 0 π) (ht : 0 < t) {y ξ : ℂ} (hξ : ξ ≠ 0)
    (h0 : ξ.arg = 0) :
    Tendsto (fun z => coneKernel θ t y z / z.im) (𝓝[sector θ] ξ) (𝓝 (sideDeriv θ t y ξ)) := by
  have hp := one_le_expo hθ
  have hp0 : 0 ≤ π / θ := le_trans zero_le_one hp
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  obtain ⟨hre, him⟩ := Complex.arg_eq_zero_iff.1 h0
  set R : ℝ := ‖y‖ * (‖ξ‖ + 1) / t with hR
  have hR0 : 0 ≤ R := by positivity
  set ν : ℕ → ℝ := fun j => ((j : ℝ) + 1) * (π / θ) with hνdef
  have hν : ∀ j, 0 ≤ ν j := fun j => mul_nonneg (by positivity) hp0
  -- the angle of `z` tends to zero from above
  have harg : Tendsto (fun z : ℂ => z.arg) (𝓝[sector θ] ξ) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hslit : ξ ∈ Complex.slitPlane := by
        refine Or.inl (lt_of_le_of_ne hre fun h => hξ ?_)
        exact Complex.ext h.symm him
      have := (Complex.continuousAt_arg hslit).tendsto.mono_left (nhdsWithin_le_nhds (s := sector θ))
      rwa [h0] at this
    · filter_upwards [self_mem_nhdsWithin] with z hz using hz.1
  have hnorm : Tendsto (fun z : ℂ => ‖z‖) (𝓝[sector θ] ξ) (𝓝 ‖ξ‖) :=
    (continuous_norm.tendsto ξ).mono_left nhdsWithin_le_nhds
  have hsinslope : ∀ c : ℝ, Tendsto (fun α => Real.sin (c * α) / α) (𝓝[>] 0) (𝓝 c) := by
    intro c
    have h : HasDerivAt (fun α : ℝ => Real.sin (c * α)) c 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul c).sin
      simpa using this
    refine ((hasDerivAt_iff_tendsto_slope.1 h).mono_left (nhdsWithin_mono _ fun a ha => ne_of_gt ha)).congr
      fun α => ?_
    simp [slope_def_field]
  have hratio : ∀ c : ℝ, Tendsto (fun z : ℂ => Real.sin (c * z.arg) / Real.sin z.arg) (𝓝[sector θ] ξ) (𝓝 c) := by
    intro c
    have h := (hsinslope c).div (hsinslope 1) one_ne_zero
    rw [div_one] at h
    refine (h.comp harg).congr' ?_
    filter_upwards [harg self_mem_nhdsWithin] with z hz
    have hz' : z.arg ≠ 0 := ne_of_gt hz
    simp only [Function.comp_def, Pi.div_apply, one_mul]
    rw [div_div_div_cancel_right₀ hz']
  have hsmall : ∀ᶠ z in 𝓝[sector θ] ξ, ‖z‖ ≤ ‖ξ‖ + 1 ∧ z.arg ≤ π / 2 := by
    refine (hnorm.eventually (Iic_mem_nhds (by linarith))).and ?_
    exact (harg.mono_right nhdsWithin_le_nhds).eventually (Iic_mem_nhds (by positivity))
  set T : ℂ → ℕ → ℝ := fun z j =>
    besselI (ν j) (‖y‖ * ‖z‖ / t) * Real.sin (ν j * y.arg) * (Real.sin (ν j * z.arg) / Real.sin z.arg) with hT
  have hsum : Tendsto (fun z => ∑' j, T z j) (𝓝[sector θ] ξ)
      (𝓝 (∑' j, besselI (ν j) (‖y‖ * ‖ξ‖ / t) * Real.sin (ν j * y.arg) * ν j)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j => ν j * (π / 2) * besselI (ν j) R) ?_ (fun j => ?_) ?_
    · refine ((summable_mul_besselI hp hR0).mul_left (π / θ * (π / 2))).congr fun j => ?_
      simp only [hνdef]
      ring
    · refine (Tendsto.mul ?_ tendsto_const_nhds).mul (hratio (ν j))
      have hmem : ‖y‖ * ‖ξ‖ / t ∈ Icc 0 R := by
        refine ⟨by positivity, ?_⟩
        rw [hR]
        gcongr
        linarith
      have htend : Tendsto (fun z : ℂ => ‖y‖ * ‖z‖ / t) (𝓝[sector θ] ξ) (𝓝[Icc 0 R] (‖y‖ * ‖ξ‖ / t)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(hnorm.const_mul _).div_const _, ?_⟩
        filter_upwards [hsmall] with z hz
        refine ⟨by positivity, ?_⟩
        rw [hR]
        gcongr
        exact hz.1
      exact ((continuousOn_besselI (hν j) hR0) _ hmem).tendsto.comp htend
    · filter_upwards [hsmall, self_mem_nhdsWithin] with z hz hzs j
      have hzR : ‖y‖ * ‖z‖ / t ∈ Icc 0 R := by
        refine ⟨by positivity, ?_⟩
        rw [hR]
        gcongr
        exact hz.1
      have hb0 := (besselI_bounds (hν j) hzR.1).2.1
      have hmono := besselI_mono (hν j) hzR.1 hR0 hzR.2
      have hr := abs_sin_nat_div_le (hν j) hzs.1 hz.2
      have h1 : |besselI (ν j) (‖y‖ * ‖z‖ / t) * Real.sin (ν j * y.arg)| ≤ besselI (ν j) R := by
        rw [abs_mul, abs_of_nonneg hb0]
        exact (mul_le_of_le_one_right hb0 (Real.abs_sin_le_one _)).trans hmono
      simp only [hT, Real.norm_eq_abs]
      rw [abs_mul, mul_comm (ν j * (π / 2))]
      exact mul_le_mul h1 hr (abs_nonneg _) (hb0.trans hmono)
  set A : ℂ → ℝ := fun z => 2 / (θ * t) * Real.exp (-(‖y‖ ^ 2 + ‖z‖ ^ 2) / (2 * t)) / ‖z‖ with hA
  have hAt : Tendsto A (𝓝[sector θ] ξ) (𝓝 (A ξ)) := by
    refine Tendsto.div (tendsto_const_nhds.mul ?_) hnorm hξ0.ne'
    exact (((hnorm.pow 2).const_add _).neg.div_const _).rexp
  have hprod := hAt.mul hsum
  have hval : A ξ * ∑' j, besselI (ν j) (‖y‖ * ‖ξ‖ / t) * Real.sin (ν j * y.arg) * ν j = sideDeriv θ t y ξ := by
    unfold sideDeriv
    simp only [hA, h0, if_true, mul_zero, Real.cos_zero, mul_one]
    have e : ∑' j, besselI (ν j) (‖y‖ * ‖ξ‖ / t) * Real.sin (ν j * y.arg) * ν j =
        ∑' j : ℕ, besselI (((j : ℝ) + 1) * (π / θ)) (‖y‖ * ‖ξ‖ / t) *
          Real.sin (((j : ℝ) + 1) * (π / θ) * y.arg) * (((j : ℝ) + 1) * (π / θ)) := rfl
    rw [e]
    ring
  rw [hval] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hzim := im_pos_of_sector hθ hz
  have hz0 : z ≠ 0 := fun h => by rw [h] at hzim; simp at hzim
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz0
  have hsin : z.im = ‖z‖ * Real.sin z.arg := (Complex.norm_mul_sin_arg z).symm
  have hs : Real.sin z.arg ≠ 0 := fun h => by rw [h, mul_zero] at hsin; exact hzim.ne' hsin
  have e : ∑' j, T z j = (∑' j, besselI (ν j) (‖y‖ * ‖z‖ / t) * Real.sin (ν j * y.arg) * Real.sin (ν j * z.arg)) /
      Real.sin z.arg := by
    rw [← tsum_div_const]
    exact tsum_congr fun j => by simp only [hT]; ring
  have e' : coneKernel θ t y z = 2 / (θ * t) * Real.exp (-(‖y‖ ^ 2 + ‖z‖ ^ 2) / (2 * t)) *
      ∑' j, besselI (ν j) (‖y‖ * ‖z‖ / t) * Real.sin (ν j * y.arg) * Real.sin (ν j * z.arg) := rfl
  rw [e', e, hsin]
  simp only [hA]
  ring

/-! ## (e): the other side, by the reflection of the sector -/

/-- The reflection of the sector of angle `θ` in its bisector. -/
def refl (θ : ℝ) (z : ℂ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * conj z

lemma refl_refl (θ : ℝ) (z : ℂ) : refl θ (refl θ z) = z := by
  unfold refl
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_conj, ← mul_assoc,
    ← Complex.exp_add, mul_neg, add_neg_cancel, Complex.exp_zero, one_mul]

lemma norm_refl (θ : ℝ) (z : ℂ) : ‖refl θ z‖ = ‖z‖ := by
  simp [refl, Complex.norm_exp_ofReal_mul_I]

lemma isometry_refl (θ : ℝ) : Isometry (refl θ) := by
  refine Isometry.of_dist_eq fun a b => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have : refl θ a - refl θ b = refl θ (a - b) := by simp [refl, mul_sub]
  rw [this, norm_refl]

lemma refl_polar {θ : ℝ} (z : ℂ) : refl θ z = (‖z‖ : ℂ) *
    (Complex.cos ((θ - z.arg : ℝ) : ℂ) + Complex.sin ((θ - z.arg : ℝ) : ℂ) * Complex.I) := by
  have h : conj z = (‖z‖ : ℂ) * Complex.exp (-(z.arg : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  unfold refl
  rw [h, ← Complex.exp_mul_I, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma arg_refl {θ : ℝ} {z : ℂ} (hz : z ≠ 0) (h : θ - z.arg ∈ Ioc (-π) π) : (refl θ z).arg = θ - z.arg := by
  rw [refl_polar, Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.2 hz) h]

lemma refl_mem {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {z : ℂ} (hz : z ∈ sector θ) :
    refl θ z ∈ sector θ ∧ (refl θ z).arg = θ - z.arg := by
  have hz0 : z ≠ 0 := fun h => by
    have := hz.1
    rw [h, Complex.arg_zero] at this
    exact lt_irrefl _ this
  have h1 := hz.1
  have h2 := hz.2
  have h3 := hθ.2
  have e := arg_refl (θ := θ) hz0 ⟨by linarith [Real.pi_pos], by linarith⟩
  exact ⟨⟨by rw [e]; linarith, by rw [e]; linarith⟩, e⟩

lemma infDist_refl {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (z : ℂ) :
    Metric.infDist (refl θ z) (sector θ)ᶜ = Metric.infDist z (sector θ)ᶜ := by
  have h : refl θ '' (sector θ)ᶜ = (sector θ)ᶜ := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩ hw
      exact hv (by simpa [refl_refl] using (refl_mem hθ hw).1)
    · exact fun hw => ⟨refl θ w, fun h => hw (by simpa [refl_refl] using (refl_mem hθ h).1), refl_refl θ w⟩
  conv_lhs => rw [← h]
  exact Metric.infDist_image (isometry_refl θ)

/-- `sin (n p (θ - φ)) = -cos (n π) sin (n p φ)`. -/
lemma sin_reflected {θ : ℝ} (hθ : θ ≠ 0) (j : ℕ) (φ : ℝ) :
    Real.sin (((j : ℝ) + 1) * (π / θ) * (θ - φ)) = (-1) ^ j * Real.sin (((j : ℝ) + 1) * (π / θ) * φ) := by
  have h : ((j : ℝ) + 1) * (π / θ) * (θ - φ) = ((j + 1 : ℕ) : ℝ) * π - ((j : ℝ) + 1) * (π / θ) * φ := by
    push_cast
    field_simp
  rw [h, Real.sin_nat_mul_pi_sub, pow_succ]
  ring

lemma coneKernel_refl {θ t : ℝ} (hθ : θ ∈ Ioo 0 π) {y z : ℂ} (hy : y ∈ sector θ) (hz : z ∈ sector θ) :
    coneKernel θ t (refl θ y) (refl θ z) = coneKernel θ t y z := by
  unfold coneKernel
  rw [norm_refl, norm_refl, (refl_mem hθ hy).2, (refl_mem hθ hz).2]
  congr 1
  refine tsum_congr fun j => ?_
  rw [sin_reflected hθ.1.ne', sin_reflected hθ.1.ne']
  have h : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; simp
  linear_combination (besselI (((j : ℝ) + 1) * (π / θ)) (‖y‖ * ‖z‖ / t) *
    Real.sin (((j : ℝ) + 1) * (π / θ) * y.arg) * Real.sin (((j : ℝ) + 1) * (π / θ) * z.arg)) * h

lemma side_theta {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {ξ : ℂ} (hξ : ξ ≠ 0) (h : ξ.arg = θ) :
    refl θ ξ ≠ 0 ∧ (refl θ ξ).arg = 0 := by
  refine ⟨norm_ne_zero_iff.1 (by rw [norm_refl]; exact norm_ne_zero_iff.2 hξ), ?_⟩
  rw [arg_refl hξ (by rw [h, sub_self]; exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩), h, sub_self]

lemma sideDeriv_refl {θ t : ℝ} (hθ : θ ∈ Ioo 0 π) {y ξ : ℂ} (hy : y ∈ sector θ) (hξ : ξ ≠ 0) (h : ξ.arg = θ) :
    sideDeriv θ t (refl θ y) (refl θ ξ) = sideDeriv θ t y ξ := by
  have hθ0 := hθ.1.ne'
  unfold sideDeriv
  rw [norm_refl, norm_refl, (refl_mem hθ hy).2, (side_theta hθ hξ h).2, h, if_pos rfl, if_neg hθ0, mul_one, mul_neg_one,
    neg_mul, ← mul_neg, ← tsum_neg]
  congr 1
  refine tsum_congr fun j => ?_
  have hc : Real.cos (((j : ℝ) + 1) * (π / θ) * θ) = -(-1) ^ j := by
    have : ((j : ℝ) + 1) * (π / θ) * θ = ((j + 1 : ℕ) : ℝ) * π := by
      push_cast
      field_simp
    rw [this, Real.cos_nat_mul_pi, pow_succ]
    ring
  rw [sin_reflected hθ0, hc, mul_zero, Real.cos_zero]
  ring

/-- (e) `P_t(y,z)/dist(z, ∂G)` converges as `z` tends to an inner point `ξ` of a side. -/
theorem tendsto_coneKernel_side {θ t : ℝ} (hθ : θ ∈ Ioo 0 π) (ht : 0 < t) {y ξ : ℂ} (hy : y ∈ sector θ) (hξ : ξ ≠ 0)
    (hside : ξ.arg = 0 ∨ ξ.arg = θ) :
    Tendsto (fun z => coneKernel θ t y z / Metric.infDist z (sector θ)ᶜ) (𝓝[sector θ] ξ)
      (𝓝 (sideDeriv θ t y ξ)) := by
  have zero : ∀ y ξ : ℂ, ξ ≠ 0 → ξ.arg = 0 →
      Tendsto (fun z => coneKernel θ t y z / Metric.infDist z (sector θ)ᶜ) (𝓝[sector θ] ξ)
        (𝓝 (sideDeriv θ t y ξ)) := by
    intro y ξ hξ h0
    refine (tendsto_coneKernel_side_zero hθ ht hξ h0).congr' ?_
    filter_upwards [eventually_infDist_side hθ hξ h0] with z hz
    rw [hz]
  rcases hside with h0 | h
  · exact zero y ξ hξ h0
  · obtain ⟨hξ', h0'⟩ := side_theta hθ hξ h
    have hmap : Tendsto (refl θ) (𝓝[sector θ] ξ) (𝓝[sector θ] (refl θ ξ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((isometry_refl θ).continuous.tendsto ξ).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz using (refl_mem hθ hz).1
    rw [← sideDeriv_refl hθ hy hξ h]
    refine ((zero (refl θ y) (refl θ ξ) hξ' h0').comp hmap).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [Function.comp_def]
    rw [coneKernel_refl hθ hy hz, infDist_refl hθ]

lemma neBot_side {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {ξ : ℂ} (hξ : ξ ≠ 0) (h0 : ξ.arg = 0) : (𝓝[sector θ] ξ).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  have htend : Tendsto (fun ε : ℝ => ξ * Complex.exp ((ε : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 ξ) := by
    have : Continuous fun ε : ℝ => ξ * Complex.exp ((ε : ℂ) * Complex.I) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT hθ.1] with ε hε
  have hξe : ξ = (‖ξ‖ : ℂ) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I ξ]
    simp [h0]
  have harg : (ξ * Complex.exp ((ε : ℂ) * Complex.I)).arg = ε := by
    rw [hξe, Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.2 hξ)
      ⟨by linarith [Real.pi_pos, hε.1], (hε.2.trans hθ.2).le⟩
  exact ⟨by rw [harg]; exact hε.1, by rw [harg]; exact hε.2⟩

/-- (e) The limit is nonnegative and at most `C_y t^{-2} e^{-c_y/t}`, uniformly over the two sides. -/
theorem sideDeriv_bound {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {y : ℂ} (hy : y ∈ sector θ) :
    ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → ∀ ξ : ℂ, ξ ≠ 0 → (ξ.arg = 0 ∨ ξ.arg = θ) →
      0 ≤ sideDeriv θ t y ξ ∧ sideDeriv θ t y ξ ≤ C / t ^ 2 * Real.exp (-c / t) := by
  have zero : ∀ y : ℂ, y ∈ sector θ → ∀ t : ℝ, 0 < t → ∀ ξ : ℂ, ξ ≠ 0 → ξ.arg = 0 →
      0 ≤ sideDeriv θ t y ξ ∧ sideDeriv θ t y ξ ≤ y.im / π / t ^ 2 * Real.exp (-(y.im ^ 2 / 2) / t) := by
    intro y hy t ht ξ hξ h0
    have := neBot_side hθ hξ h0
    have h1 := tendsto_coneKernel_side_zero hθ ht (y := y) hξ h0
    have h2 := tendsto_hk_div_im ht y hθ (Complex.arg_eq_zero_iff.1 h0).2
    have hyim := im_pos_of_sector hθ hy
    refine ⟨ge_of_tendsto h1 ?_, (le_of_tendsto_of_tendsto h1 h2 ?_).trans ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact div_nonneg (coneKernel_nonneg hθ ht hy hz) (im_pos_of_sector hθ hz).le
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hcomm : hk t z y = hk t y z := by
        simp only [hk]
        congr 3 <;> ring_nf
      exact div_le_div_of_nonneg_right ((coneKernel_le_hk hθ ht hy hz).trans_eq hcomm) (im_pos_of_sector hθ hz).le
    · rw [div_div]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have e : -(y.im ^ 2 / 2) / t = -(y.im ^ 2) / (2 * t) := by field_simp
      rw [e]
      gcongr
      exact le_add_of_nonneg_left (sq_nonneg _)
  have hy' := (refl_mem hθ hy).1
  set a : ℝ := y.im with ha
  set b : ℝ := (refl θ y).im with hb
  have ha0 : 0 < a := im_pos_of_sector hθ hy
  have hb0 : 0 < b := im_pos_of_sector hθ hy'
  have hm0 : 0 < min a b := lt_min ha0 hb0
  refine ⟨max a b / π, (min a b) ^ 2 / 2, by positivity, fun t ht ξ hξ hside => ?_⟩
  have mono : ∀ d : ℝ, (d = a ∨ d = b) →
      d / π / t ^ 2 * Real.exp (-(d ^ 2 / 2) / t) ≤ max a b / π / t ^ 2 * Real.exp (-((min a b) ^ 2 / 2) / t) := by
    intro d hd
    have h1 : d ≤ max a b := by rcases hd with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _]
    have h2 : min a b ≤ d := by rcases hd with rfl | rfl; exacts [min_le_left _ _, min_le_right _ _]
    refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    · gcongr
    · exact div_le_div_of_nonneg_right (neg_le_neg (by gcongr)) ht.le
  rcases hside with h0 | h
  · have h := zero y hy t ht ξ hξ h0
    exact ⟨h.1, h.2.trans (mono a (Or.inl rfl))⟩
  · obtain ⟨hξ', h0'⟩ := side_theta hθ hξ h
    have h' := zero _ hy' t ht _ hξ' h0'
    rw [sideDeriv_refl hθ hy hξ h] at h'
    exact ⟨h'.1, h'.2.trans (mono b (Or.inr rfl))⟩

end MoT.Pf.S02_C3
