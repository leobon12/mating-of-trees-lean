import MoT.S24N5AB
import MoT.Pf.S02_C3
import MoT.Pf.S02_C3a

/-!
# 24.N5a, part D: at the side `arg = θ`

`D(z) = dist(z, ∂G)`. As `z → ξ`: `sin(ν arg z)/D(z)` (`sin_side`), `testFn/D` (`testFn_side`) converge; `P_s(y,z) ≤ |y| D(z)/(π s²)` (`ker_le`); so
`∫ ∂P_s(y,ξ) testFn(y) dy` is the inward derivative of `testFn ν d s` at `ξ` (`side_test`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.S24N5A

open MoT.Pf.S02_C2i MoT.Pf.S02_C2ii MoT.Pf.S02_C2iii MoT.Pf.S02_C3 MoT.Pf.S02_C3a

variable {θ : ℝ} {ξ : ℂ}

/-- The distance to the complement of the sector. -/
abbrev Dz (θ : ℝ) (z : ℂ) : ℝ := Metric.infDist z (Lev.sector θ)ᶜ

lemma refl_im (θ : ℝ) (z : ℂ) : (refl θ z).im = ‖z‖ * Real.sin (θ - z.arg) := by
  rw [refl_polar, Complex.im_ofReal_mul, ← Complex.exp_mul_I, Complex.exp_ofReal_mul_I_im]

lemma refl_im_pos (hθ : θ ∈ Ioo 0 π) {z : ℂ} (hz : z ∈ Lev.sector θ) : 0 < (refl θ z).im := im_pos_of_sector hθ (refl_mem hθ hz).1

lemma tendsto_refl (hθ : θ ∈ Ioo 0 π) (ξ : ℂ) : Tendsto (refl θ) (𝓝[Lev.sector θ] ξ) (𝓝[Lev.sector θ] (refl θ ξ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨((isometry_refl θ).continuous.tendsto ξ).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz using (refl_mem hθ hz).1

lemma ev_dist (hθ : θ ∈ Ioo 0 π) (hξ : ξ ≠ 0) (ha : ξ.arg = θ) : ∀ᶠ z in 𝓝[Lev.sector θ] ξ, Dz θ z = (refl θ z).im := by
  obtain ⟨h1, h2⟩ := side_theta hθ hξ ha
  filter_upwards [(tendsto_refl hθ ξ).eventually (eventually_infDist_side hθ h1 h2)] with z hz
  rw [← hz, infDist_refl hθ]

lemma neBot_theta (hθ : θ ∈ Ioo 0 π) (hξ : ξ ≠ 0) (ha : ξ.arg = θ) : (𝓝[Lev.sector θ] ξ).NeBot := by
  obtain ⟨h1, h2⟩ := side_theta hθ hξ ha
  have := neBot_side hθ h1 h2
  have h := tendsto_refl hθ (refl θ ξ)
  rw [refl_refl] at h
  exact h.neBot

lemma ker_le (hθ : θ ∈ Ioo 0 π) {s : ℝ} (hs : 0 < s) {y z : ℂ} (hy : y ∈ Lev.sector θ) (hz : z ∈ Lev.sector θ) :
    coneKernel θ s y z ≤ ‖y‖ / (π * s ^ 2) * (refl θ z).im := by
  have hy' := (refl_mem hθ hy).1
  have hz' := (refl_mem hθ hz).1
  rw [← coneKernel_refl hθ hy hz]
  refine (coneKernel_le_hk hθ hs hy' hz').trans ?_
  set a := (refl θ y).im with hadef
  set b := (refl θ z).im with hbdef
  have ha0 : 0 < a := im_pos_of_sector hθ hy'
  have hb0 : 0 < b := im_pos_of_sector hθ hz'
  have han : a ≤ ‖y‖ := by
    rw [← norm_refl θ y]; exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
  set c := ((refl θ y).re - (refl θ z).re) ^ 2 with hc
  have hc0 : 0 ≤ c := sq_nonneg _
  have e1 : Real.exp (-(c + (a - b) ^ 2) / (2 * s)) ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (a - b)]) (by positivity))
  have e2 : Real.exp (-(c + (a + b) ^ 2) / (2 * s)) = Real.exp (-(c + (a - b) ^ 2) / (2 * s)) * Real.exp (-(2 * a * b / s)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have e3 : 1 - Real.exp (-(2 * a * b / s)) ≤ 2 * a * b / s := by linarith [Real.add_one_le_exp (-(2 * a * b / s))]
  have e4 : 0 ≤ 1 - Real.exp (-(2 * a * b / s)) := sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  have hπ := Real.pi_pos
  show (2 * π * s)⁻¹ * (Real.exp (-(c + (a - b) ^ 2) / (2 * s)) - Real.exp (-(c + (a + b) ^ 2) / (2 * s))) ≤ _
  rw [e2]
  calc (2 * π * s)⁻¹ * (Real.exp (-(c + (a - b) ^ 2) / (2 * s)) - Real.exp (-(c + (a - b) ^ 2) / (2 * s)) * Real.exp (-(2 * a * b / s)))
      = (2 * π * s)⁻¹ * (Real.exp (-(c + (a - b) ^ 2) / (2 * s)) * (1 - Real.exp (-(2 * a * b / s)))) := by ring
    _ ≤ (2 * π * s)⁻¹ * (1 * (2 * a * b / s)) := by gcongr
    _ = a / (π * s ^ 2) * b := by field_simp
    _ ≤ ‖y‖ / (π * s ^ 2) * b := by gcongr

lemma side_bd (hθ : θ ∈ Ioo 0 π) (hξ : ξ ≠ 0) (ha : ξ.arg = θ) {s : ℝ} (hs : 0 < s) {y : ℂ} (hy : y ∈ Lev.sector θ) :
    0 ≤ sideDeriv θ s y ξ ∧ sideDeriv θ s y ξ ≤ ‖y‖ / (π * s ^ 2) := by
  have := neBot_theta hθ hξ ha
  have h := tendsto_coneKernel_side hθ hs hy hξ (.inr ha)
  constructor
  · refine ge_of_tendsto h ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact div_nonneg (coneKernel_nonneg hθ hs hy hz) Metric.infDist_nonneg
  · refine le_of_tendsto h ?_
    filter_upwards [self_mem_nhdsWithin, ev_dist hθ hξ ha] with z hz hd
    have h0 := refl_im_pos hθ hz
    show coneKernel θ s y z / Dz θ z ≤ _
    rw [hd, div_le_iff₀ h0]
    exact ker_le hθ hs hy hz

/-- `sin(ν arg z)/D(z) → (-1)^{j+1} ν/|ξ|`, `ν = j π/θ`. -/
lemma sin_side (hθ : θ ∈ Ioo 0 π) (hξ : ξ ≠ 0) (ha : ξ.arg = θ) (j : ℕ) :
    Tendsto (fun z => Real.sin (j * (π / θ) * z.arg) / Dz θ z) (𝓝[Lev.sector θ] ξ) (𝓝 ((-1) ^ (j + 1) * (j * (π / θ)) / ‖ξ‖)) := by
  set ν := j * (π / θ) with hν
  have hr0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hslit : ξ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.2 ⟨by rw [ha]; exact hθ.2.ne, hξ⟩
  have hβ : Tendsto (fun z : ℂ => θ - z.arg) (𝓝[Lev.sector θ] ξ) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((Complex.continuousAt_arg hslit).tendsto.const_sub θ).mono_left (nhdsWithin_le_nhds (s := Lev.sector θ))
      rwa [ha, sub_self] at h
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (sub_pos.2 hz.2).ne'
  have slope : ∀ m : ℝ, Tendsto (fun β : ℝ => Real.sin (m * β) / β) (𝓝[≠] 0) (𝓝 m) := fun m => by
    have h : HasDerivAt (fun β : ℝ => Real.sin (m * β)) m 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul m).sin)
    refine (hasDerivAt_iff_tendsto_slope.1 h).congr fun β => ?_
    simp [slope_def_field]
  have h1 := ((slope ν).comp hβ).div ((slope 1).comp hβ) one_ne_zero
  have h2 : Tendsto (fun z : ℂ => ‖z‖) (𝓝[Lev.sector θ] ξ) (𝓝 ‖ξ‖) := continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h3 := (h1.div h2 hr0.ne').const_mul ((-1 : ℝ) ^ (j + 1))
  rw [div_one, ← mul_div_assoc] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin, ev_dist hθ hξ ha] with z hz hd
  have hpos : 0 < θ - z.arg := sub_pos.2 hz.2
  have hzn := norm_pos_of_mem hz
  have hs : 0 < Real.sin (θ - z.arg) := Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [hz.1, hθ.2])
  have e : Real.sin (ν * z.arg) = (-1) ^ (j + 1) * Real.sin (ν * (θ - z.arg)) := by
    have : ν * z.arg = j * π - ν * (θ - z.arg) := by rw [hν]; field_simp [hθ.1.ne']; ring
    rw [this, Real.sin_nat_mul_pi_sub, pow_succ]; ring
  simp only [Function.comp, one_mul, Pi.div_apply]
  rw [hd, refl_im, e]
  field_simp

/-- `testFn/D` at the side. -/
lemma testFn_side (hθ : θ ∈ Ioo 0 π) (hξ : ξ ≠ 0) (ha : ξ.arg = θ) (j : ℕ) (d s : ℝ) :
    Tendsto (fun z => testFn (j * (π / θ)) d s z / Dz θ z) (𝓝[Lev.sector θ] ξ) (𝓝 ((-1) ^ (j + 1) * Dt (j * (π / θ)) d ‖ξ‖ s)) := by
  set ν := j * (π / θ) with hν
  have hr0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have h2 : Tendsto (fun z : ℂ => ‖z‖) (𝓝[Lev.sector θ] ξ) (𝓝 ‖ξ‖) := continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun z : ℂ => (1 + d * s) ^ (-1 - ν) * ‖z‖ ^ ν * Real.exp (-d * ‖z‖ ^ 2 / (2 * (1 + d * s)))) (𝓝[Lev.sector θ] ξ)
      (𝓝 ((1 + d * s) ^ (-1 - ν) * ‖ξ‖ ^ ν * Real.exp (-d * ‖ξ‖ ^ 2 / (2 * (1 + d * s))))) :=
    ((h2.rpow_const (Or.inl hr0.ne')).const_mul _).mul (((h2.pow 2).const_mul _).div_const _).rexp
  have h := h3.mul (sin_side hθ hξ ha j)
  have e : (-1) ^ (j + 1) * Dt ν d ‖ξ‖ s =
      (1 + d * s) ^ (-1 - ν) * ‖ξ‖ ^ ν * Real.exp (-d * ‖ξ‖ ^ 2 / (2 * (1 + d * s))) * ((-1) ^ (j + 1) * ν / ‖ξ‖) := by
    rw [Dt, Real.rpow_sub_one hr0.ne']; ring
  rw [e]
  exact h.congr fun z => by rw [testFn, ← hν]; ring

/-- `|testFn ν d 0| ≤ C e^{-d|y|²/4}`, also with a factor `|y|`. -/
lemma testFn_gauss {ν d : ℝ} (hν : 0 ≤ ν) (hd : 0 < d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℂ,
    |testFn ν d 0 y| ≤ C * Real.exp (-(d / 4) * ‖y‖ ^ 2) ∧ ‖y‖ * |testFn ν d 0 y| ≤ C * Real.exp (-(d / 4) * ‖y‖ ^ 2) := by
  have key : ∀ a : ℝ, 0 ≤ a → ∀ x : ℝ, 0 ≤ x → x ^ a * Real.exp (-d * x ^ 2 / 2) ≤ Real.exp (a ^ 2 / d) * Real.exp (-(d / 4) * x ^ 2) := fun a ha x hx => by
    refine (mul_le_mul_of_nonneg_right (rpow_le_exp hx ha) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : 0 ≤ (a / d - x / 2) ^ 2 * d := by positivity
    have h2 : (a / d - x / 2) ^ 2 * d = a ^ 2 / d - a * x + d * x ^ 2 / 4 := by field_simp; ring
    nlinarith
  refine ⟨max (Real.exp (ν ^ 2 / d)) (Real.exp ((ν + 1) ^ 2 / d)), (Real.exp_pos _).le.trans (le_max_left _ _), fun y => ?_⟩
  have hn := norm_nonneg y
  constructor
  · exact ((abs_testFn_zero_le y).trans (key ν hν _ hn)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have h1 : ‖y‖ * |testFn ν d 0 y| ≤ ‖y‖ ^ (ν + 1) * Real.exp (-d * ‖y‖ ^ 2 / 2) := by
      rw [Real.rpow_add_one' hn (by linarith)]
      calc _ ≤ ‖y‖ * (‖y‖ ^ ν * Real.exp (-d * ‖y‖ ^ 2 / 2)) := mul_le_mul_of_nonneg_left (abs_testFn_zero_le y) hn
        _ = _ := by ring
    exact (h1.trans (key (ν + 1) (by linarith) _ hn)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

lemma measurable_besselI (ν : ℝ) : Measurable (besselI ν) := by
  unfold besselI; exact Measurable.tsum fun m => by fun_prop

lemma measurable_side (θ : ℝ) (ξ : ℂ) : Measurable fun q : ℝ × ℂ => sideDeriv θ q.1 q.2 ξ := by
  unfold sideDeriv
  refine Measurable.mul (by fun_prop) (Measurable.tsum fun j => ?_)
  have := measurable_besselI (((j : ℝ) + 1) * (π / θ))
  fun_prop

/-- **The side derivative against the test functions.** -/
theorem side_test (hθ : θ ∈ Ioo 0 π) (hξ : ξ ≠ 0) (ha : ξ.arg = θ) {j : ℕ} (hj : 1 ≤ j) {d s : ℝ} (hd : 0 < d) (hs : 0 < s) :
    ∫ y in Lev.sector θ, sideDeriv θ s y ξ * testFn (j * (π / θ)) d 0 y = (-1) ^ (j + 1) * Dt (j * (π / θ)) d ‖ξ‖ s := by
  set ν := j * (π / θ) with hν
  have hν0 : 0 ≤ ν := (nu_pos hθ hj).le
  have := neBot_theta hθ hξ ha
  have hSm := (isOpen_sector hθ).measurableSet
  obtain ⟨C, hC, hb⟩ := testFn_gauss hν0 hd
  refine tendsto_nhds_unique ?_ (testFn_side hθ hξ ha j d s)
  have h : Tendsto (fun z => ∫ y in Lev.sector θ, coneKernel θ s z y / Dz θ z * testFn ν d 0 y) (𝓝[Lev.sector θ] ξ)
      (𝓝 (∫ y in Lev.sector θ, sideDeriv θ s y ξ * testFn ν d 0 y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => 1 / (π * s ^ 2) * (C * Real.exp (-(d / 4) * ‖y‖ ^ 2))) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun z => (((measurable_coneKernel hθ z).div_const _).mul (measurable_testFn _ _ _)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin, ev_dist hθ hξ ha] with z hz hdz
      filter_upwards [ae_restrict_mem hSm] with y hy
      have h0 := refl_im_pos hθ hz
      have h1 : coneKernel θ s z y / Dz θ z ≤ ‖y‖ / (π * s ^ 2) := by
        rw [hdz, div_le_iff₀ h0, coneKernel_comm]; exact ker_le hθ hs hy hz
      have h2 : 0 ≤ coneKernel θ s z y / Dz θ z := div_nonneg (coneKernel_nonneg hθ hs hz hy) Metric.infDist_nonneg
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2]
      calc _ ≤ ‖y‖ / (π * s ^ 2) * |testFn ν d 0 y| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = 1 / (π * s ^ 2) * (‖y‖ * |testFn ν d 0 y|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hb y).2 (by have := Real.pi_pos; positivity)
    · exact ((integrable_gauss_complex (by positivity)).const_mul C).const_mul _ |>.integrableOn
    · filter_upwards [ae_restrict_mem hSm] with y hy
      refine Tendsto.mul_const _ ((tendsto_coneKernel_side hθ hs hy hξ (.inr ha)).congr fun z => ?_)
      rw [coneKernel_comm]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [← integral_coneKernel_testFn hθ hs hd.le j hj hz, ← hν, ← integral_div]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)

end MoT.S24N5A
