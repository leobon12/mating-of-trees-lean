import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# 4.L2 at drift zero, the kernels

The Gaussian density `g`, the density `k` of Brownian motion killed at zero, the first passage density `u`, and the
identity `∫₀ᵀ g_s(c) u_{T-s}(w) ds = g_T(|c| + w)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.Pf.S04_L2

/-- The centred Gaussian density of variance `t`. -/
def g (t : ℝ≥0) (x : ℝ) : ℝ := gaussianPDFReal 0 t x

/-- Density at `y` of Brownian motion from `x` killed at zero. -/
def k (t : ℝ≥0) (x y : ℝ) : ℝ := g t (y - x) - g t (y + x)

/-- Density at time `t` of the first passage to the level `x`. -/
def u (t : ℝ≥0) (x : ℝ) : ℝ := x / t * g t x

lemma g_eq (t : ℝ≥0) (x : ℝ) : g t x = (√(2 * π * t))⁻¹ * Real.exp (-x ^ 2 / (2 * t)) := by
  simp [g, gaussianPDFReal]

lemma g_nonneg (t : ℝ≥0) (x : ℝ) : 0 ≤ g t x := gaussianPDFReal_nonneg _ _ _

lemma g_pos {t : ℝ≥0} (ht : t ≠ 0) (x : ℝ) : 0 < g t x := gaussianPDFReal_pos _ _ _ ht

lemma g_neg (t : ℝ≥0) (x : ℝ) : g t (-x) = g t x := by simp [g_eq]

lemma g_abs (t : ℝ≥0) (x : ℝ) : g t |x| = g t x := by simp [g_eq, sq_abs]

@[fun_prop]
lemma measurable_g : Measurable fun p : ℝ≥0 × ℝ => g p.1 p.2 := by
  simp only [g_eq]; fun_prop

lemma continuous_g (t : ℝ≥0) : Continuous (g t) := by
  have : g t = fun x => (√(2 * π * t))⁻¹ * Real.exp (-x ^ 2 / (2 * t)) := funext (g_eq t)
  rw [this]; fun_prop

lemma g_le (t : ℝ≥0) (x : ℝ) : g t x ≤ (√(2 * π * t))⁻¹ := by
  rw [g_eq]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  have : 0 ≤ x ^ 2 / (2 * (t : ℝ)) := by positivity
  rw [neg_div]; linarith

lemma k_symm (t : ℝ≥0) (x y : ℝ) : k t x y = k t y x := by
  unfold k
  rw [add_comm y x, ← g_neg t (y - x), neg_sub]

lemma k_nonneg (t : ℝ≥0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ k t x y := by
  unfold k
  rw [sub_nonneg, g_eq, g_eq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
  nlinarith [mul_nonneg hx hy]

lemma u_nonneg (t : ℝ≥0) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ u t x :=
  mul_nonneg (div_nonneg hx t.2) (g_nonneg _ _)

@[fun_prop]
lemma measurable_k : Measurable fun p : ℝ≥0 × ℝ × ℝ => k p.1 p.2.1 p.2.2 := by
  unfold k
  exact (measurable_g.comp (f := fun p : ℝ≥0 × ℝ × ℝ => (p.1, p.2.2 - p.2.1)) (by fun_prop)).sub
    (measurable_g.comp (f := fun p : ℝ≥0 × ℝ × ℝ => (p.1, p.2.2 + p.2.1)) (by fun_prop))

@[fun_prop]
lemma measurable_u : Measurable fun p : ℝ≥0 × ℝ => u p.1 p.2 := by
  unfold u
  exact (by fun_prop : Measurable fun p : ℝ≥0 × ℝ => p.2 / (p.1 : ℝ)).mul measurable_g

/-! ## Cauchy–Schlömilch and the convolution identity -/

lemma int_gauss_line {T : ℝ} (hT : 0 < T) : ∫ z : ℝ, Real.exp (-z ^ 2 / (2 * T)) = √(2 * π * T) := by
  have h := integral_gaussian (1 / (2 * T))
  rw [show π / (1 / (2 * T)) = 2 * π * T by field_simp] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only; congr 1; ring

lemma integrable_gauss_line {T : ℝ} (hT : 0 < T) : Integrable fun z : ℝ => Real.exp (-z ^ 2 / (2 * T)) := by
  refine (integrable_exp_neg_mul_sq (b := 1 / (2 * T)) (by positivity)).congr (Eventually.of_forall fun z => ?_)
  simp only; congr 1; ring

lemma lint_gauss_line {T : ℝ} (hT : 0 < T) :
    ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (-z ^ 2 / (2 * T))) = ENNReal.ofReal (√(2 * π * T)) := by
  rw [← int_gauss_line hT, ofReal_integral_eq_lintegral_ofReal (integrable_gauss_line hT)
    (Eventually.of_forall fun z => (Real.exp_pos _).le)]

lemma schlomilch {w c T : ℝ} (hw : 0 < w) (hc : 0 < c) (hT : 0 < T) :
    ∫⁻ μ in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-(w * μ - c / μ) ^ 2 / (2 * T)))
      = ENNReal.ofReal (√(2 * π * T) / (2 * w)) := by
  set F : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-z ^ 2 / (2 * T))) with hF
  have hFm : Measurable F := by fun_prop
  set ψ : ℝ → ℝ := fun μ => w * μ - c / μ with hψ
  have hd : ∀ μ ∈ Ioi (0:ℝ), HasDerivWithinAt ψ (w + c / μ ^ 2) (Ioi 0) μ := by
    intro μ hμ
    have h0 : μ ≠ 0 := ne_of_gt hμ
    have h1 : HasDerivAt ψ (w * 1 - (0 * μ - c * 1) / μ ^ 2) μ :=
      ((hasDerivAt_id μ).const_mul w).sub ((hasDerivAt_const μ c).div (hasDerivAt_id μ) h0)
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    field_simp; ring
  have hmono : StrictMonoOn ψ (Ioi 0) := by
    intro a ha b _ hab
    have h1 : c / b < c / a := div_lt_div_of_pos_left hc ha hab
    have h2 : w * a < w * b := by nlinarith
    simp only [hψ]; linarith
  have himg : ψ '' Ioi 0 = univ := by
    refine eq_univ_of_forall fun z => ?_
    have hsq : 0 < √(z ^ 2 + 4 * w * c) := Real.sqrt_pos.2 (by nlinarith [mul_pos hw hc, sq_nonneg z])
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ z ^ 2 + 4 * w * c by nlinarith [mul_pos hw hc, sq_nonneg z])
    have hlt : |z| < √(z ^ 2 + 4 * w * c) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg z) (by nlinarith [mul_pos hw hc])
    have hpos : 0 < z + √(z ^ 2 + 4 * w * c) := by
      have := neg_abs_le z; linarith
    refine ⟨(z + √(z ^ 2 + 4 * w * c)) / (2 * w), div_pos hpos (by linarith), ?_⟩
    have h2w : (2:ℝ) * w ≠ 0 := by positivity
    simp only [hψ]
    generalize √(z ^ 2 + 4 * w * c) = s at hs hpos ⊢
    have e1 : w * ((z + s) / (2 * w)) = (z + s) / 2 := by field_simp
    have e2 : c / ((z + s) / (2 * w)) = (s - z) / 2 := by
      rw [div_eq_iff (div_ne_zero hpos.ne' h2w), div_mul_div_comm, eq_div_iff (mul_ne_zero two_ne_zero h2w)]
      linear_combination -hs
    rw [e1, e2]; ring
  have h1 : ∫⁻ z, F z = ∫⁻ μ in Ioi (0:ℝ), ENNReal.ofReal (w + c / μ ^ 2) * F (ψ μ) := by
    have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hmono.injOn F
    rw [himg, Measure.restrict_univ] at h
    rw [h]
    refine setLIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    have : 0 ≤ w + c / μ ^ 2 := by positivity
    simp only [abs_of_nonneg this]
  set I : ℝ≥0∞ := ∫⁻ μ in Ioi (0:ℝ), F (ψ μ) with hI
  -- the substitution `μ = c / (w ν)`
  set φ : ℝ → ℝ := fun ν => c / (w * ν) with hφ
  have hd' : ∀ ν ∈ Ioi (0:ℝ), HasDerivWithinAt φ (-(c / (w * ν ^ 2))) (Ioi 0) ν := by
    intro ν hν
    have h0 : ν ≠ 0 := ne_of_gt hν
    have h0' : w * ν ≠ 0 := mul_ne_zero hw.ne' h0
    have h1 : HasDerivAt φ ((0 * (w * ν) - c * (w * 1)) / (w * ν) ^ 2) ν :=
      (hasDerivAt_const ν c).div ((hasDerivAt_id ν).const_mul w) h0'
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    field_simp; ring
  have hinj : InjOn φ (Ioi 0) := by
    intro a ha b hb hab
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hb0 : b ≠ 0 := ne_of_gt hb
    simp only [hφ] at hab
    rw [div_eq_div_iff (mul_ne_zero hw.ne' ha0) (mul_ne_zero hw.ne' hb0)] at hab
    exact (mul_left_cancel₀ hw.ne' (mul_left_cancel₀ hc.ne' hab)).symm
  have himg' : φ '' Ioi 0 = Ioi 0 := by
    refine Subset.antisymm ?_ fun μ hμ => ?_
    · rintro _ ⟨ν, hν, rfl⟩
      exact div_pos hc (mul_pos hw hν)
    · have h0 : μ ≠ 0 := ne_of_gt hμ
      refine ⟨c / (w * μ), div_pos hc (mul_pos hw hμ), ?_⟩
      simp only [hφ]; field_simp
  have h2 : ∫⁻ μ in Ioi (0:ℝ), ENNReal.ofReal (c / μ ^ 2) * F (ψ μ) = ENNReal.ofReal w * I := by
    have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd' hinj
      (fun μ => ENNReal.ofReal (c / μ ^ 2) * F (ψ μ))
    rw [himg'] at h
    rw [h, hI, ← lintegral_const_mul _ (by simp only [hψ]; fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun ν hν => ?_
    have h0 : ν ≠ 0 := ne_of_gt hν
    have hψφ : ψ (φ ν) = -ψ ν := by
      simp only [hψ, hφ]; field_simp; ring
    have hF' : F (ψ (φ ν)) = F (ψ ν) := by rw [hψφ]; simp only [hF, neg_sq]
    have ha : 0 ≤ c / (w * ν ^ 2) := by positivity
    have hprod : c / (w * ν ^ 2) * (c / φ ν ^ 2) = w := by
      simp only [hφ]; field_simp
    simp only [abs_neg, abs_of_nonneg ha]
    rw [hF', ← mul_assoc, ← ENNReal.ofReal_mul ha, hprod]
  have h3 : ∫⁻ z, F z = ENNReal.ofReal (2 * w) * I := by
    rw [h1]
    have : ∀ μ : ℝ, ENNReal.ofReal (w + c / μ ^ 2) * F (ψ μ)
        = ENNReal.ofReal w * F (ψ μ) + ENNReal.ofReal (c / μ ^ 2) * F (ψ μ) := fun μ => by
      rw [ENNReal.ofReal_add hw.le (by positivity), add_mul]
    simp only [this]
    rw [lintegral_add_left (by simp only [hψ]; fun_prop), lintegral_const_mul _ (by simp only [hψ]; fun_prop),
      h2, ← hI, two_mul, ENNReal.ofReal_add hw.le hw.le, add_mul]
  have h4 : ENNReal.ofReal (√(2 * π * T)) = ENNReal.ofReal (2 * w) * I := (lint_gauss_line hT).symm.trans h3
  have h2w : 0 < 2 * w := by linarith
  show I = _
  rw [ENNReal.ofReal_div_of_pos h2w, h4, mul_comm,
    ENNReal.mul_div_cancel_right (by simpa using h2w) ENNReal.ofReal_ne_top]

lemma schlomilch' {w c T : ℝ} (hw : 0 < w) (hc : 0 ≤ c) (hT : 0 < T) :
    ∫⁻ μ in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-(w * μ - c / μ) ^ 2 / (2 * T)))
      = ENNReal.ofReal (√(2 * π * T) / (2 * w)) := by
  rcases hc.lt_or_eq with h | h
  · exact schlomilch hw h hT
  subst h
  have hT' : 0 < T / w ^ 2 := by positivity
  have e : ∀ μ : ℝ, -(w * μ - 0 / μ) ^ 2 / (2 * T) = -μ ^ 2 / (2 * (T / w ^ 2)) := fun μ => by
    rw [zero_div, sub_zero]; field_simp
  simp only [e]
  set F : ℝ → ℝ≥0∞ := fun μ => ENNReal.ofReal (Real.exp (-μ ^ 2 / (2 * (T / w ^ 2)))) with hF
  have hsym : ∫⁻ μ in Iio (0:ℝ), F μ = ∫⁻ μ in Ioi (0:ℝ), F μ := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding F (Ioi 0)
    rw [← h]
    have : (Neg.neg ⁻¹' Ioi (0:ℝ)) = Iio 0 := by ext x; simp
    rw [this]
    exact setLIntegral_congr_fun measurableSet_Iio fun x _ => by simp only [hF, neg_sq]
  have htot : ∫⁻ μ, F μ = 2 * ∫⁻ μ in Ioi (0:ℝ), F μ := by
    rw [← lintegral_add_compl F measurableSet_Ioi, compl_Ioi, setLIntegral_congr Iio_ae_eq_Iic.symm, hsym, two_mul]
  have hval : ∫⁻ μ, F μ = ENNReal.ofReal (√(2 * π * T) / w) := by
    rw [hF, lint_gauss_line hT']
    congr 1
    rw [show 2 * π * (T / w ^ 2) = 2 * π * T / w ^ 2 by ring, Real.sqrt_div' _ (sq_nonneg w), Real.sqrt_sq hw.le]
  have h5 : 2 * ∫⁻ μ in Ioi (0:ℝ), F μ = 2 * ENNReal.ofReal (√(2 * π * T) / (2 * w)) := by
    rw [← htot, hval, show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two]
    congr 1; field_simp
  exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 h5

/-- The heat kernel is the first passage density to `w` convolved with the heat kernel. -/
theorem conv_g_u {T : ℝ≥0} (hT : T ≠ 0) (c : ℝ) {w : ℝ} (hw : 0 < w) :
    ∫⁻ s in Ioo (0:ℝ) T, ENNReal.ofReal (g s.toNNReal c * u (T - s.toNNReal) w)
      = ENNReal.ofReal (g T (|c| + w)) := by
  have hTr : (0:ℝ) < T := by exact_mod_cast pos_iff_ne_zero.2 hT
  set a : ℝ := |c| with ha
  have ha0 : 0 ≤ a := abs_nonneg c
  set φ : ℝ → ℝ := fun μ => T * μ ^ 2 / (1 + μ ^ 2) with hφ
  have hden : ∀ μ : ℝ, 0 < 1 + μ ^ 2 := fun μ => by positivity
  have hd : ∀ μ ∈ Ioi (0:ℝ), HasDerivWithinAt φ (2 * T * μ / (1 + μ ^ 2) ^ 2) (Ioi 0) μ := by
    intro μ _
    have h1 : HasDerivAt φ ((T * (2 * μ ^ 1) * (1 + μ ^ 2) - T * μ ^ 2 * (2 * μ ^ 1)) / (1 + μ ^ 2) ^ 2) μ :=
      ((hasDerivAt_pow 2 μ).const_mul (T:ℝ)).div ((hasDerivAt_pow 2 μ).const_add 1) (hden μ).ne'
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    congr 1; ring
  have hinj : InjOn φ (Ioi 0) := by
    intro x hx y hy hxy
    simp only [hφ] at hxy
    rw [div_eq_div_iff (hden x).ne' (hden y).ne'] at hxy
    have h2 : (T:ℝ) * x ^ 2 = T * y ^ 2 := by nlinarith
    have h3 : x ^ 2 = y ^ 2 := mul_left_cancel₀ hTr.ne' h2
    exact (pow_left_inj₀ (le_of_lt hx) (le_of_lt hy) two_ne_zero).1 h3
  have himg : φ '' Ioi 0 = Ioo (0:ℝ) T := by
    refine Subset.antisymm ?_ fun s hs => ?_
    · rintro _ ⟨μ, hμ, rfl⟩
      have hμ0 : (0:ℝ) < μ := hμ
      refine ⟨div_pos (mul_pos hTr (by positivity)) (hden μ), ?_⟩
      rw [hφ]; simp only
      rw [div_lt_iff₀ (hden μ)]; nlinarith
    · have h1 : 0 < (T:ℝ) - s := by linarith [hs.2]
      refine ⟨√(s / (T - s)), Real.sqrt_pos.2 (div_pos hs.1 h1), ?_⟩
      simp only [hφ, Real.sq_sqrt (div_pos hs.1 h1).le]
      have e : 1 + s / (T - s) = T / (T - s) := by
        rw [eq_div_iff h1.ne', add_mul, div_mul_cancel₀ _ h1.ne']; ring
      rw [e, ← mul_div_assoc, div_div_div_cancel_right₀ h1.ne', mul_div_cancel_left₀ _ hTr.ne']
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj
    (fun s => ENNReal.ofReal (g s.toNNReal c * u (T - s.toNNReal) w))
  rw [himg] at h
  rw [h]
  have key : ∀ μ ∈ Ioi (0:ℝ), ENNReal.ofReal |2 * T * μ / (1 + μ ^ 2) ^ 2|
        * ENNReal.ofReal (g (φ μ).toNNReal c * u (T - (φ μ).toNNReal) w)
      = ENNReal.ofReal (w / (π * T) * Real.exp (-(a + w) ^ 2 / (2 * T)))
        * ENNReal.ofReal (Real.exp (-(w * μ - a / μ) ^ 2 / (2 * T))) := by
    intro μ hμ
    have hμ0 : (0:ℝ) < μ := hμ
    have hφ0 : 0 ≤ φ μ := by simp only [hφ]; positivity
    have hφT : φ μ ≤ T := by
      simp only [hφ]; rw [div_le_iff₀ (hden μ)]; nlinarith
    have e1 : (((φ μ).toNNReal : ℝ≥0) : ℝ) = T * μ ^ 2 / (1 + μ ^ 2) := Real.coe_toNNReal _ hφ0
    have e2 : (((T - (φ μ).toNNReal : ℝ≥0)) : ℝ) = T / (1 + μ ^ 2) := by
      rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.2 hφT), e1]
      field_simp; ring
    have hD : 0 ≤ 2 * T * μ / (1 + μ ^ 2) ^ 2 := by positivity
    rw [abs_of_nonneg hD, ← ENNReal.ofReal_mul hD, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [u, g_eq, g_eq, e1, e2]
    have hq : (0:ℝ) < 1 + μ ^ 2 := hden μ
    have hs1 : √(2 * π * (T * μ ^ 2 / (1 + μ ^ 2))) = √(2 * π * T) * μ / √(1 + μ ^ 2) := by
      rw [show 2 * π * (T * μ ^ 2 / (1 + μ ^ 2)) = 2 * π * T * μ ^ 2 / (1 + μ ^ 2) by ring,
        Real.sqrt_div' _ hq.le, Real.sqrt_mul' _ (sq_nonneg μ), Real.sqrt_sq hμ0.le]
    have hs2 : √(2 * π * (T / (1 + μ ^ 2))) = √(2 * π * T) / √(1 + μ ^ 2) := by
      rw [show 2 * π * (T / (1 + μ ^ 2)) = 2 * π * T / (1 + μ ^ 2) by ring, Real.sqrt_div' _ hq.le]
    have hexp : Real.exp (-c ^ 2 / (2 * (T * μ ^ 2 / (1 + μ ^ 2)))) * Real.exp (-w ^ 2 / (2 * (T / (1 + μ ^ 2))))
        = Real.exp (-(a + w) ^ 2 / (2 * T)) * Real.exp (-(w * μ - a / μ) ^ 2 / (2 * T)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← sq_abs c, ← ha]
      congr 1; field_simp; ring
    have hS := Real.sq_sqrt hq.le
    have hR := Real.sq_sqrt (show (0:ℝ) ≤ 2 * π * T by positivity)
    have hSp : 0 < √(1 + μ ^ 2) := Real.sqrt_pos.2 hq
    have hRp : 0 < √(2 * π * T) := Real.sqrt_pos.2 (by positivity)
    have hpre : 2 * T * μ / (1 + μ ^ 2) ^ 2 * ((√(2 * π * T) * μ / √(1 + μ ^ 2))⁻¹
        * (w / (T / (1 + μ ^ 2)) * (√(2 * π * T) / √(1 + μ ^ 2))⁻¹)) = w / (π * T) := by
      generalize hS' : √(1 + μ ^ 2) = S at hS hSp ⊢
      generalize hR' : √(2 * π * T) = R at hR hRp ⊢
      rw [← hS]
      field_simp
      rw [hR]; ring
    rw [hs1, hs2]
    calc _ = (2 * T * μ / (1 + μ ^ 2) ^ 2 * ((√(2 * π * T) * μ / √(1 + μ ^ 2))⁻¹
            * (w / (T / (1 + μ ^ 2)) * (√(2 * π * T) / √(1 + μ ^ 2))⁻¹)))
          * (Real.exp (-c ^ 2 / (2 * (T * μ ^ 2 / (1 + μ ^ 2)))) * Real.exp (-w ^ 2 / (2 * (T / (1 + μ ^ 2))))) := by
          ring
      _ = _ := by rw [hpre, hexp]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi key, lintegral_const_mul _ (by fun_prop),
    schlomilch' hw ha0 hTr, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [g_eq]
  have hR := Real.sq_sqrt (show (0:ℝ) ≤ 2 * π * T by positivity)
  have hRp : 0 < √(2 * π * T) := Real.sqrt_pos.2 (by positivity)
  have : w / (π * T) * (√(2 * π * T) / (2 * w)) = (√(2 * π * T))⁻¹ := by
    generalize hR' : √(2 * π * T) = R at hR hRp ⊢
    field_simp
    rw [hR]; ring
  calc _ = (w / (π * T) * (√(2 * π * T) / (2 * w))) * Real.exp (-(a + w) ^ 2 / (2 * T)) := by ring
    _ = _ := by rw [this]

/-- The last passage decomposition of the killed kernel at the level `b`. -/
theorem k_last {T : ℝ≥0} (hT : T ≠ 0) {z b w : ℝ} (hz : 0 ≤ z) (hb : 0 < b) (hw : 0 < w) :
    ∫⁻ s in Ioo (0:ℝ) T, ENNReal.ofReal (k s.toNNReal z b * u (T - s.toNNReal) w)
      = ENNReal.ofReal (k T z (b + w) - if b < z then k T (z - b) w else 0) := by
  have h1 : (∫⁻ s in Ioo (0:ℝ) T, ENNReal.ofReal (k s.toNNReal z b * u (T - s.toNNReal) w))
      + (∫⁻ s in Ioo (0:ℝ) T, ENNReal.ofReal (g s.toNNReal (b + z) * u (T - s.toNNReal) w))
      = ∫⁻ s in Ioo (0:ℝ) T, ENNReal.ofReal (g s.toNNReal (b - z) * u (T - s.toNNReal) w) := by
    have hm : Measurable fun s : ℝ => ENNReal.ofReal (g s.toNNReal (b + z) * u (T - s.toNNReal) w) := by
      refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
      · exact measurable_g.comp (f := fun s : ℝ => (s.toNNReal, b + z)) (by fun_prop)
      · exact measurable_u.comp (f := fun s : ℝ => (T - s.toNNReal, w))
          ((measurable_const.sub measurable_real_toNNReal).prodMk measurable_const)
    refine (lintegral_add_right _ hm).symm.trans (lintegral_congr fun s => ?_)
    have hu := u_nonneg (T - s.toNNReal) hw.le
    rw [← ENNReal.ofReal_add (mul_nonneg (k_nonneg _ hz hb.le) hu) (mul_nonneg (g_nonneg _ _) hu), k]
    congr 1; ring
  rw [conv_g_u hT (b + z) hw, conv_g_u hT (b - z) hw] at h1
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top h1, ← ENNReal.ofReal_sub _ (g_nonneg _ _),
    abs_of_nonneg (show 0 ≤ b + z by linarith)]
  congr 1
  split_ifs with h
  · rw [abs_of_neg (show b - z < 0 by linarith)]
    unfold k
    rw [show w - (z - b) = b + w - z by ring, show -(b - z) + w = w + (z - b) by ring,
      show b + z + w = b + w + z by ring]
    ring
  · rw [abs_of_nonneg (show 0 ≤ b - z by linarith)]
    unfold k
    rw [show b - z + w = b + w - z by ring, show b + z + w = b + w + z by ring, sub_zero]

end MoT.Pf.S04_L2
