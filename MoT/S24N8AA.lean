import Mathlib

/-!
# 24.N7 (c), part A: the occupation measure of Brownian motion of variance rate two with drift `-a`

`green`: for `H ≥ 0` which vanishes on `(-∞, 0]`, the mean of `∫_0^∞ H(√2 B_s - a s) ds` is `∫_0^∞ a⁻¹ e^{-ay} H(y) dy`. Both measures, multiplied by
`e^{(a/2) y}`, are finite with characteristic function `1 / (a²/4 + t²)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S24N8A

/-- The value at the time `s`, from a standard Gaussian. -/
def vl (a : ℝ) (p : ℝ × ℝ) : ℝ := √2 * (√p.1 * p.2) - a * p.1

theorem continuous_val (a : ℝ) : Continuous (vl a) := by unfold vl; fun_prop

abbrev gs : Measure ℝ := gaussianReal 0 1

theorem int_val (a : ℝ) (w : ℂ) {s : ℝ} (hs : 0 < s) :
    ∫ x, Complex.exp (w * (vl a (s, x) : ℝ)) ∂gs = Complex.exp ((w ^ 2 - a * w) * s) := by
  have h := complexMGF_id_gaussianReal (μ := 0) (v := 1) (w * ((√2 * √s : ℝ) : ℂ))
  unfold complexMGF at h
  have e : ∀ x : ℝ, Complex.exp (w * (vl a (s, x) : ℝ)) =
      Complex.exp (w * ((√2 * √s : ℝ) : ℂ) * (id x : ℝ)) * Complex.exp (-(a * w * s)) := fun x => by
    rw [← Complex.exp_add]; congr 1; unfold vl; push_cast; simp only [id]; ring
  simp only [e]
  rw [integral_mul_const, h, ← Complex.exp_add]
  congr 1
  have h2 : ((√2 * √s : ℝ) : ℂ) ^ 2 = 2 * s := by
    rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hs.le]; push_cast; ring
  have h3 : (w * ((√2 * √s : ℝ) : ℂ)) ^ 2 = 2 * s * w ^ 2 := by rw [mul_pow, h2]; ring
  rw [h3]; push_cast; ring

/-- Time and a standard Gaussian. -/
def tg : Measure (ℝ × ℝ) := (volume.restrict (Ioi 0)).prod gs

instance : SFinite tg := by unfold tg; infer_instance

theorem integrable_pt (a θ s : ℝ) : Integrable (fun x => Real.exp (θ * vl a (s, x))) gs := by
  have h := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (θ * (√2 * √s))).mul_const (Real.exp (-(θ * (a * s))))
  refine h.congr (ae_of_all _ fun x => ?_)
  show Real.exp _ * Real.exp _ = _
  rw [← Real.exp_add]; congr 1; unfold vl; ring

theorem real_val (a θ : ℝ) {s : ℝ} (hs : 0 < s) : ∫ x, Real.exp (θ * vl a (s, x)) ∂gs = Real.exp ((θ ^ 2 - a * θ) * s) := by
  have h := int_val a θ hs
  have e : ∀ x : ℝ, Complex.exp ((θ : ℂ) * (vl a (s, x) : ℝ)) = ((Real.exp (θ * vl a (s, x)) : ℝ) : ℂ) := fun x => by push_cast; rfl
  simp only [e] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

theorem integrable_base {a : ℝ} (ha : 0 < a) : Integrable (fun p => Real.exp (a / 2 * vl a p)) tg := by
  have hc : Continuous fun p => Real.exp (a / 2 * vl a p) := by have := continuous_val a; fun_prop
  unfold tg
  refine (integrable_prod_iff hc.aestronglyMeasurable).2 ⟨ae_of_all _ fun s => integrable_pt a _ s, ?_⟩
  have h : IntegrableOn (fun s : ℝ => Real.exp (-(a ^ 2 / 4) * s)) (Ioi 0) := by
    simpa using integrableOn_exp_mul_Ioi (a := -(a ^ 2 / 4)) (by have := pow_pos ha 2; linarith) 0
  refine h.congr_fun (fun s hs => ?_) measurableSet_Ioi
  simp only [Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [real_val a _ hs]; congr 1; ring

theorem pos_re {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < a ^ 2 / 4 + t ^ 2 := by positivity

/-- The first tilted measure. -/
def m1 (a : ℝ) : Measure ℝ := (tg.withDensity fun p => ENNReal.ofReal (Real.exp (a / 2 * vl a p))).map (vl a)

/-- The second tilted measure. -/
def m2 (a : ℝ) : Measure ℝ := volume.withDensity fun y => ENNReal.ofReal (a⁻¹ * Real.exp (-(a / 2) * |y|))

theorem char1 {a : ℝ} (ha : 0 < a) (t : ℝ) : charFun (m1 a) t = 1 / ((a ^ 2 / 4 + t ^ 2 : ℝ) : ℂ) := by
  have hv := continuous_val a
  have hd : Measurable fun p => Real.exp (a / 2 * vl a p) := (by fun_prop : Continuous fun p => Real.exp (a / 2 * vl a p)).measurable
  rw [charFun_apply_real, m1, integral_map hv.measurable.aemeasurable (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have e : ∀ p : ℝ × ℝ, (ENNReal.ofReal (Real.exp (a / 2 * vl a p))).toReal • Complex.exp (t * (vl a p : ℝ) * Complex.I) =
      Complex.exp ((((a / 2 : ℝ) : ℂ) + t * Complex.I) * (vl a p : ℝ)) := fun p => by
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp only [e]
  have hi : Integrable (fun p : ℝ × ℝ => Complex.exp ((((a / 2 : ℝ) : ℂ) + t * Complex.I) * (vl a p : ℝ))) tg := by
    refine (integrable_base ha).mono' (by fun_prop) (ae_of_all _ fun p => le_of_eq ?_)
    rw [Complex.norm_exp]; congr 1; simp
  unfold tg at hi ⊢
  rw [integral_prod _ hi]
  have e2 : ∀ s ∈ Ioi (0 : ℝ), ∫ x, Complex.exp ((((a / 2 : ℝ) : ℂ) + t * Complex.I) * (vl a (s, x) : ℝ)) ∂gs =
      Complex.exp (((-(a ^ 2 / 4 + t ^ 2) : ℝ) : ℂ) * s) := fun s hs => by
    rw [int_val a _ hs]; congr 2; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi e2, integral_exp_mul_complex_Ioi (by rw [Complex.ofReal_re]; linarith [pos_re ha t])]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_neg, neg_div_neg_eq]

theorem char2 {a : ℝ} (ha : 0 < a) (t : ℝ) : charFun (m2 a) t = 1 / ((a ^ 2 / 4 + t ^ 2 : ℝ) : ℂ) := by
  have hd : Measurable fun y : ℝ => a⁻¹ * Real.exp (-(a / 2) * |y|) := by fun_prop
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  rw [charFun_apply_real, m2, integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have p1 : 0 < (((a / 2 : ℝ) : ℂ) + t * Complex.I).re := by simpa using ha
  have p2 : (-((a / 2 : ℝ) : ℂ) + t * Complex.I).re < 0 := by simpa using ha
  have e1 : ∀ y ∈ Iic (0 : ℝ), (ENNReal.ofReal (a⁻¹ * Real.exp (-(a / 2) * |y|))).toReal • Complex.exp (t * y * Complex.I) =
      (a : ℂ)⁻¹ * Complex.exp ((((a / 2 : ℝ) : ℂ) + t * Complex.I) * y) := fun y hy => by
    rw [ENNReal.toReal_ofReal (by positivity), abs_of_nonpos hy, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc,
      ← Complex.exp_add, Complex.ofReal_inv]
    congr 2; push_cast; ring
  have e2 : ∀ y ∈ Ioi (0 : ℝ), (ENNReal.ofReal (a⁻¹ * Real.exp (-(a / 2) * |y|))).toReal • Complex.exp (t * y * Complex.I) =
      (a : ℂ)⁻¹ * Complex.exp ((-((a / 2 : ℝ) : ℂ) + t * Complex.I) * y) := fun y hy => by
    rw [ENNReal.toReal_ofReal (by positivity), abs_of_pos hy, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc,
      ← Complex.exp_add, Complex.ofReal_inv]
    congr 2; push_cast; ring
  have i1 : IntegrableOn (fun y : ℝ => (ENNReal.ofReal (a⁻¹ * Real.exp (-(a / 2) * |y|))).toReal • Complex.exp (t * y * Complex.I)) (Iic 0) :=
    IntegrableOn.congr_fun (Integrable.const_mul (integrableOn_exp_mul_complex_Iic p1 0) (a : ℂ)⁻¹) (fun y hy => (e1 y hy).symm) measurableSet_Iic
  have i2 : IntegrableOn (fun y : ℝ => (ENNReal.ofReal (a⁻¹ * Real.exp (-(a / 2) * |y|))).toReal • Complex.exp (t * y * Complex.I)) (Ioi 0) :=
    IntegrableOn.congr_fun (Integrable.const_mul (integrableOn_exp_mul_complex_Ioi p2 0) (a : ℂ)⁻¹) (fun y hy => (e2 y hy).symm) measurableSet_Ioi
  rw [← intervalIntegral.integral_Iic_add_Ioi i1 i2, setIntegral_congr_fun measurableSet_Iic e1, setIntegral_congr_fun measurableSet_Ioi e2,
    integral_const_mul, integral_const_mul, integral_exp_mul_complex_Iic p1, integral_exp_mul_complex_Ioi p2]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have q1 : ((a / 2 : ℝ) : ℂ) + t * Complex.I ≠ 0 := fun h => by rw [h] at p1; simp at p1
  have q2 : -((a / 2 : ℝ) : ℂ) + t * Complex.I ≠ 0 := fun h => by rw [h] at p2; simp at p2
  have q3 : ((a ^ 2 / 4 + t ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (pos_re ha t).ne'
  have q4 : ((a ^ 2 / 4 + t ^ 2 : ℝ) : ℂ) = -((((a / 2 : ℝ) : ℂ) + t * Complex.I) * (-((a / 2 : ℝ) : ℂ) + t * Complex.I)) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [q4]
  field_simp
  push_cast; ring

theorem fin1 {a : ℝ} (ha : 0 < a) : IsFiniteMeasure (m1 a) := by
  have := isFiniteMeasure_withDensity_ofReal (integrable_base ha).2
  unfold m1; infer_instance

theorem fin2 {a : ℝ} (ha : 0 < a) : IsFiniteMeasure (m2 a) := by
  have p : 0 < a / 2 := by positivity
  have h : Integrable fun y : ℝ => a⁻¹ * Real.exp (-(a / 2) * |y|) := by
    refine Integrable.const_mul ?_ _
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_exp_mul_Iic p 0).congr_fun (fun y hy => ?_) measurableSet_Iic
      simp only [abs_of_nonpos (mem_Iic.1 hy)]; congr 1; ring
    · refine (integrableOn_exp_mul_Ioi (by linarith : -(a / 2) < 0) 0).congr_fun (fun y hy => ?_) measurableSet_Ioi
      simp only [abs_of_pos (mem_Ioi.1 hy)]
  exact isFiniteMeasure_withDensity_ofReal h.2

theorem m_eq {a : ℝ} (ha : 0 < a) : m1 a = m2 a := by
  have := fin1 ha
  have := fin2 ha
  exact Measure.ext_of_charFun (funext fun t => (char1 ha t).trans (char2 ha t).symm)

/-- **The occupation measure** on the positive half line. -/
theorem green {a : ℝ} (ha : 0 < a) {H : ℝ → ℝ≥0∞} (hH : Measurable H) (h0 : ∀ y ≤ 0, H y = 0) :
    ∫⁻ s in Ioi (0 : ℝ), ∫⁻ z, H (√2 * z - a * s) ∂gaussianReal 0 s.toNNReal =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (a⁻¹ * Real.exp (-(a * y))) * H y := by
  have hv := (continuous_val a).measurable
  have hK : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (-(a / 2) * y)) * H y := by fun_prop
  have hw : Measurable fun p => ENNReal.ofReal (Real.exp (a / 2 * vl a p)) := by fun_prop
  have h := congrArg (fun m : Measure ℝ => ∫⁻ y, ENNReal.ofReal (Real.exp (-(a / 2) * y)) * H y ∂m) (m_eq ha)
  simp only [m1, m2] at h
  rw [lintegral_map hK hv] at h
  have hKv : Measurable fun p => ENNReal.ofReal (Real.exp (-(a / 2) * vl a p)) * H (vl a p) := hK.comp hv
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hKv,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hK, tg, lintegral_prod _ (by fun_prop)] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have e : gaussianReal 0 s.toNNReal = gs.map (√s * ·) := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp
      · ext; simp [Real.sq_sqrt (mem_Ioi.1 hs).le, (mem_Ioi.1 hs).le]
    rw [e, lintegral_map (by fun_prop) (by fun_prop)]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply]
    rw [← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp [vl]
  · rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun y => ?_
    by_cases hy : 0 < y
    · rw [indicator_of_mem (mem_Ioi.2 hy), Pi.mul_apply, abs_of_pos hy, ← mul_assoc, ← ENNReal.ofReal_mul (by have := ha; positivity), mul_assoc,
        ← Real.exp_add]
      congr 4; ring
    · rw [indicator_of_notMem (by simpa using hy), Pi.mul_apply, h0 y (not_lt.1 hy)]; simp

end MoT.S24N8A
