import IGBlueprint.S25FieldsData
import MoT.Pf.S23_P5af

/-!
# Rescaled test fields, and a Gaussian variable minus an independent Gaussian part
-/

namespace MoT.Pf.S23_P5a

open MeasureTheory ProbabilityTheory Filter Topology Metric Set InnerProductSpace Complex
open scoped Real NNReal

/-- If `X` and `Y` are independent and both `X + Y` and `Y` are centred Gaussian, so is `X`. -/
lemma hasLaw_sub_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {a b : ℝ≥0} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hi : IndepFun X Y P) (hs : HasLaw (X + Y) (gaussianReal 0 a) P)
    (hy : HasLaw Y (gaussianReal 0 b) P) : b ≤ a ∧ HasLaw X (gaussianReal 0 (a - b)) P := by
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  have e : ∀ s : ℝ, charFun (P.map X) s = Complex.exp (-(((a : ℝ) - b) * s ^ 2 / 2 : ℝ)) := by
    intro s
    have h := congrFun (hi.charFun_map_add_eq_mul hX hY) s
    rw [hs.map_eq, Pi.mul_apply, hy.map_eq, charFun_gaussianReal, charFun_gaussianReal] at h
    simp only [ofReal_zero, mul_zero, zero_mul, zero_sub] at h
    refine mul_right_cancel₀ (Complex.exp_ne_zero (-((b : ℝ) * (s : ℂ) ^ 2 / 2))) ?_
    calc charFun (P.map X) s * Complex.exp (-((b : ℝ) * (s : ℂ) ^ 2 / 2))
        = Complex.exp (-((a : ℝ) * (s : ℂ) ^ 2 / 2)) := h.symm
      _ = _ := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
  have le : b ≤ a := by
    by_contra hab
    have hab' : (a : ℝ) < b := by exact_mod_cast not_le.1 hab
    have h := norm_charFun_le_one (μ := P.map X) 1
    rw [e 1, ← ofReal_neg, ← ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff] at h
    nlinarith
  refine ⟨le, hX, Measure.ext_of_charFun (funext fun s => ?_)⟩
  rw [e s, charFun_gaussianReal]
  congr 1
  rw [NNReal.coe_sub le]
  push_cast
  ring

/-- Smooth and zero outside the disk of radius `11/2`. -/
def Nice (H : ℂ → ℝ) : Prop := ContDiff ℝ (⊤ : ℕ∞) H ∧ ∀ y, 11 / 2 < ‖y‖ → H y = 0

lemma nice_zero : Nice 0 := ⟨contDiff_const, fun _ _ => rfl⟩

lemma nice_sm {v : ℂ → ℝ} (hv : Disk5 v) : Nice (sm v) :=
  ⟨contDiff_sm hv, fun _ hy => sm_eq_zero hv hy.le⟩

lemma nice_eta {w : ℂ} (hw : ‖w‖ < 5) : Nice fun y => eta (y - w) :=
  ⟨contDiff_eta.comp (contDiff_id.sub contDiff_const), fun y hy => eta_eq_zero (by
    have := norm_sub_norm_le y w
    linarith)⟩

lemma Nice.fderiv_eq_zero {H : ℂ → ℝ} (h : Nice H) {y : ℂ} (hy : 11 / 2 < ‖y‖) :
    fderiv ℝ H y = 0 := by
  have : H =ᶠ[𝓝 y] 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hy)] with z hz
    exact h.2 z hz
  rw [this.fderiv_eq]
  simp

/-- The field `H` moved to the disk of centre `c` and scale `t`. -/
noncomputable def scl (c : ℂ) (t : ℝ) (H : ℂ → ℝ) (x : ℂ) : ℝ := t⁻¹ * H ((x - c) / t)

variable {c : ℂ} {t : ℝ} {H H₁ H₂ : ℂ → ℝ}

lemma norm_div_scale (ht : 0 < t) (x : ℂ) : ‖x / (t : ℂ)‖ = ‖x‖ / t := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]

lemma norm_le_of_scl_ne_zero (h : Nice H) (ht : 0 < t) {x : ℂ} (hx : scl c t H x ≠ 0) :
    ‖x - c‖ ≤ 11 / 2 * t := by
  by_contra hc
  refine hx ?_
  rw [scl, h.2 _ (by rw [norm_div_scale ht, lt_div_iff₀ ht]; exact not_le.1 hc), mul_zero]

lemma contDiff_scl (h : Nice H) : ContDiff ℝ (⊤ : ℕ∞) (scl c t H) :=
  contDiff_const.mul (h.1.comp ((contDiff_id.sub contDiff_const).mul
    (contDiff_const (c := (t : ℂ)⁻¹))))

lemma tsupport_scl (h : Nice H) (ht : 0 < t) :
    tsupport (scl c t H) ⊆ closedBall c (11 / 2 * t) :=
  closure_minimal (fun x hx => by
    rw [mem_closedBall, dist_eq_norm]
    exact norm_le_of_scl_ne_zero h ht hx) isClosed_closedBall

lemma hasCompactSupport_scl (h : Nice H) (ht : 0 < t) : HasCompactSupport (scl c t H) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (tsupport_scl h ht)

lemma fderiv_scl (h : Nice H) (x v : ℂ) :
    fderiv ℝ (scl c t H) x v = t⁻¹ * t⁻¹ * fderiv ℝ H ((x - c) / t) v := by
  have e : ∀ z : ℂ, (z - c) / (t : ℂ) = t⁻¹ • (z - c) := by
    intro z
    rw [Complex.real_smul, ofReal_inv, div_eq_inv_mul]
  have d : HasFDerivAt (fun z : ℂ => (z - c) / (t : ℂ)) (t⁻¹ • ContinuousLinearMap.id ℝ ℂ) x := by
    simp_rw [e]
    exact ((hasFDerivAt_id x).sub_const c).const_smul t⁻¹
  have dH : DifferentiableAt ℝ H ((x - c) / t) := h.1.differentiable (by simp) _
  have := (dH.hasFDerivAt.comp x d).const_mul t⁻¹
  rw [show scl c t H = fun z => t⁻¹ * (H ∘ fun z : ℂ => (z - c) / (t : ℂ)) z from rfl,
    this.fderiv]
  simp only [smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.coe_id', id_eq, map_smul, smul_eq_mul]
  ring

lemma negDiv_scl (h₁ : Nice H₁) (h₂ : Nice H₂) (x : ℂ) :
    negDiv (scl c t H₁) (scl c t H₂) x = t⁻¹ * t⁻¹ * negDiv H₁ H₂ ((x - c) / t) := by
  simp only [negDiv, fderiv_scl h₁, fderiv_scl h₂]
  ring

lemma negDiv_eq_zero (h₁ : Nice H₁) (h₂ : Nice H₂) {y : ℂ} (hy : 11 / 2 < ‖y‖) :
    negDiv H₁ H₂ y = 0 := by
  simp [negDiv, h₁.fderiv_eq_zero hy, h₂.fderiv_eq_zero hy]

lemma integral_aff (F : ℂ → ℝ) (c : ℂ) (ht : 0 < t) :
    ∫ y, F (c + t * y) = (t ^ 2)⁻¹ * ∫ x, F x := by
  have a := Measure.integral_comp_smul_of_nonneg volume (fun z => F (c + z)) t (hR := ht.le)
  rw [Complex.finrank_real_complex, integral_add_left_eq_self F c] at a
  simpa only [Complex.real_smul, smul_eq_mul] using a

lemma integral_eq_aff (F : ℂ → ℝ) (c : ℂ) (ht : 0 < t) :
    ∫ x, F x = t ^ 2 * ∫ y, F (c + t * y) := by
  rw [integral_aff F c ht, mul_inv_cancel_left₀ (pow_ne_zero 2 ht.ne')]

lemma aff_back (ht : 0 < t) (c y : ℂ) : (c + t * y - c) / (t : ℂ) = y := by
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ this]

lemma integral_mul_negDiv_scl (h₁ : Nice H₁) (h₂ : Nice H₂) (ht : 0 < t) (f : ℂ → ℝ) :
    ∫ x, f x * negDiv (scl c t H₁) (scl c t H₂) x = ∫ y, f (c + t * y) * negDiv H₁ H₂ y := by
  rw [integral_eq_aff _ c ht, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show t ^ 2 * (f (c + t * y) * negDiv (scl c t H₁) (scl c t H₂) (c + t * y)) = _
  rw [negDiv_scl h₁ h₂, aff_back ht]
  have : t ≠ 0 := ht.ne'
  field_simp

lemma integral_scl_sq (ht : 0 < t) (H : ℂ → ℝ) : ∫ x, scl c t H x ^ 2 = ∫ y, H y ^ 2 := by
  rw [integral_eq_aff _ c ht, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show t ^ 2 * scl c t H (c + t * y) ^ 2 = H y ^ 2
  rw [scl, aff_back ht]
  have : t ≠ 0 := ht.ne'
  field_simp

lemma sq_sum_of_disjoint {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i j, f i ≠ 0 → f j ≠ 0 → i = j) : (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 := by
  classical
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single i, sq]
  · intro j _ hj
    by_contra hc
    exact hj (h i j (left_ne_zero_of_mul hc) (right_ne_zero_of_mul hc)).symm
  · exact fun hn => absurd hi hn

lemma norm_sq_functional (L : ℂ →L[ℝ] ℝ) : ‖L‖ ^ 2 = L 1 ^ 2 + L I ^ 2 := by
  set a := L 1 with ha
  set b := L I with hb
  have ev : ∀ z : ℂ, L z = z.re * a + z.im * b := by
    intro z
    have : z = z.re • (1 : ℂ) + z.im • I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one, re_add_im]
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have nn : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have up : ‖L‖ ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
    refine L.opNorm_le_bound (Real.sqrt_nonneg _) fun z => ?_
    rw [Real.norm_eq_abs, ev, Complex.norm_eq_sqrt_sq_add_sq,
      ← Real.sqrt_mul nn, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [sq_nonneg (z.re * b - z.im * a)]
  have low : a ^ 2 + b ^ 2 ≤ ‖L‖ ^ 2 := by
    have h := L.le_opNorm ((a : ℂ) + b * I)
    rw [ev, Complex.norm_add_mul_I, Real.norm_eq_abs] at h
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at h
    rw [abs_of_nonneg (by nlinarith)] at h
    have s := Real.sq_sqrt nn
    have s0 := Real.sqrt_nonneg (a ^ 2 + b ^ 2)
    have n0 := norm_nonneg L
    have : Real.sqrt (a ^ 2 + b ^ 2) ≤ ‖L‖ := by
      rcases eq_or_lt_of_le s0 with z | z
      · rw [← z]; exact n0
      · refine le_of_mul_le_mul_right ?_ z
        nlinarith
    nlinarith
  refine le_antisymm ?_ low
  calc ‖L‖ ^ 2 ≤ Real.sqrt (a ^ 2 + b ^ 2) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) up 2
    _ = _ := Real.sq_sqrt nn

end MoT.Pf.S23_P5a
