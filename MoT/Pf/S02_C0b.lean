import InteractingSLE.Foundations.Brownian.Planar
import MoT.Pf.S02_C0a
import MoT.LevConeDef

/-!
# Section 2, piece C0: whitening, the augmented filtration, restarting and symmetries
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.Pf.S02_C0

open MoT.Lev InteractingSLE InteractingSLE.Sec2.Restart

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-! ## The linear map -/

lemma angle_mem {ρ : ℝ} (hρ : -1 < ρ ∧ ρ < 1) : angle ρ ∈ Ioo 0 π :=
  ⟨Real.arccos_pos.2 (by linarith [hρ.1]), Real.arccos_lt_pi.2 (by linarith [hρ.2])⟩

lemma cos_angle {ρ : ℝ} (hρ : -1 < ρ ∧ ρ < 1) : Real.cos (angle ρ) = -ρ :=
  Real.cos_arccos (by linarith [hρ.2]) (by linarith [hρ.1])

lemma sin_angle_pos {ρ : ℝ} (hρ : -1 < ρ ∧ ρ < 1) : 0 < Real.sin (angle ρ) :=
  Real.sin_pos_of_mem_Ioo (angle_mem hρ)

lemma whiten_re (σ ρ : ℝ) (z : ℝ × ℝ) :
    (whiten σ ρ z).re = (z.1 + z.2 * Real.cos (angle ρ)) / (σ * Real.sin (angle ρ)) := by
  simp only [whiten, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero]

lemma whiten_im (σ ρ : ℝ) (z : ℝ × ℝ) : (whiten σ ρ z).im = z.2 / σ := by
  simp only [whiten, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
    Complex.ofReal_re, Complex.I_im, mul_one, zero_add, add_zero]

lemma mem_sector_iff {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (w : ℂ) :
    w ∈ sector θ ↔ 0 < w.im ∧ w.im * Real.cos θ - w.re * Real.sin θ < 0 := by
  have key : w.im * Real.cos θ - w.re * Real.sin θ = ‖w‖ * Real.sin (w.arg - θ) := by
    rw [Real.sin_sub, ← Complex.norm_mul_cos_arg w, ← Complex.norm_mul_sin_arg w]
    ring
  have him : w.im = ‖w‖ * Real.sin w.arg := (Complex.norm_mul_sin_arg w).symm
  have hn : 0 ≤ ‖w‖ := norm_nonneg w
  constructor
  · rintro ⟨h0, h1⟩
    have hw : w ≠ 0 := by rintro rfl; simp at h0
    have hn' : 0 < ‖w‖ := norm_pos_iff.2 hw
    refine ⟨?_, ?_⟩
    · rw [him]; exact mul_pos hn' (Real.sin_pos_of_mem_Ioo ⟨h0, h1.trans hθ.2⟩)
    · rw [key]
      exact mul_neg_of_pos_of_neg hn' (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith)
        (by linarith [hθ.2]))
  · rintro ⟨h0, h1⟩
    rw [him] at h0
    rw [key] at h1
    have hn' : 0 < ‖w‖ := pos_of_mul_pos_left h0 (by
      by_contra hc
      push Not at hc
      exact absurd (mul_nonpos_of_nonneg_of_nonpos hn hc.le) (not_le.2 h0))
    have hs : 0 < Real.sin w.arg := pos_of_mul_pos_right h0 hn
    have harg0 : 0 < w.arg := by
      by_contra hc
      push Not at hc
      exact absurd (Real.sin_nonpos_of_nonpos_of_neg_pi_le hc (Complex.neg_pi_lt_arg w).le)
        (not_le.2 hs)
    refine ⟨harg0, ?_⟩
    by_contra hc
    push Not at hc
    have : 0 ≤ Real.sin (w.arg - θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Complex.arg_le_pi w, hθ.1])
    exact absurd (mul_nonneg hn this) (not_le.2 h1)

theorem whiten_image_quadrant {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) :
    whiten σ ρ '' quadrant = sector (angle ρ) := by
  have hs := sin_angle_pos hρ
  have hss : 0 < σ * Real.sin (angle ρ) := mul_pos hσ hs
  ext w
  rw [mem_sector_iff (angle_mem hρ)]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    rw [whiten_im, whiten_re]
    refine ⟨div_pos h2 hσ, ?_⟩
    have e : z.2 / σ * Real.cos (angle ρ) -
        (z.1 + z.2 * Real.cos (angle ρ)) / (σ * Real.sin (angle ρ)) * Real.sin (angle ρ) =
        -(z.1 / σ) := by
      field_simp
      ring
    rw [e]
    exact neg_lt_zero.2 (div_pos h1 hσ)
  · rintro ⟨h1, h2⟩
    refine ⟨(w.re * σ * Real.sin (angle ρ) - w.im * σ * Real.cos (angle ρ), w.im * σ), ⟨?_, ?_⟩, ?_⟩
    · have : 0 < σ * -(w.im * Real.cos (angle ρ) - w.re * Real.sin (angle ρ)) :=
        mul_pos hσ (by linarith)
      show 0 < w.re * σ * Real.sin (angle ρ) - w.im * σ * Real.cos (angle ρ)
      linear_combination this
    · exact mul_pos h1 hσ
    · apply Complex.ext
      · rw [whiten_re]
        show (w.re * σ * Real.sin (angle ρ) - w.im * σ * Real.cos (angle ρ) +
          w.im * σ * Real.cos (angle ρ)) / (σ * Real.sin (angle ρ)) = w.re
        rw [sub_add_cancel, div_eq_iff hss.ne']
        ring
      · rw [whiten_im]
        show w.im * σ / σ = w.im
        rw [mul_div_assoc, div_self hσ.ne', mul_one]

theorem norm_whiten_axes (σ ρ x : ℝ) (hρ : -1 < ρ ∧ ρ < 1) :
    ‖whiten σ ρ (x, 0)‖ = ‖whiten σ ρ (0, x)‖ := by
  have hs := (sin_angle_pos hρ).ne'
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, whiten_re, whiten_re, whiten_im, whiten_im]
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  · simp only [zero_mul, add_zero, zero_div, mul_zero, zero_add]
    have h1 := Real.sin_sq_add_cos_sq (angle ρ)
    field_simp
    linear_combination (-x ^ 2) * h1

lemma continuous_whiten (σ ρ : ℝ) : Continuous (whiten σ ρ) := by
  unfold whiten
  fun_prop

lemma whiten_sub (σ ρ : ℝ) (a b : ℝ × ℝ) : whiten σ ρ (a - b) = whiten σ ρ a - whiten σ ρ b := by
  apply Complex.ext
  · simp only [Complex.sub_re, whiten_re, Prod.fst_sub, Prod.snd_sub]; ring
  · simp only [Complex.sub_im, whiten_im, Prod.snd_sub]; ring

lemma whiten_zero (σ ρ : ℝ) : whiten σ ρ 0 = 0 := by
  have := whiten_sub σ ρ 0 0
  simpa using this

/-- The inverse of `whiten`. -/
def unwhiten (σ ρ : ℝ) (w : ℂ) : ℝ × ℝ :=
  (w.re * σ * Real.sin (angle ρ) - w.im * σ * Real.cos (angle ρ), w.im * σ)

lemma unwhiten_whiten {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (z : ℝ × ℝ) :
    unwhiten σ ρ (whiten σ ρ z) = z := by
  have hs := (sin_angle_pos hρ).ne'
  have := hσ.ne'
  unfold unwhiten
  rw [whiten_re, whiten_im]
  refine Prod.ext ?_ ?_
  · show _ = z.1
    field_simp
    ring
  · show z.2 / σ * σ = z.2
    field_simp

lemma measurable_unwhiten (σ ρ : ℝ) : Measurable (unwhiten σ ρ) := by
  unfold unwhiten
  fun_prop

/-! ## Covariances -/

lemma bmCov_nn (s t : ℝ≥0) : bmCov (s : ℝ) t = min (s : ℝ) t := by
  unfold bmCov
  rw [abs_of_nonneg (NNReal.coe_nonneg s), abs_of_nonneg (NNReal.coe_nonneg t)]
  rcases le_total (s : ℝ) t with h | h
  · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring

/-- The coordinates of the plane. -/
def cr (b : Bool) : ℝ × ℝ →L[ℝ] ℝ := bif b then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The correlation of two coordinates. -/
def kc (ρ : ℝ) (b b' : Bool) : ℝ := if b = b' then 1 else ρ

variable {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}

lemma gaussLaw_cr (hg : IsGaussianProcess Z P) (b : Bool) (t : ℝ≥0) :
    HasGaussianLaw (fun ω => cr b (Z t ω)) P := (hg.hasGaussianLaw_eval t).map_fun (cr b)

lemma memLp_cr (hg : IsGaussianProcess Z P) (b : Bool) (t : ℝ≥0) :
    MemLp (fun ω => cr b (Z t ω)) 2 P := (gaussLaw_cr hg b t).memLp_two

lemma mean_cr (hZ : IsPlanarBM σ ρ Z P) (b : Bool) (t : ℝ≥0) : ∫ ω, cr b (Z t ω) ∂P = 0 := by
  cases b
  · exact hZ.mean₂ t
  · exact hZ.mean₁ t

lemma cov_cr (hZ : IsPlanarBM σ ρ Z P) (b b' : Bool) (s t : ℝ≥0) :
    cov[fun ω => cr b (Z s ω), fun ω => cr b' (Z t ω); P] = kc ρ b b' * σ ^ 2 * min (s : ℝ) t := by
  cases b <;> cases b'
  · have := hZ.cov₂₂ s t
    rw [bmCov_nn] at this
    simpa [cr, kc] using this
  · have := hZ.cov₁₂ t s
    rw [bmCov_nn, covariance_comm, min_comm] at this
    simpa [cr, kc] using this
  · have := hZ.cov₁₂ s t
    rw [bmCov_nn] at this
    simpa [cr, kc] using this
  · have := hZ.cov₁₁ s t
    rw [bmCov_nn] at this
    simpa [cr, kc] using this

/-- A criterion for being a correlated planar Brownian motion. -/
lemma isPlanarBM_of_cov (hg : IsGaussianProcess Z P) (hm : ∀ b t, ∫ ω, cr b (Z t ω) ∂P = 0)
    (hc : ∀ b b' s t, cov[fun ω => cr b (Z s ω), fun ω => cr b' (Z t ω); P] =
      kc ρ b b' * σ ^ 2 * min (s : ℝ) t)
    (hcont : ∀ᵐ ω ∂P, Continuous (path Z ω)) : IsPlanarBM σ ρ Z P where
  gauss := hg
  mean₁ t := by simpa [cr] using hm true t
  mean₂ t := by simpa [cr] using hm false t
  cov₁₁ s t := by rw [bmCov_nn]; simpa [cr, kc] using hc true true s t
  cov₂₂ s t := by rw [bmCov_nn]; simpa [cr, kc] using hc false false s t
  cov₁₂ s t := by rw [bmCov_nn]; simpa [cr, kc] using hc true false s t
  cont := hcont

lemma cov_diff (hg : IsGaussianProcess Z P) (b b' : Bool) (a c d e : ℝ≥0) :
    cov[fun ω => cr b (Z a ω) - cr b (Z c ω), fun ω => cr b' (Z d ω) - cr b' (Z e ω); P] =
      cov[fun ω => cr b (Z a ω), fun ω => cr b' (Z d ω); P]
      - cov[fun ω => cr b (Z a ω), fun ω => cr b' (Z e ω); P]
      - (cov[fun ω => cr b (Z c ω), fun ω => cr b' (Z d ω); P]
      - cov[fun ω => cr b (Z c ω), fun ω => cr b' (Z e ω); P]) := by
  have := hg.isProbabilityMeasure
  have h : MemLp (fun ω => cr b' (Z d ω) - cr b' (Z e ω)) 2 P :=
    (memLp_cr hg b' d).sub (memLp_cr hg b' e)
  rw [covariance_fun_sub_left (memLp_cr hg b a) (memLp_cr hg b c) h,
    covariance_fun_sub_right (memLp_cr hg b a) (memLp_cr hg b' d) (memLp_cr hg b' e),
    covariance_fun_sub_right (memLp_cr hg b c) (memLp_cr hg b' d) (memLp_cr hg b' e)]

/-! ## Symmetries -/

theorem isPlanarBM_scale (hZ : IsPlanarBM σ ρ Z P) {c : ℝ≥0} (hc : c ≠ 0) :
    IsPlanarBM σ ρ (fun t ω => (Real.sqrt c)⁻¹ • Z (c * t) ω) P := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast pos_iff_ne_zero.2 hc
  refine isPlanarBM_of_cov ((hZ.gauss.comp_right (fun t => c * t)).smul fun _ => (Real.sqrt c)⁻¹)
    (fun b t => ?_) (fun b b' s t => ?_) ?_
  · simp only [map_smul, smul_eq_mul]
    rw [integral_const_mul, mean_cr hZ, mul_zero]
  · simp only [map_smul, smul_eq_mul]
    rw [covariance_const_mul_left, covariance_const_mul_right, cov_cr hZ, NNReal.coe_mul,
      NNReal.coe_mul, ← mul_min_of_nonneg _ _ hc0.le]
    have h2 : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ * (c : ℝ) = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hc0.le, inv_mul_cancel₀ hc0.ne']
    linear_combination (kc ρ b b' * σ ^ 2 * min (s : ℝ) t) * h2
  · filter_upwards [hZ.cont] with ω h
    show Continuous fun t => (Real.sqrt c)⁻¹ • Z (c * t) ω
    exact (Continuous.comp h (continuous_const.mul continuous_id)).const_smul (Real.sqrt c)⁻¹

theorem isPlanarBM_neg (hZ : IsPlanarBM σ ρ Z P) : IsPlanarBM σ ρ (fun t ω => -(Z t ω)) P := by
  have hg : IsGaussianProcess (fun t ω => -(Z t ω)) P := by
    have := hZ.gauss.smul (fun _ => (-1 : ℝ))
    simpa only [neg_smul, one_smul] using this
  refine isPlanarBM_of_cov hg (fun b t => ?_) (fun b b' s t => ?_) ?_
  · simp only [map_neg]
    rw [integral_neg, mean_cr hZ, neg_zero]
  · simp only [map_neg]
    rw [covariance_fun_neg_left, covariance_fun_neg_right, neg_neg, cov_cr hZ]
  · filter_upwards [hZ.cont] with ω h
    exact h.neg

theorem isPlanarBM_swap (hZ : IsPlanarBM σ ρ Z P) : IsPlanarBM σ ρ (fun t ω => (Z t ω).swap) P := by
  have hg : IsGaussianProcess (fun t ω => (Z t ω).swap) P :=
    hZ.gauss.comp_left fun _ => (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hcr : ∀ (b : Bool) (p : ℝ × ℝ), cr b p.swap = cr (!b) p := fun b p => by cases b <;> rfl
  refine isPlanarBM_of_cov hg (fun b t => ?_) (fun b b' s t => ?_) ?_
  · simp only [hcr]
    exact mean_cr hZ _ _
  · simp only [hcr]
    rw [cov_cr hZ]
    have : kc ρ (!b) (!b') = kc ρ b b' := by cases b <;> cases b' <;> rfl
    rw [this]
  · filter_upwards [hZ.cont] with ω h
    exact h.snd.prodMk h.fst

lemma min_reverse (q u v : ℝ≥0) (huv : u ≤ v) :
    min ((max u q : ℝ≥0) : ℝ) (max v q : ℝ≥0) - min ((max u q : ℝ≥0) : ℝ) (q - min v q : ℝ≥0)
      - (min ((q - min u q : ℝ≥0) : ℝ) (max v q : ℝ≥0)
        - min ((q - min u q : ℝ≥0) : ℝ) (q - min v q : ℝ≥0)) = min (u : ℝ) v := by
  have huv' : (u : ℝ) ≤ v := huv
  have hu : (0 : ℝ) ≤ u := u.2
  have hv : (0 : ℝ) ≤ v := v.2
  rw [NNReal.coe_sub (min_le_right u q), NNReal.coe_sub (min_le_right v q)]
  simp only [NNReal.coe_max, NNReal.coe_min]
  have hq : (0 : ℝ) ≤ q := q.2
  rw [min_eq_left huv']
  rcases le_total (v : ℝ) q with h1 | h1
  · have h2 : (u : ℝ) ≤ q := huv'.trans h1
    rw [max_eq_right h2, max_eq_right h1, min_eq_left h2, min_eq_left h1, min_self,
      min_eq_right (by linarith : (q : ℝ) - v ≤ q), min_eq_left (by linarith : (q : ℝ) - u ≤ q),
      min_eq_right (by linarith : (q : ℝ) - v ≤ q - u)]
    ring
  · rcases le_total (u : ℝ) q with h2 | h2
    · rw [max_eq_right h2, max_eq_left h1, min_eq_left h2, min_eq_right h1, sub_self,
        min_eq_left h1, min_eq_right hq, min_eq_left (by linarith : (q : ℝ) - u ≤ v),
        min_eq_right (by linarith : (0 : ℝ) ≤ q - u)]
      ring
    · rw [max_eq_left h2, max_eq_left h1, min_eq_right h2, min_eq_right h1, sub_self,
        min_eq_left huv', min_eq_right hu, min_eq_left hv, min_self]
      ring

theorem isPlanarBM_reverse (hZ : IsPlanarBM σ ρ Z P) (q : ℝ≥0) :
    IsPlanarBM σ ρ (fun u ω => Z (max u q) ω - Z (q - min u q) ω) P := by
  classical
  have hg : IsGaussianProcess (fun u ω => Z (max u q) ω - Z (q - min u q) ω) P := by
    refine hZ.gauss.of_isGaussianProcess fun u => ?_
    refine ⟨{max u q, q - min u q},
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({max u q, q - min u q} : Finset ℝ≥0) => ℝ × ℝ)
          ⟨max u q, by simp⟩) -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({max u q, q - min u q} : Finset ℝ≥0) => ℝ × ℝ)
          ⟨q - min u q, by simp⟩, fun ω => rfl⟩
  have := hZ.gauss.isProbabilityMeasure
  refine isPlanarBM_of_cov hg (fun b t => ?_) (fun b b' s t => ?_) ?_
  · simp only [map_sub]
    rw [integral_sub ((memLp_cr hZ.gauss b _).integrable one_le_two)
      ((memLp_cr hZ.gauss b _).integrable one_le_two), mean_cr hZ, mean_cr hZ, sub_zero]
  · simp only [map_sub]
    rw [cov_diff hZ.gauss]
    simp only [cov_cr hZ]
    rcases le_total s t with h | h
    · linear_combination (kc ρ b b' * σ ^ 2) * min_reverse q s t h
    · have h' := min_reverse q t s h
      rw [min_comm (s : ℝ)]
      rw [min_comm ((max t q : ℝ≥0) : ℝ), min_comm ((max t q : ℝ≥0) : ℝ),
        min_comm ((q - min t q : ℝ≥0) : ℝ), min_comm ((q - min t q : ℝ≥0) : ℝ)] at h'
      linear_combination (kc ρ b b' * σ ^ 2) * h'
  · filter_upwards [hZ.cont] with ω h
    exact (h.comp (continuous_id.max continuous_const)).sub
      (h.comp (continuous_const.sub (continuous_id.min continuous_const)))

/-! ## A version with all paths continuous, and the augmented filtration -/

lemma isPlanarBM_congr (hZ : IsPlanarBM σ ρ Z P) {Z' : ℝ≥0 → Ω → ℝ × ℝ}
    (h : ∀ᵐ ω ∂P, ∀ t, Z' t ω = Z t ω) : IsPlanarBM σ ρ Z' P := by
  have h' : ∀ b t, (fun ω => cr b (Z' t ω)) =ᵐ[P] fun ω => cr b (Z t ω) := fun b t =>
    h.mono fun ω hω => by simp only [hω t]
  refine isPlanarBM_of_cov (hZ.gauss.congr fun t => h.mono fun ω hω => (hω t).symm)
    (fun b t => ?_) (fun b b' s t => ?_) ?_
  · rw [integral_congr_ae (h' b t), mean_cr hZ]
  · rw [← cov_cr hZ b b' s t]
    unfold covariance
    refine integral_congr_ae ?_
    filter_upwards [h' b s, h' b' t] with ω h1 h2
    rw [h1, h2, integral_congr_ae (h' b s), integral_congr_ae (h' b' t)]
  · filter_upwards [h, hZ.cont] with ω h1 h2
    have e : path Z' ω = path Z ω := funext h1
    rw [e]; exact h2

lemma ae_eval_zero (hZ : IsPlanarBM σ ρ Z P) : ∀ᵐ ω ∂P, Z 0 ω = 0 := by
  have := hZ.gauss.isProbabilityMeasure
  have h : ∀ b, ∀ᵐ ω ∂P, cr b (Z 0 ω) = 0 := by
    intro b
    have hv : Var[fun ω => cr b (Z 0 ω); P] = 0 := by
      rw [← covariance_self (memLp_cr hZ.gauss b 0).aemeasurable, cov_cr hZ]
      simp
    have := (ae_eq_integral_of_variance_eq_zero (memLp_cr hZ.gauss b 0) hv)
    simpa only [mean_cr hZ] using this
  filter_upwards [h true, h false] with ω h1 h2
  exact Prod.ext h1 h2

/-- A version of `Z`, measurable, with every path continuous and started at `0`. -/
lemma exists_cont_version (hZ : IsPlanarBM σ ρ Z P) :
    ∃ Z' : ℝ≥0 → Ω → ℝ × ℝ, (∀ t, Measurable (Z' t)) ∧ (∀ ω, Continuous fun t => Z' t ω) ∧
      (∀ ω, Z' 0 ω = 0) ∧ ∀ᵐ ω ∂P, ∀ t, Z' t ω = Z t ω := by
  classical
  have ham : ∀ t, AEMeasurable (Z t) P := hZ.gauss.aemeasurable
  set d : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 with hd
  set Y : ℕ → Ω → ℝ × ℝ := fun n => (ham (d n)).mk _ with hY
  have hgood : ∀ᵐ ω ∂P, Continuous (path Z ω) ∧ Z 0 ω = 0 ∧ ∀ n, Z (d n) ω = Y n ω := by
    refine hZ.cont.and ((ae_eval_zero hZ).and (ae_all_iff.2 fun n => ?_))
    exact (ham (d n)).ae_eq_mk
  set N : Set Ω := toMeasurable P {ω | ¬(Continuous (path Z ω) ∧ Z 0 ω = 0 ∧ ∀ n, Z (d n) ω = Y n ω)}
    with hN
  have hN0 : P N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hgood
  have hNg : ∀ ω, ω ∉ N → Continuous (path Z ω) ∧ Z 0 ω = 0 ∧ ∀ n, Z (d n) ω = Y n ω := by
    intro ω hω
    by_contra hc
    exact hω (subset_toMeasurable _ _ hc)
  set Z' : ℝ≥0 → Ω → ℝ × ℝ := fun t ω => if ω ∈ N then 0 else Z t ω with hZ'
  refine ⟨Z', fun t => ?_, fun ω => ?_, fun ω => ?_, ?_⟩
  · have hmem : t ∈ closure (range d) := by
      rw [(TopologicalSpace.denseRange_denseSeq ℝ≥0).closure_range]; exact mem_univ t
    obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 hmem
    choose n hn using hx
    refine measurable_of_tendsto_metrizable
      (f := fun k ω => if ω ∈ N then 0 else Y (n k) ω) (fun k => ?_) (tendsto_pi_nhds.2 fun ω => ?_)
    · exact Measurable.ite (measurableSet_toMeasurable _ _) measurable_const
        (ham (d (n k))).measurable_mk
    · by_cases hω : ω ∈ N
      · simp only [hZ', ite_eq_left hω]; exact tendsto_const_nhds
      · obtain ⟨hc, -, he⟩ := hNg ω hω
        simp only [hZ', ite_eq_right hω]
        have : (fun k => Y (n k) ω) = fun k => path Z ω (x k) := by
          funext k
          rw [← he (n k), hn k]
          rfl
        rw [this]
        exact (hc.tendsto t).comp hlim
  · by_cases hω : ω ∈ N
    · simp only [hZ', ite_eq_left hω]; exact continuous_const
    · simp only [hZ', ite_eq_right hω]; exact (hNg ω hω).1
  · by_cases hω : ω ∈ N
    · simp only [hZ', ite_eq_left hω]
    · simp only [hZ', ite_eq_right hω]; exact (hNg ω hω).2.1
  · have : ∀ᵐ ω ∂P, ω ∉ N := by
      rw [ae_iff]; simpa using hN0
    filter_upwards [this] with ω hω t
    simp only [hZ', ite_eq_right hω]

/-- The past and the future increments are independent. -/
lemma indep_past_future (hZ : IsPlanarBM σ ρ Z P) (hm : ∀ t, Measurable (Z t)) (t : ℝ≥0) :
    Indep (⨆ s ≤ t, MeasurableSpace.comap (Z s) inferInstance)
      (MeasurableSpace.comap (incPath Z t) MeasurableSpace.pi) P := by
  classical
  have := hZ.gauss.isProbabilityMeasure
  set X : {s // s ≤ t} × Bool → Ω → ℝ := fun p ω => cr p.2 (Z p.1.1 ω) with hX
  set Y : ℝ≥0 × Bool → Ω → ℝ := fun p ω => cr p.2 (Z (t + p.1) ω) - cr p.2 (Z t ω) with hY
  have hXm : ∀ p, Measurable (X p) := fun p => (cr p.2).continuous.measurable.comp (hm _)
  have hYm : ∀ p, Measurable (Y p) := fun p =>
    ((cr p.2).continuous.measurable.comp (hm _)).sub ((cr p.2).continuous.measurable.comp (hm _))
  have hjoint : IsGaussianProcess (Sum.elim X Y) P := by
    refine hZ.gauss.of_isGaussianProcess fun p => ?_
    rcases p with ⟨s, b⟩ | ⟨u, b⟩
    · refine ⟨{s.1}, (cr b).comp (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : ({s.1} : Finset ℝ≥0) => ℝ × ℝ) ⟨s.1, by simp⟩), fun ω => rfl⟩
    · refine ⟨{t + u, t}, (cr b).comp (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : ({t + u, t} : Finset ℝ≥0) => ℝ × ℝ) ⟨t + u, by simp⟩) -
        (cr b).comp (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : ({t + u, t} : Finset ℝ≥0) => ℝ × ℝ) ⟨t, by simp⟩), fun ω => rfl⟩
  have hcov : ∀ p q, cov[X p, Y q; P] = 0 := by
    rintro ⟨⟨s, hs⟩, b⟩ ⟨u, b'⟩
    simp only [hX, hY]
    rw [covariance_fun_sub_right (memLp_cr hZ.gauss _ _) (memLp_cr hZ.gauss _ _)
      (memLp_cr hZ.gauss _ _), cov_cr hZ, cov_cr hZ,
      min_eq_left (NNReal.coe_le_coe.2 (hs.trans le_self_add)),
      min_eq_left (NNReal.coe_le_coe.2 hs), sub_self]
  have hind := hjoint.indepFun_of_covariance_eq_zero (fun p => (hXm p).aemeasurable)
    (fun p => (hYm p).aemeasurable) hcov
  rw [IndepFun_iff_Indep] at hind
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hind ?_) ?_
  · have e : incPath Z t = (fun (y : ℝ≥0 × Bool → ℝ) u => (y (u, true), y (u, false))) ∘
        fun ω q => Y q ω := by
      funext ω u
      rfl
    rw [e, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono (Measurable.comap_le ?_)
    exact Measurable.of_eval fun u => (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  · refine iSup₂_le fun s hs => ?_
    have e : Z s = (fun x : {s // s ≤ t} × Bool → ℝ => (x (⟨s, hs⟩, true), x (⟨s, hs⟩, false))) ∘
        fun ω p => X p ω := by
      funext ω
      rfl
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (Measurable.comap_le ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))

/-- The augmented filtration of a measurable planar Brownian motion. -/
lemma exists_filt (hZ : IsPlanarBM σ ρ Z P) (hm : ∀ t, Measurable (Z t)) :
    ∃ 𝓖 : Filtration ℝ≥0 mΩ, IsIncrFilt 𝓖 Z P := by
  set nat : ℝ≥0 → MeasurableSpace Ω := fun t => ⨆ s ≤ t, MeasurableSpace.comap (Z s) inferInstance
    with hnat
  have hle : ∀ t, nat t ≤ mΩ := fun t => iSup₂_le fun s _ => (hm s).comap_le
  refine ⟨⟨fun t => augm P (nat t), fun s t hst => augm_mono ?_, fun t => augm_le⟩,
    ⟨fun t => ?_, fun t => ?_, fun A hA h0 => augm_null hA h0⟩⟩
  · exact iSup₂_le fun r hr => le_iSup₂_of_le r (hr.trans hst) le_rfl
  · refine Measurable.of_comap_le (le_trans ?_ (le_augm (hle t)))
    exact le_iSup₂_of_le t le_rfl le_rfl
  · exact indep_augm (indep_past_future hZ hm t)

theorem exists_isIncrFilt {σ ρ : ℝ} (_hσ : 0 < σ) (_hρ : -1 < ρ ∧ ρ < 1) {Z : ℝ≥0 → Ω → ℝ × ℝ}
    (hZ : IsPlanarBM σ ρ Z P) :
    ∃ (Z' : ℝ≥0 → Ω → ℝ × ℝ) (𝓖 : Filtration ℝ≥0 mΩ), IsPlanarBM σ ρ Z' P ∧ IsIncrFilt 𝓖 Z' P ∧
      ∀ᵐ ω ∂P, ∀ t, Z' t ω = Z t ω := by
  obtain ⟨Z', hm, -, -, hae⟩ := exists_cont_version hZ
  have h' := isPlanarBM_congr hZ hae
  obtain ⟨𝓖, h𝓖⟩ := exists_filt h' hm
  exact ⟨Z', 𝓖, h', h𝓖, hae⟩

end MoT.Pf.S02_C0
