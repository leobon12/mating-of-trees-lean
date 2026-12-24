import MoT.Pf.S23_P5ae
import MoT.Pf.S23_P5ab

/-!
# Pairing the gradient of a harmonic function with a square-integrable vector field
-/

namespace MoT.Pf.S23_P5a

open MeasureTheory Filter Topology Metric Set InnerProductSpace
open scoped Real Convolution

/-- The field smoothed by the radial weight. -/
noncomputable def sm (v : ℂ → ℝ) (x : ℂ) : ℝ := ∫ t, v t * eta (x - t)

/-- Square integrable and zero outside the disk of radius five. -/
def Disk5 (v : ℂ → ℝ) : Prop := MemLp v 2 volume ∧ ∀ x, 5 ≤ ‖x‖ → v x = 0

variable {v : ℂ → ℝ}

lemma Disk5.integrable (hv : Disk5 v) : Integrable v := by
  have : v = (ball (0 : ℂ) 5).indicator v := by
    funext x
    by_cases hx : x ∈ ball (0 : ℂ) 5
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hv.2 x (by simpa using hx)]
  rw [this, integrable_indicator_iff measurableSet_ball]
  have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) 5)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact (hv.1.restrict _).integrable one_le_two

lemma sm_eq_conv (v : ℂ → ℝ) : sm v = v ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] eta := rfl

lemma contDiff_sm (hv : Disk5 v) : ContDiff ℝ (⊤ : ℕ∞) (sm v) := by
  rw [sm_eq_conv]
  exact hasCompactSupport_eta.contDiff_convolution_right _ hv.integrable.locallyIntegrable
    contDiff_eta

lemma sm_eq_zero (hv : Disk5 v) {x : ℂ} (hx : 11 / 2 ≤ ‖x‖) : sm v x = 0 := by
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
  show v t * eta (x - t) = 0
  by_cases ht : 5 ≤ ‖t‖
  · rw [hv.2 t ht, zero_mul]
  · have := norm_sub_norm_le x t
    rw [eta_eq_zero (by linarith [not_le.1 ht]), mul_zero]

lemma hasCompactSupport_sm (hv : Disk5 v) : HasCompactSupport (sm v) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (11 / 2)) fun x hx => by
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact sm_eq_zero hv hx.le

lemma tsupport_sm (hv : Disk5 v) : tsupport (sm v) ⊆ closedBall 0 (11 / 2) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  by_contra h
  rw [mem_closedBall_zero_iff, not_le] at h
  exact hx (sm_eq_zero hv h.le)

lemma integral_eta_sub (x : ℂ) : ∫ t, eta (x - t) = 1 := by
  rw [integral_sub_left_eq_self eta volume x, integral_eta]

lemma integral_sm_sq_le (hv : Disk5 v) : ∫ x, sm v x ^ 2 ≤ ∫ t, v t ^ 2 := by
  have v2 : Integrable fun t => v t ^ 2 := hv.1.integrable_sq
  have prod : Integrable (fun p : ℂ × ℂ => v p.2 ^ 2 * eta (p.1 - p.2)) (volume.prod volume) :=
    v2.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) integrable_eta
  have le : ∀ x, sm v x ^ 2 ≤ ∫ t, v t ^ 2 * eta (x - t) := by
    intro x
    have e1 : Integrable fun t => eta (x - t) := integrable_eta.comp_sub_left x
    obtain ⟨M, hM⟩ := contDiff_eta.continuous.bounded_above_of_compact_support
      hasCompactSupport_eta
    have mk : ∀ f : ℂ → ℝ, Integrable f → Integrable fun t => f t * eta (x - t) := fun f hf =>
      hf.mul_bdd (c := M) (contDiff_eta.continuous.comp (continuous_const.sub
        continuous_id)).aestronglyMeasurable (Eventually.of_forall fun t => hM _)
    have i1 := mk v hv.integrable
    have i2 := mk _ v2
    set a := sm v x with ha
    have nn : 0 ≤ ∫ t, (v t - a) ^ 2 * eta (x - t) :=
      integral_nonneg fun t => mul_nonneg (sq_nonneg _) (eta_nonneg _)
    have ex : ∫ t, (v t - a) ^ 2 * eta (x - t) =
        (∫ t, v t ^ 2 * eta (x - t)) - 2 * a * (∫ t, v t * eta (x - t)) +
          a ^ 2 * ∫ t, eta (x - t) := by
      have e : (fun t => (v t - a) ^ 2 * eta (x - t)) = fun t =>
          (v t ^ 2 * eta (x - t) - 2 * a * (v t * eta (x - t))) + a ^ 2 * eta (x - t) := by
        funext t; ring
      have j1 : Integrable fun t => 2 * a * (v t * eta (x - t)) := i1.const_mul _
      have j2 : Integrable fun t => v t ^ 2 * eta (x - t) - 2 * a * (v t * eta (x - t)) :=
        i2.sub j1
      have j3 : Integrable fun t => a ^ 2 * eta (x - t) := e1.const_mul _
      rw [e, integral_add j2 j3, integral_sub i2 j1, integral_const_mul, integral_const_mul]
    have : ∫ t, v t * eta (x - t) = a := rfl
    rw [ex, this, integral_eta_sub] at nn
    nlinarith
  have outer : Integrable fun x => ∫ t, v t ^ 2 * eta (x - t) := prod.integral_prod_left
  have sm2 : Integrable fun x => sm v x ^ 2 := by
    have c : HasCompactSupport fun x => sm v x ^ 2 :=
      (hasCompactSupport_sm hv).comp_left (g := fun t => t ^ 2) (by simp)
    exact ((contDiff_sm hv).continuous.pow 2).integrable_of_hasCompactSupport c
  refine (integral_mono sm2 outer le).trans (le_of_eq ?_)
  rw [integral_integral_swap prod]
  have : ∀ t : ℂ, ∫ x, v t ^ 2 * eta (x - t) = v t ^ 2 := by
    intro t
    rw [integral_const_mul, integral_sub_right_eq_self eta t, integral_eta, mul_one]
  simp_rw [this]

/-! ## Integration by parts for a harmonic function on the disk of radius six -/

variable {g : ℂ → ℝ} (hg : HarmonicOnNhd g (ball (0 : ℂ) 6))

include hg in
lemma harmonicOnNhd_closedBall {w : ℂ} {r : ℝ} (h : ‖w‖ + r < 6) :
    HarmonicOnNhd g (closedBall w r) := fun z hz => by
  refine hg z ?_
  rw [mem_closedBall, dist_eq_norm] at hz
  rw [mem_ball_zero_iff]
  have := norm_le_norm_add_norm_sub' z w
  linarith

include hg in
/-- A smooth function on the plane equal to `g` on a neighbourhood of the disk of radius `11/2`. -/
lemma exists_global : ∃ f : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
    ∀ x ∈ ball (0 : ℂ) (23 / 4), f =ᶠ[𝓝 x] g := by
  let χ : ContDiffBump (0 : ℂ) := ⟨23 / 4, 47 / 8, by norm_num, by norm_num⟩
  refine ⟨fun x => χ x * g x, ?_, fun x hx => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport χ
    · rw [χ.tsupport_eq] at hx
      have : x ∈ ball (0 : ℂ) 6 := closedBall_subset_ball (by norm_num [χ]) hx
      have a : AnalyticAt ℝ g x := HarmonicAt.analyticAt (hg x this)
      exact χ.contDiffAt.mul a.contDiffAt
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy]
  · filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]

include hg in
/-- Integration by parts against a test function supported in the disk of radius `11/2`. -/
lemma integral_dir_mul {G : ℂ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGs : tsupport G ⊆ closedBall 0 (11 / 2)) (v : ℂ) :
    ∫ x, dir g v x * G x = -∫ x, g x * fderiv ℝ G x v := by
  obtain ⟨f, hf, e⟩ := exists_global hg
  have sub : closedBall (0 : ℂ) (11 / 2) ⊆ ball 0 (23 / 4) := closedBall_subset_ball (by norm_num)
  have h1 : (fun x => dir g v x * G x) = fun x => fderiv ℝ f x v * G x := by
    funext x
    by_cases hx : x ∈ tsupport G
    · rw [dir, (e x (sub (hGs hx))).fderiv_eq]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
  have h2 : (fun x => g x * fderiv ℝ G x v) = fun x => f x * fderiv ℝ G x v := by
    funext x
    by_cases hx : x ∈ tsupport G
    · rw [(e x (sub (hGs hx))).eq_of_nhds]
    · rw [fderiv_of_notMem_tsupport ℝ hx]; simp
  rw [h1, h2, integral_mul_dir hf hG hGc v, neg_neg]

/-! ## The pairing identities -/

include hg in
lemma continuousOn_dir {e : ℂ} (he : e = 1 ∨ e = Complex.I) :
    ContinuousOn (dir g e) (ball (0 : ℂ) 6) := fun x hx =>
  (harmonicOnNhd_dir hg he x hx).1.continuousAt.continuousWithinAt

include hg in
lemma integrable_mul_harmonic {h : ℂ → ℝ} (hc : Continuous h)
    (hs : tsupport h ⊆ closedBall 0 (11 / 2)) : Integrable fun x => g x * h x := by
  have sub : closedBall (0 : ℂ) (11 / 2) ⊆ ball 0 6 := closedBall_subset_ball (by norm_num)
  have gc : ContinuousOn g (closedBall (0 : ℂ) (11 / 2)) := fun x hx =>
    (hg x (sub hx)).1.continuousAt.continuousWithinAt
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := closedBall (0 : ℂ) (11 / 2))
    ((gc.mul hc.continuousOn).integrableOn_compact (isCompact_closedBall _ _)) fun x hx => ?_
  rw [image_eq_zero_of_notMem_tsupport fun h' => hx (hs h'), mul_zero]

include hg in
lemma mean_dir {e : ℂ} (he : e = 1 ∨ e = Complex.I) {w : ℂ} (hw : ‖w‖ < 5) :
    ∫ x, dir g e x * eta (x - w) = dir g e w := by
  have h := mean_eta (w := w) (harmonicOnNhd_closedBall (harmonicOnNhd_dir hg he)
    (r := 1 / 2) (by linarith))
  rw [← h, ← integral_add_left_eq_self (fun x => dir g e x * eta (x - w)) w]
  simp_rw [add_sub_cancel_left]

include hg in
/-- Pairing one derivative of `g` with a field on the disk of radius five. -/
lemma pair_dir {e : ℂ} (he : e = 1 ∨ e = Complex.I) (hv : Disk5 v) :
    Integrable (fun w => dir g e w * v w) ∧
      ∫ w, dir g e w * v w = -∫ x, g x * fderiv ℝ (sm v) x e := by
  set K := closedBall (0 : ℂ) (11 / 2) with hK
  have sub : K ⊆ ball 0 6 := closedBall_subset_ball (by norm_num)
  have cK : ContinuousOn (dir g e) K := (continuousOn_dir hg he).mono sub
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (11 / 2)).exists_bound_of_continuousOn cK
  set k := K.indicator (dir g e) with hk
  have km : AEStronglyMeasurable k volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_closedBall).2
      (cK.aestronglyMeasurable measurableSet_closedBall)
  have kb : ∀ x, ‖k x‖ ≤ max M 0 := by
    intro x
    by_cases hx : x ∈ K
    · rw [hk, indicator_of_mem hx]; exact (hM x hx).trans (le_max_left _ _)
    · rw [hk, indicator_of_notMem hx, norm_zero]; exact le_max_right _ _
  have kw : (fun w => dir g e w * v w) = fun w => k w * v w := by
    funext w
    by_cases hw : ‖w‖ < 5
    · rw [hk, indicator_of_mem (by rw [hK, mem_closedBall_zero_iff]; linarith)]
    · rw [hv.2 w (not_lt.1 hw), mul_zero, mul_zero]
  refine ⟨by rw [kw]; exact hv.integrable.bdd_mul (c := max M 0) km (Eventually.of_forall kb), ?_⟩
  have prod : Integrable (fun p : ℂ × ℂ => v p.2 * eta (p.1 - p.2)) (volume.prod volume) :=
    hv.integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) integrable_eta
  have prodk : Integrable (fun p : ℂ × ℂ => k p.1 * (v p.2 * eta (p.1 - p.2)))
      (volume.prod volume) :=
    prod.bdd_mul (c := max M 0) km.comp_fst (Eventually.of_forall fun p => kb _)
  have step1 : ∀ w, dir g e w * v w = ∫ x, k x * (v w * eta (x - w)) := by
    intro w
    by_cases hw : ‖w‖ < 5
    · have : (fun x => k x * (v w * eta (x - w))) = fun x => v w * (dir g e x * eta (x - w)) := by
        funext x
        by_cases hx : x ∈ K
        · rw [hk, indicator_of_mem hx]; ring
        · have : eta (x - w) = 0 := eta_eq_zero (by
            rw [hK, mem_closedBall_zero_iff, not_le] at hx
            have := norm_sub_norm_le x w
            linarith)
          simp [this]
      rw [this, integral_const_mul, mean_dir hg he hw, mul_comm]
    · simp [hv.2 w (not_lt.1 hw)]
  have step2 : ∀ x, ∫ w, k x * (v w * eta (x - w)) = dir g e x * sm v x := by
    intro x
    rw [integral_const_mul]
    show k x * sm v x = dir g e x * sm v x
    by_cases hx : x ∈ K
    · rw [hk, indicator_of_mem hx]
    · rw [sm_eq_zero hv (by rw [hK, mem_closedBall_zero_iff, not_le] at hx; exact hx.le),
        mul_zero, mul_zero]
  simp_rw [step1]
  rw [← integral_integral_swap (f := fun x w => k x * (v w * eta (x - w))) prodk]
  simp_rw [step2]
  exact integral_dir_mul hg (contDiff_sm hv) (hasCompactSupport_sm hv) (tsupport_sm hv) e

include hg in
/-- The pairing of the gradient with a square-integrable field. -/
lemma pair_grad {v₁ v₂ : ℂ → ℝ} (h1 : Disk5 v₁) (h2 : Disk5 v₂) :
    ∫ w, (dir g 1 w * v₁ w + dir g Complex.I w * v₂ w) =
      ∫ x, g x * negDiv (sm v₁) (sm v₂) x := by
  have a := pair_dir hg (.inl rfl) h1
  have b := pair_dir hg (.inr rfl) h2
  rw [integral_add a.1 b.1, a.2, b.2]
  have i : ∀ (u : ℂ → ℝ), Disk5 u → ∀ e : ℂ, Integrable fun x => g x * fderiv ℝ (sm u) x e :=
    fun u hu e => integrable_mul_harmonic hg
      (contDiff_dir (contDiff_sm hu) e).continuous
      ((tsupport_fderiv_apply_subset ℝ e).trans (tsupport_sm hu))
  have j : (fun x => g x * negDiv (sm v₁) (sm v₂) x) = fun x =>
      -(g x * fderiv ℝ (sm v₁) x 1 + g x * fderiv ℝ (sm v₂) x Complex.I) := by
    funext x; simp only [negDiv]; ring
  rw [j, integral_neg, integral_add (i v₁ h1 1) (i v₂ h2 _)]
  ring

include hg in
/-- One derivative of `g` at a point, as a pairing with the field itself. -/
lemma dir_eq_pair {e : ℂ} (he : e = 1 ∨ e = Complex.I) {w : ℂ} (hw : ‖w‖ < 5) :
    dir g e w = -∫ x, g x * fderiv ℝ (fun y => eta (y - w)) x e := by
  have c : ContDiff ℝ (⊤ : ℕ∞) fun y => eta (y - w) :=
    contDiff_eta.comp (contDiff_id.sub contDiff_const)
  have z : ∀ y, 11 / 2 < ‖y‖ → eta (y - w) = 0 := fun y hy => eta_eq_zero (by
    have := norm_sub_norm_le y w
    linarith)
  have s : HasCompactSupport fun y => eta (y - w) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (11 / 2)) fun y hy => z y (by
      rwa [mem_closedBall_zero_iff, not_le] at hy)
  have t : tsupport (fun y => eta (y - w)) ⊆ closedBall 0 (11 / 2) := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    by_contra h
    rw [mem_closedBall_zero_iff, not_le] at h
    exact hy (z y h)
  rw [← mean_dir hg he hw, integral_dir_mul hg c s t e]

include hg in
/-- The mean value property at the scale fitting the point. -/
lemma mean_scaled {w : ℂ} (hw : ‖w‖ < 6) :
    ∫ y, g y * (eta ((y - w) / (((6 - ‖w‖) / 2 : ℝ) : ℂ)) / ((6 - ‖w‖) / 2) ^ 2) = g w := by
  set ρ := (6 - ‖w‖) / 2 with hρ
  have ρ0 : 0 < ρ := by rw [hρ]; linarith
  have hh : HarmonicOnNhd (fun z => g (w + (ρ : ℂ) * z)) (closedBall 0 (1 / 2)) := by
    intro z hz
    refine harmonicAt_affine w (ρ : ℂ) ?_
    have : w + (ρ : ℂ) * z ∈ ball (0 : ℂ) 6 := by
      rw [mem_closedBall_zero_iff] at hz
      rw [mem_ball_zero_iff]
      have h1 : ‖(ρ : ℂ) * z‖ ≤ ρ * (1 / 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ρ0]
        exact mul_le_mul_of_nonneg_left hz ρ0.le
      have h2 := norm_add_le w ((ρ : ℂ) * z)
      rw [hρ] at h1 h2 ⊢
      linarith
    filter_upwards [isOpen_ball.mem_nhds this] with y hy using hg y hy
  have m := mean_eta hh
  simp only [zero_add, mul_zero, add_zero] at m
  set F : ℂ → ℝ := fun y => g y * (eta ((y - w) / (ρ : ℂ)) / ρ ^ 2) with hF
  have scale : ∫ z, F (w + (ρ : ℂ) * z) = (ρ ^ 2)⁻¹ * ∫ y, F y := by
    have a := Measure.integral_comp_smul_of_nonneg volume (fun z => F (w + z)) ρ (hR := ρ0.le)
    rw [Complex.finrank_real_complex, integral_add_left_eq_self F w] at a
    simpa only [Complex.real_smul, smul_eq_mul] using a
  have val : (fun z => F (w + (ρ : ℂ) * z)) = fun z => (ρ ^ 2)⁻¹ * (g (w + (ρ : ℂ) * z) * eta z) := by
    funext z
    have : (w + (ρ : ℂ) * z - w) / (ρ : ℂ) = z := by
      have : (ρ : ℂ) ≠ 0 := by exact_mod_cast ρ0.ne'
      field_simp
      ring
    simp only [hF, this]
    ring
  rw [val, integral_const_mul, m] at scale
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 ρ0.ne')) scale).symm

end MoT.Pf.S23_P5a
