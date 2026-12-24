import MoT.S22G8C

/-!
# 22.G8, part E: change of variable `z = F ω`, and bounds of the moved pairings
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped Real

namespace MoT.S22G8
open Sec22

variable {f F : ℂ → ℂ} {ρ t₀ C T : ℝ} {ϕ : ℝ → ℝ}

/-- The horizontal range and the rectangle in which the moved test lives. -/
def rng (ρ C T : ℝ) : Set ℝ := Ioi ρ ∩ Icc (T - C) (T + 1 + C)
def box (ρ C T : ℝ) : Set ℂ := rng ρ C T ×ℂ Ioo 0 π

theorem measurableSet_rng : MeasurableSet (rng ρ C T) := measurableSet_Ioi.inter measurableSet_Icc
theorem measurableSet_box : MeasurableSet (box ρ C T) :=
  (measurableSet_rng.preimage Complex.measurable_re).inter (measurableSet_Ioo.preimage Complex.measurable_im)

theorem volume_rng (C : ℝ) : volume (rng ρ C T) ≤ ENNReal.ofReal (1 + 2 * C) := by
  refine (measure_mono inter_subset_right).trans ?_
  rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)

theorem box_eq : box ρ C T = Complex.measurableEquivRealProd ⁻¹' (rng ρ C T ×ˢ Ioo 0 π) := rfl

theorem volume_box : volume (box ρ C T) < ⊤ := by
  rw [box_eq, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top ((volume_rng C).trans_lt ENNReal.ofReal_lt_top) (by simp)

theorem bump_zero (hϕ : IsBump ϕ) {x : ℝ} (h : ϕ x ≠ 0) : x ∈ Ioo (0 : ℝ) 1 := hϕ.supp (subset_tsupport _ h)

theorem injOn_box (h : Back f F ρ t₀ C) : InjOn F (box ρ C T) := fun x hx y hy hxy => by
  have h1 : Complex.exp x = Complex.exp y := by rw [← h.inv x hx.1.1 hx.2, ← h.inv y hy.1.1 hy.2, hxy]
  exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [hx.2.1, Real.pi_pos]) hx.2.2.le (by linarith [hy.2.1, Real.pi_pos]) hy.2.2.le h1

/-- **Change of variable** `z = F ω`. -/
theorem change (h : Back f F ρ t₀ C) (hϕ : IsBump ϕ) (hT : t₀ ≤ T) (K : ℂ → ℝ) (c : ℝ → ℝ) :
    ∫ z in {z : ℂ | z.im ∈ Ioo 0 π}, K z * (ϕ (z.re - T) * c z.im / π) = ∫ ω in box ρ C T, K (F ω) * moved ϕ T c F ω := by
  have hsub : F '' box ρ C T ⊆ {z : ℂ | z.im ∈ Ioo 0 π} := by
    rintro _ ⟨ω, hω, rfl⟩; exact h.maps ω hω.1.1 hω.2
  have hdiff : ∀ ω ∈ box ρ C T, DifferentiableAt ℂ F ω := fun ω hω => h.dF.differentiableAt ((open_right ρ).mem_nhds hω.1.1)
  have hS : MeasurableSet {z : ℂ | z.im ∈ Ioo 0 π} := measurableSet_Ioo.preimage Complex.measurable_im
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hsub, integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_box
    (fun ω hω => ((hdiff ω hω).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt) (injOn_box h)]
  · refine setIntegral_congr_fun measurableSet_box fun ω hω => ?_
    simp only [smul_eq_mul]
    rw [QuantumZipper.abs_det_fderiv_eq_normSq (hdiff ω hω), ← Complex.normSq_eq_norm_sq]
    unfold moved; ring
  · rintro z ⟨hz, hz'⟩
    by_contra hne
    have h0 : ϕ (z.re - T) ≠ 0 := fun h0 => hne (by rw [h0, zero_mul, zero_div, mul_zero])
    have h1 := bump_zero hϕ h0
    obtain ⟨ω, h2, h3, rfl⟩ := h.back z (by linarith [h1.1]) hz
    have h4 := abs_le.1 (h.re ω h2)
    exact hz' ⟨ω, ⟨⟨h2, by linarith [h1.1, h4.2], by linarith [h1.2, h4.1]⟩, h3⟩, rfl⟩

theorem deriv_mem (h : Back f F ρ t₀ C) {ω : ℂ} (hω : ρ < ω.re) : 1 / 2 ≤ ‖deriv F ω‖ ∧ ‖deriv F ω‖ ≤ 3 / 2 := by
  have h1 := h.near ω hω
  have h2 := norm_le_norm_add_norm_sub' (deriv F ω) 1
  have h3 := norm_sub_norm_le (1 : ℂ) (deriv F ω)
  rw [norm_sub_rev] at h3
  rw [norm_one] at h2 h3
  exact ⟨by linarith, by linarith⟩

theorem moved_nonneg (hϕ : IsBump ϕ) {c : ℝ → ℝ} (hc : ∀ y, 0 ≤ c y) (ω : ℂ) : 0 ≤ moved ϕ T c F ω :=
  mul_nonneg (div_nonneg (mul_nonneg (hϕ.nonneg _) (hc _)) Real.pi_pos.le) (Complex.normSq_nonneg _)

theorem moved_le (h : Back f F ρ t₀ C) (hϕ : IsBump ϕ) {M : ℝ} (hM : 0 ≤ M) (h0 : ∀ x, |ϕ x| ≤ M) {c : ℝ → ℝ} (hc : ∀ y, 0 ≤ c y ∧ c y ≤ 1)
    {ω : ℂ} (hω : ρ < ω.re) : |moved ϕ T c F ω| ≤ M := by
  rw [abs_of_nonneg (moved_nonneg hϕ (fun y => (hc y).1) ω)]
  unfold moved
  have h1 := (le_abs_self _).trans (h0 ((F ω).re - T))
  have h2 : Complex.normSq (deriv F ω) ≤ 9 / 4 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [(deriv_mem h hω).2, norm_nonneg (deriv F ω)]
  have h3 : ϕ ((F ω).re - T) * c (F ω).im / π ≤ M / 3 := by
    refine div_le_div₀ hM ?_ (by norm_num) Real.pi_gt_three.le
    calc _ ≤ M * 1 := mul_le_mul h1 (hc _).2 (hc _).1 hM
      _ = M := mul_one M
  calc _ ≤ M / 3 * (9 / 4) := mul_le_mul h3 h2 (Complex.normSq_nonneg _) (by positivity)
    _ ≤ M := by linarith

theorem cont_moved (h : Back f F ρ t₀ C) (hϕ : IsBump ϕ) {c : ℝ → ℝ} (hc : Continuous c) : ContinuousOn (moved ϕ T c F) (box ρ C T) := by
  have h1 : ContinuousOn F (box ρ C T) := h.dF.continuousOn.mono fun ω hω => hω.1.1
  have h2 : ContinuousOn (deriv F) (box ρ C T) := h.dF'.continuousOn.mono fun ω hω => hω.1.1
  exact (((hϕ.smooth.continuous.comp_continuousOn ((Complex.continuous_re.comp_continuousOn h1).sub continuousOn_const)).mul
    (hc.comp_continuousOn (Complex.continuous_im.comp_continuousOn h1))).div_const _).mul (Complex.continuous_normSq.comp_continuousOn h2)

/-- A bounded continuous function on the box is integrable. -/
theorem int_box {g : ℂ → ℝ} (hg : ContinuousOn g (box ρ C T)) {B : ℝ} (hB : ∀ ω ∈ box ρ C T, |g ω| ≤ B) :
    IntegrableOn g (box ρ C T) := by
  haveI : IsFiniteMeasure (volume.restrict (box ρ C T)) := ⟨by rw [Measure.restrict_apply_univ]; exact volume_box⟩
  exact Integrable.of_bound (hg.aestronglyMeasurable measurableSet_box) B ((ae_restrict_iff' measurableSet_box).2 (ae_of_all _ hB))

/-- The mode integral with the cutoff `c`. -/
def modeInt (a : ℝ → ℝ) (m : ℕ) (ρ C : ℝ) (ϕ : ℝ → ℝ) (T : ℝ) (c : ℝ → ℝ) (F : ℂ → ℂ) : ℝ :=
  ∫ ω in box ρ C T, a ω.re * Real.cos (((m : ℝ) + 1) * ω.im) * moved ϕ T c F ω

theorem mode_cont (h : Back f F ρ t₀ C) (hϕ : IsBump ϕ) {a : ℝ → ℝ} (ha : Continuous a) (m : ℕ) {c : ℝ → ℝ} (hc : Continuous c) :
    ContinuousOn (fun ω : ℂ => a ω.re * Real.cos (((m : ℝ) + 1) * ω.im) * moved ϕ T c F ω) (box ρ C T) :=
  Continuous.continuousOn (by fun_prop) |>.mul (cont_moved h hϕ hc)

theorem mode_le (h : Back f F ρ t₀ C) (hϕ : IsBump ϕ) {M : ℝ} (hM : 0 ≤ M) (h0 : ∀ x, |ϕ x| ≤ M) {a : ℝ → ℝ} {A : ℝ}
    (hA : ∀ u ∈ Icc (T - C) (T + 1 + C), |a u| ≤ A) (m : ℕ) {c : ℝ → ℝ} (hc : ∀ y, 0 ≤ c y ∧ c y ≤ 1) {ω : ℂ} (hω : ω ∈ box ρ C T) :
    |a ω.re * Real.cos (((m : ℝ) + 1) * ω.im) * moved ϕ T c F ω| ≤ A * M := by
  have h1 := hA _ hω.1.2
  rw [abs_mul, abs_mul]
  refine mul_le_mul ?_ (moved_le h hϕ hM h0 hc hω.1.1) (abs_nonneg _) ((abs_nonneg _).trans h1)
  calc _ ≤ A * 1 := mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) ((abs_nonneg _).trans h1)
    _ = A := mul_one A

theorem cont_edgeCut (n : ℕ) : Continuous (edgeCut n) := (smooth_cutL n).continuous.mul (smooth_cutR n).continuous

/-- **The mode integrals are `O(sup |a| / m)`**, uniformly in the cutoff. -/
theorem modeInt_le (h : Back f F ρ t₀ C) (hC : 0 ≤ C) (hϕ : IsBump ϕ) {M : ℝ} (hM : 0 ≤ M) (h0 : ∀ x, |ϕ x| ≤ M) (h1 : ∀ x, |deriv ϕ x| ≤ M)
    {a : ℝ → ℝ} (ha : Continuous a) {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ u ∈ Icc (T - C) (T + 1 + C), |a u| ≤ A) (m n : ℕ) :
    |modeInt a m ρ C ϕ T (edgeCut n) F| ≤ (1 + 2 * C) * (60 * M) * (A / ((m : ℝ) + 1)) := by
  have hint := int_box (mode_cont (T := T) h hϕ ha m (cont_edgeCut n)) fun ω hω => mode_le h hϕ hM h0 hA m (edgeCut_mem n) hω
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  set g : ℂ → ℝ := fun ω => a ω.re * Real.cos (((m : ℝ) + 1) * ω.im) * moved ϕ T (edgeCut n) F ω with hg
  have e0 : modeInt a m ρ C ϕ T (edgeCut n) F = ∫ p in rng ρ C T ×ˢ Ioo 0 π, g (pnt p.1 p.2) :=
    (hmp.setIntegral_preimage_emb Complex.measurableEquivRealProd.symm.measurableEmbedding g (box ρ C T)).symm
  have hint2 : IntegrableOn (fun p : ℝ × ℝ => g (pnt p.1 p.2)) (rng ρ C T ×ˢ Ioo 0 π) :=
    (hmp.integrableOn_comp_preimage Complex.measurableEquivRealProd.symm.measurableEmbedding (f := g) (s := box ρ C T)).2 hint
  rw [e0, Measure.volume_eq_prod, setIntegral_prod _ hint2]
  have hin : ∀ u ∈ rng ρ C T, ‖∫ v in Ioo 0 π, g (pnt u v)‖ ≤ A * (60 * M / ((m : ℝ) + 1)) := fun u hu => by
    have e1 : ∫ v in Ioo 0 π, g (pnt u v) = a u * ∫ v in (0 : ℝ)..π, Real.cos (((m : ℝ) + 1) * v) * moved ϕ T (edgeCut n) F (pnt u v) := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      show a u * _ * _ = _
      rw [mul_assoc]; rfl
    rw [e1, norm_mul]
    exact mul_le_mul (hA u hu.2) (cos_bound h hϕ hM h0 h1 T n m hu.1) (norm_nonneg _) hA0
  have hv : volume (rng ρ C T) < ⊤ := (volume_rng C).trans_lt ENNReal.ofReal_lt_top
  refine (norm_setIntegral_le_of_norm_le_const hv hin).trans ?_
  have h2 : (volume : Measure ℝ).real (rng ρ C T) ≤ 1 + 2 * C := ENNReal.toReal_le_of_le_ofReal (by linarith) (volume_rng C)
  calc _ ≤ A * (60 * M / ((m : ℝ) + 1)) * (1 + 2 * C) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- The cutoff may be removed under the integral. -/
theorem tendsto_cut (h : Back f F ρ t₀ C) (hϕ : IsBump ϕ) {k : ℂ → ℝ} (hk : ContinuousOn k (box ρ C T)) {B : ℝ}
    (hB : ∀ ω ∈ box ρ C T, |k ω| ≤ B) :
    Tendsto (fun n => ∫ ω in box ρ C T, k ω * moved ϕ T (edgeCut n) F ω) atTop (𝓝 (∫ ω in box ρ C T, k ω * moved ϕ T (fun _ => 1) F ω)) := by
  obtain ⟨M, hM, h0, -⟩ := bump_bound hϕ
  refine tendsto_integral_of_dominated_convergence (fun _ => B * M)
    (fun n => (hk.mul (cont_moved h hϕ (cont_edgeCut n))).aestronglyMeasurable measurableSet_box)
    (integrableOn_const volume_box.ne) (fun n => ?_) ?_
  · refine (ae_restrict_iff' measurableSet_box).2 (ae_of_all _ fun ω hω => ?_)
    rw [norm_mul]
    exact mul_le_mul (hB ω hω) (moved_le h hϕ hM h0 (edgeCut_mem n) hω.1.1) (norm_nonneg _) ((abs_nonneg _).trans (hB ω hω))
  · refine (ae_restrict_iff' measurableSet_box).2 (ae_of_all _ fun ω hω => ?_)
    have := tendsto_edgeCut (h.maps ω hω.1.1 hω.2)
    exact (((this.const_mul (ϕ ((F ω).re - T))).div_const π).mul_const _).const_mul _

/-- The test has total mass one. -/
theorem mass_one (h : Back f F ρ t₀ C) (hϕ : IsBump ϕ) (hT : t₀ ≤ T) : ∫ ω in box ρ C T, moved ϕ T (fun _ => 1) F ω = 1 := by
  have h1 := change h hϕ hT (fun _ => 1) (fun _ => 1)
  simp only [one_mul, mul_one] at h1
  rw [← h1]
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have e0 : ∫ z in {z : ℂ | z.im ∈ Ioo 0 π}, ϕ (z.re - T) / π = ∫ p in (univ : Set ℝ) ×ˢ Ioo 0 π, ϕ (p.1 - T) * π⁻¹ := by
    refine (hmp.setIntegral_preimage_emb Complex.measurableEquivRealProd.symm.measurableEmbedding (fun z => ϕ (z.re - T) / π) _).symm.trans ?_
    congr 1
    · congr 1; ext p; simp [Complex.measurableEquivRealProd]
  rw [e0, Measure.volume_eq_prod, setIntegral_prod_mul (fun x => ϕ (x - T)) (fun _ => π⁻¹), Measure.restrict_univ, integral_sub_right_eq_self ϕ T, hϕ.mass]
  simp [Real.pi_pos.le, Real.pi_ne_zero]

end MoT.S22G8
