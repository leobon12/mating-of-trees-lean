import MoT.SrfOpen
import IGBlueprint.Laws
import IGBlueprint.Lib.GaussCM
import IGBlueprint.Lib.N25_2FieldBasics
import QuantumZipper.Proofs.GFF.K3.Polar

/-!
# The lateral shift of the field of the plane

For a smooth compactly supported `f` whose averages over all circles around `0` vanish, the lateral field of the plane
shifted by `f` has the density `exp (h φ - E / 2)` against the lateral field, with `φ = -Δ f / (2π)` and `E = ∫ f φ`
(Cameron–Martin). Hence the cone field `h + f` has a law which is absolutely continuous with respect to the law of the
cone field, and close to it in total variation when `E` is small. No condition on the support of `f` with respect to the
unit circle is needed. Used in 20.N20.3; meant for 18.N18.7 and 19.N19.7 as well.

Open statements used: `exists_latC` and `aemeasurable_cone` of `MoT/SrfOpen.lean` (only in the statements on the cone
field; `gaussian_shift` uses none).

Main statements: `gaussian_shift`, `cone_shift_ac`, `cone_shift_tv`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped NNReal ENNReal Real Classical InnerProductSpace Laplacian

namespace MoT.Pf.S20_N20_3a

/-- A smooth compactly supported function whose averages over the circles around `0` vanish. -/
structure Lateral (f : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f
  compact : HasCompactSupport f
  avg : ∀ r : ℝ, ∫ θ in (0 : ℝ)..2 * π, f (circleMap 0 r θ) = 0

/-- The test function `-Δ f / (2π)`, against which the field is read in the density of the shift. -/
def dens (f : ℂ → ℝ) (z : ℂ) : ℝ := -(Δ f z) / (2 * π)

/-- The Dirichlet energy of `f`, divided by `2π`. -/
def energy (f : ℂ → ℝ) : ℝ := ∫ z, f z * dens f z

/-! ### The test function -/

private theorem contDiff_laplacian {f : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Δ f) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (iteratedFDeriv ℝ 2 f) :=
    hf.iteratedFDeriv_right (le_of_eq rfl)
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℂ) ℝ ![1, 1]).contDiff.comp h).add
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℂ) ℝ ![Complex.I, Complex.I]).contDiff.comp h)

private theorem contDiff_dens {f : ℂ → ℝ} (hf : Lateral f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (dens f) :=
  ((contDiff_laplacian hf.smooth).neg).div_const _

private theorem compact_dens {f : ℂ → ℝ} (hf : Lateral f) : HasCompactSupport (dens f) := by
  have h : HasCompactSupport (Δ f) := QuantumZipper.K3.hasCompactSupport_laplacian_K3 hf.compact
  exact h.comp_left (g := fun x : ℝ => -x / (2 * π)) (by simp)

/-- `dens f` as a test function. -/
def shiftTest (f : ℂ → ℝ) : PlaneTest := asTest ⊤ (dens f)

private theorem shiftTest_apply {f : ℂ → ℝ} (hf : Lateral f) (z : ℂ) : shiftTest f z = dens f z := by
  have h : ∃ φ : PlaneTest, ∀ z, φ z = dens f z :=
    ⟨⟨dens f, contDiff_dens hf, compact_dens hf, by simp⟩, fun _ => rfl⟩
  exact Classical.epsilon_spec h z

/-! ### The kernel -/

private theorem integrable_log_mul {a : ℂ → ℝ} (ha : Continuous a) (hc : HasCompactSupport a) :
    Integrable fun z => Real.log ‖z‖ * a z := by
  simpa using QuantumZipper.K3.integrable_log_norm_sub_mul_K3 ha hc 0

private theorem integrableOn_log (R : ℝ) :
    IntegrableOn (fun v : ℂ => Real.log ‖v‖) (Metric.closedBall 0 R) := by
  let b : ContDiffBump (0 : ℂ) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have h := (integrable_log_mul b.continuous b.hasCompactSupport).integrableOn (s := Metric.closedBall 0 R)
  refine h.congr_fun (fun z hz => ?_) measurableSet_closedBall
  have : z ∈ Metric.closedBall (0 : ℂ) b.rIn :=
    Metric.closedBall_subset_closedBall (by change R ≤ |R| + 1; linarith [le_abs_self R]) hz
  simp only [b.one_of_mem_closedBall this, mul_one]

/-- `∫ |log ‖x - y‖ b y| dy` is bounded for `x` in a disc. -/
private theorem bound_logSub {b : ℂ → ℝ} (hb : Continuous b) (hbc : HasCompactSupport b) (Ra : ℝ) :
    ∃ C, ∀ x : ℂ, ‖x‖ ≤ Ra → ∫ y, ‖Real.log ‖x - y‖ * b y‖ ≤ C := by
  obtain ⟨Cb, hCb⟩ := hbc.exists_bound_of_continuous hb
  obtain ⟨Rb, hRb⟩ := hbc.isBounded.subset_closedBall (0 : ℂ)
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb 0)
  set S : Set ℂ := Metric.closedBall 0 (Ra + Rb) with hS
  set g : ℂ → ℝ := S.indicator fun v => |Real.log ‖v‖| with hg
  have hgi : Integrable g := IntegrableOn.integrable_indicator (f := fun v : ℂ => |Real.log ‖v‖|)
    (Integrable.abs (integrableOn_log (Ra + Rb))) measurableSet_closedBall
  refine ⟨Cb * ∫ v, g v, fun x hx => ?_⟩
  rw [← integral_sub_left_eq_self g volume x, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _)
    ((hgi.comp_sub_left x).const_mul Cb) (ae_of_all _ fun y => ?_)
  by_cases hy : b y = 0
  · simp only [hy, mul_zero, norm_zero]
    exact mul_nonneg hCb0 (Set.indicator_nonneg (fun _ _ => abs_nonneg _) _)
  have hyb : ‖y‖ ≤ Rb := by simpa using hRb (subset_tsupport b hy)
  have hmem : x - y ∈ S := by
    rw [hS, mem_closedBall_zero_iff]
    exact (norm_sub_le _ _).trans (add_le_add hx hyb)
  simp only [hg, Set.indicator_of_mem hmem, norm_mul]
  rw [mul_comm Cb, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hCb y) (abs_nonneg _)

private theorem integrable_logSub {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {u : α → ℂ} (hu : Measurable u) {a : α → ℝ} (ha : Integrable a μ) {Ra : ℝ} (hua : ∀ x, a x ≠ 0 → ‖u x‖ ≤ Ra)
    {b : ℂ → ℝ} (hb : Continuous b) (hbc : HasCompactSupport b) :
    Integrable (fun p : α × ℂ => a p.1 * (Real.log ‖u p.1 - p.2‖ * b p.2)) (μ.prod volume) := by
  have hm : AEStronglyMeasurable (fun p : α × ℂ => a p.1 * (Real.log ‖u p.1 - p.2‖ * b p.2)) (μ.prod volume) := by
    refine ha.aestronglyMeasurable.comp_fst.mul (Measurable.aestronglyMeasurable ?_)
    exact (Real.measurable_log.comp ((hu.comp measurable_fst).sub measurable_snd).norm).mul
      (hb.measurable.comp measurable_snd)
  obtain ⟨C, hC⟩ := bound_logSub hb hbc Ra
  refine (integrable_prod_iff hm).2 ⟨ae_of_all _ fun x => ?_, ?_⟩
  · refine Integrable.const_mul ?_ (a x)
    refine (QuantumZipper.K3.integrable_log_norm_sub_mul_K3 hb hbc (u x)).congr (ae_of_all _ fun y => ?_)
    simp only [norm_sub_rev (u x)]
  · refine Integrable.mono' (ha.norm.mul_const C) hm.norm.integral_prod_right' (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [norm_mul (a x)]
    rw [integral_const_mul]
    by_cases hx : a x = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_left (hC _ (hua x hx)) (norm_nonneg _)

private theorem integrable_logSub_prod {a b : ℂ → ℝ} (ha : Continuous a) (hac : HasCompactSupport a)
    (hb : Continuous b) (hbc : HasCompactSupport b) :
    Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖ * a p.1 * b p.2) (volume.prod volume) := by
  obtain ⟨Ra, hRa⟩ := hac.isBounded.subset_closedBall (0 : ℂ)
  refine (integrable_logSub (μ := volume) (u := id) measurable_id
    (ha.integrable_of_hasCompactSupport hac : Integrable a volume)
    (Ra := Ra) (fun x hx => by simpa using hRa (subset_tsupport a hx)) hb hbc).congr (ae_of_all _ fun p => ?_)
  simp only [id]; ring

private theorem integrable_kernel {a b : ℂ → ℝ} (ha : Continuous a) (hac : HasCompactSupport a)
    (hb : Continuous b) (hbc : HasCompactSupport b) :
    Integrable (fun p : ℂ × ℂ => latC p.1 p.2 * a p.1 * b p.2) (volume.prod volume) := by
  have hai : Integrable a volume := ha.integrable_of_hasCompactSupport hac
  have hbi : Integrable b volume := hb.integrable_of_hasCompactSupport hbc
  have h1 := integrable_logSub_prod ha hac hb hbc
  have h2 : Integrable (fun p : ℂ × ℂ => Real.log (max ‖p.1‖ ‖p.2‖) * a p.1 * b p.2) (volume.prod volume) := by
    have hA := ((integrable_log_mul ha hac).norm.mul_prod hbi.norm)
    have hB := (hai.norm.mul_prod (integrable_log_mul hb hbc).norm)
    refine (hA.add hB).mono' (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun p => ?_)
    · exact ((Real.measurable_log.comp (measurable_fst.norm.max measurable_snd.norm)).mul
        (ha.measurable.comp measurable_fst)).mul (hb.measurable.comp measurable_snd)
    have hlog : |Real.log (max ‖p.1‖ ‖p.2‖)| ≤ |Real.log ‖p.1‖| + |Real.log ‖p.2‖| := by
      rcases max_choice ‖p.1‖ ‖p.2‖ with h | h <;> rw [h]
      · exact le_add_of_nonneg_right (abs_nonneg _)
      · exact le_add_of_nonneg_left (abs_nonneg _)
    simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_right hlog (mul_nonneg (abs_nonneg (a p.1)) (abs_nonneg (b p.2)))
    nlinarith [this]
  refine (h1.neg.add h2).congr (ae_of_all _ fun p => ?_)
  simp only [latC, Pi.add_apply, Pi.neg_apply]; ring

/-- **The kernel reproduces `f`**: `∫ latC z w (dens f w) dw = f z`. -/
private theorem integral_latC_dens {f : ℂ → ℝ} (hf : Lateral f) (z : ℂ) :
    ∫ w, latC z w * dens f w = f z := by
  rcases eq_or_ne z 0 with rfl | hz
  · have h0 : f 0 = 0 := by
      have h := hf.avg 0
      simp only [circleMap_zero_radius, Function.const_apply, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul] at h
      exact (mul_eq_zero.1 h).resolve_left (by positivity)
    have : ∀ w : ℂ, latC 0 w * dens f w = 0 := fun w => by
      simp [latC]
    simp only [this, integral_zero, h0]
  set ρ := ‖z‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hz
  have h2 : ContDiff ℝ 2 f := hf.smooth.of_le (WithTop.coe_le_coe.2 le_top)
  have hΔc : Continuous (Δ f) := QuantumZipper.K3.continuous_laplacian_K3 h2
  have hΔs : HasCompactSupport (Δ f) := QuantumZipper.K3.hasCompactSupport_laplacian_K3 hf.compact
  -- the mean of the logarithm over a circle
  have hmean : ∀ w : ℂ, Real.log (max ρ ‖w‖) =
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, Real.log ‖circleMap 0 ρ θ - w‖ := by
    intro w
    have h := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (a := w) (c := 0) hρ0.ne'
    rw [Real.circleAverage_def, smul_eq_mul, zero_sub, norm_neg] at h
    rw [h]
    rcases le_total ‖w‖ ρ with hw | hw
    · rw [max_eq_left hw, (Real.posLog_eq_zero_iff _).2, add_zero]
      rw [abs_of_nonneg (by positivity), inv_mul_le_iff₀ hρ0, mul_one]
      exact hw
    · have hw0 : 0 < ‖w‖ := hρ0.trans_le hw
      rw [max_eq_right hw, Real.posLog_eq_log, Real.log_mul (inv_ne_zero hρ0.ne') hw0.ne', Real.log_inv]
      · ring
      rw [abs_of_nonneg (by positivity), le_inv_mul_iff₀ hρ0, mul_one]
      exact hw
  have hzero : ∫ w, Real.log (max ρ ‖w‖) * Δ f w = 0 := by
    have hint : Integrable (fun p : ℝ × ℂ => Real.log ‖circleMap 0 ρ p.1 - p.2‖ * Δ f p.2)
        ((volume.restrict (uIoc 0 (2 * π))).prod volume) := by
      have h := integrable_logSub (μ := volume.restrict (uIoc 0 (2 * π))) (u := circleMap 0 ρ)
        (continuous_circleMap 0 ρ).measurable (a := fun _ => (1 : ℝ))
        (by
          have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) (2 * π))) := by
            rw [uIoc]; infer_instance
          exact integrable_const _)
        (Ra := ρ) (fun θ _ => by rw [norm_circleMap_zero, abs_of_pos hρ0]) hΔc hΔs
      simpa using h
    have e : ∀ w, Real.log (max ρ ‖w‖) * Δ f w =
        (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, Real.log ‖circleMap 0 ρ θ - w‖ * Δ f w := by
      intro w
      rw [hmean w, intervalIntegral.integral_mul_const, mul_assoc]
    have hin : ∀ θ : ℝ, ∫ w, Real.log ‖circleMap 0 ρ θ - w‖ * Δ f w = 2 * π * f (circleMap 0 ρ θ) := by
      intro θ
      rw [← QuantumZipper.K3.integral_log_norm_sub_mul_laplacian h2 hf.compact]
      exact integral_congr_ae (ae_of_all _ fun w => by simp only [norm_sub_rev w])
    simp only [e]
    rw [integral_const_mul, ← intervalIntegral_integral_swap hint]
    simp only [hin, intervalIntegral.integral_const_mul, hf.avg, mul_zero]
  have hlog : Integrable fun w => -Real.log ‖z - w‖ * dens f w := by
    refine (QuantumZipper.K3.integrable_log_norm_sub_mul_K3 (contDiff_dens hf).continuous (compact_dens hf)
      z).neg.congr (ae_of_all _ fun w => ?_)
    simp only [Pi.neg_apply, norm_sub_rev w]; ring
  have hmax : Integrable fun w => Real.log (max ρ ‖w‖) * dens f w := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (compact_dens hf).mul_left
    exact ((continuous_const.max continuous_norm).log fun w =>
      (hρ0.trans_le (le_max_left _ _)).ne').mul (contDiff_dens hf).continuous
  have hsplit : ∀ w, latC z w * dens f w =
      -Real.log ‖z - w‖ * dens f w + Real.log (max ρ ‖w‖) * dens f w := fun w => by
    rw [latC, ← hρ]; ring
  simp only [hsplit]
  rw [integral_add hlog hmax]
  have h1 : ∫ w, -Real.log ‖z - w‖ * dens f w = f z := by
    have e : ∀ w, -Real.log ‖z - w‖ * dens f w = (2 * π)⁻¹ * (Real.log ‖w - z‖ * Δ f w) := fun w => by
      rw [dens, norm_sub_rev]; ring
    simp only [e]
    rw [integral_const_mul, QuantumZipper.K3.integral_log_norm_sub_mul_laplacian h2 hf.compact]
    field_simp
  have h3 : ∫ w, Real.log (max ρ ‖w‖) * dens f w = 0 := by
    have e : ∀ w, Real.log (max ρ ‖w‖) * dens f w = -(2 * π)⁻¹ * (Real.log (max ρ ‖w‖) * Δ f w) := fun w => by
      rw [dens]; ring
    simp only [e]
    rw [integral_const_mul, hzero, mul_zero]
  rw [h1, h3, add_zero]

/-- The covariance form. -/
private def B (a b : ℂ → ℝ) : ℝ := ∫ z, ∫ w, latC z w * a z * b w

private theorem B_dens_right {f a : ℂ → ℝ} (hf : Lateral f) : B a (dens f) = ∫ z, a z * f z := by
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have e : ∀ w, latC z w * a z * dens f w = a z * (latC z w * dens f w) := fun w => by ring
  simp only [e]
  rw [integral_const_mul, integral_latC_dens hf]

private theorem B_dens_left {f a : ℂ → ℝ} (hf : Lateral f) (ha : Continuous a) (hac : HasCompactSupport a) :
    B (dens f) a = ∫ z, a z * f z := by
  unfold B
  rw [integral_integral_swap (integrable_kernel (contDiff_dens hf).continuous (compact_dens hf) ha hac)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have e : ∀ z, latC z w * dens f z * a w = a w * (latC w z * dens f z) := fun z => by
    have : latC z w = latC w z := by simp only [latC, norm_sub_rev z w, max_comm ‖z‖]
    rw [this]; ring
  simp only [e]
  rw [integral_const_mul, integral_latC_dens hf]

private theorem B_add {a b : ℂ → ℝ} (ha : Continuous a) (hac : HasCompactSupport a)
    (hb : Continuous b) (hbc : HasCompactSupport b) :
    B (a + b) (a + b) = B a a + B a b + B b a + B b b := by
  have h1 := integrable_kernel ha hac ha hac
  have h2 := integrable_kernel ha hac hb hbc
  have h3 := integrable_kernel hb hbc ha hac
  have h4 := integrable_kernel hb hbc hb hbc
  have h5 := integrable_kernel (ha.add hb) (hac.add hbc) (ha.add hb) (hac.add hbc)
  unfold B
  rw [integral_integral h5, integral_integral h1, integral_integral h2, integral_integral h3,
    integral_integral h4, ← integral_add h1 h2, ← integral_add (h1.fun_add h2) h3,
    ← integral_add ((h1.fun_add h2).fun_add h3) h4]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Pi.add_apply]; ring

/-! ### The Gaussian process -/

section Process

variable {P : Measure PlaneField} (H : IsGaussField ⊤ latC P)
include H

omit H in
private theorem meas_eval (φ : PlaneTest) : Measurable fun h : PlaneField => h φ :=
  LQGMetric.measurable_distOn_apply φ

private theorem law_eval (φ : PlaneTest) : 0 ≤ B φ φ ∧ P.map (fun h => h φ) = gaussianReal 0 (B φ φ).toNNReal := by
  have := H.1
  have hcf : ∀ t : ℝ, ∫ h : PlaneField, cis (h (t • φ)) ∂P = charGaussian 0 (t ^ 2 * B φ φ) := by
    intro t
    rw [H.2 (t • φ)]
    congr 1
    unfold B
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    show latC z w * (t * φ z) * (t * φ w) = _
    ring
  have hpos : 0 ≤ B φ φ := by
    have h1 : ‖∫ h : PlaneField, cis (h ((1 : ℝ) • φ)) ∂P‖ ≤ 1 := by
      refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun h => ?_)).trans (by simp)
      rw [cis, Complex.norm_exp_ofReal_mul_I]
    rw [hcf 1, charGaussian, Complex.norm_exp] at h1
    simp at h1
    linarith
  refine ⟨hpos, ?_⟩
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, integral_map (meas_eval φ).aemeasurable (by fun_prop), charFun_gaussianReal]
  have e : ∀ h : PlaneField, Complex.exp (t * (h φ : ℝ) * Complex.I) = cis (h (t • φ)) := fun h => by
    rw [cis, map_smul, smul_eq_mul]; push_cast; rfl
  simp only [e]
  rw [hcf t, charGaussian, Real.coe_toNNReal _ hpos]
  congr 1
  push_cast
  ring

private theorem memLp_eval (φ : PlaneTest) : MemLp (fun h : PlaneField => h φ) 2 P := by
  have h := memLp_id_gaussianReal' (μ := 0) (v := (B φ φ).toNNReal) 2 (by simp)
  rw [← (law_eval H φ).2] at h
  exact h.comp_of_map (meas_eval φ).aemeasurable

private theorem variance_eval (φ : PlaneTest) : Var[fun h : PlaneField => h φ; P] = B φ φ := by
  rw [← variance_id_map (meas_eval φ).aemeasurable, (law_eval H φ).2, variance_id_gaussianReal,
    Real.coe_toNNReal _ (law_eval H φ).1]

private theorem mean_eval (φ : PlaneTest) : ∫ h : PlaneField, h φ ∂P = 0 := by
  rw [← integral_map (f := fun y : ℝ => y) (meas_eval φ).aemeasurable aestronglyMeasurable_id,
    (law_eval H φ).2, integral_id_gaussianReal]

private theorem isGaussianProcess_eval : IsGaussianProcess (fun (φ : PlaneTest) (h : PlaneField) => h φ) P := by
  have := H.1
  refine ⟨fun I => ?_⟩
  set V : PlaneField → (I → ℝ) := fun h => I.restrict fun φ : PlaneTest => h φ with hV
  have hVm : Measurable V := measurable_pi_iff.2 fun i => meas_eval i
  refine ⟨hVm.aemeasurable, ⟨fun L => ?_⟩⟩
  set ψ : PlaneTest := ∑ i : I, L (Pi.single i 1) • (i : PlaneTest) with hψ
  have hLV : (fun h => L (V h)) = fun h : PlaneField => h ψ := by
    funext h
    have h1 : L (V h) = ∑ i : I, V h i * L (Pi.single i 1) := by
      conv_lhs => rw [← Finset.univ_sum_single (V h)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : Pi.single i (V h i) = V h i • (Pi.single i (1 : ℝ) : I → ℝ) := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul]
    rw [h1, hψ, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  have hmap : (P.map V).map L = gaussianReal 0 (B ψ ψ).toNNReal := by
    rw [Measure.map_map L.continuous.measurable hVm, ← (law_eval H ψ).2, ← hLV]
    rfl
  have h1 : ∫ x, L x ∂(P.map V) = 0 := by
    rw [← integral_map (φ := L) (f := fun y : ℝ => y) L.continuous.measurable.aemeasurable aestronglyMeasurable_id,
      hmap, integral_id_gaussianReal]
  have h2 : Var[L; P.map V] = ((B ψ ψ).toNNReal : ℝ) := by
    rw [← variance_id_map L.continuous.measurable.aemeasurable, hmap, variance_id_gaussianReal]
  rw [hmap, h1, h2, Real.toNNReal_coe]

private theorem cov_eval {f : ℂ → ℝ} (hf : Lateral f) (φ : PlaneTest) :
    cov[fun h : PlaneField => h φ, fun h => h (shiftTest f); P] = ∫ z, φ z * f z := by
  have := H.1
  have hcoe : ⇑(shiftTest f) = dens f := funext (shiftTest_apply hf)
  have hc : Continuous (dens f) := (contDiff_dens hf).continuous
  have hsum : ((fun h : PlaneField => h φ) + fun h => h (shiftTest f)) = fun h => h (φ + shiftTest f) := by
    funext h; rw [Pi.add_apply, map_add]
  have h := variance_add (memLp_eval H φ) (memLp_eval H (shiftTest f))
  have hcoe2 : ⇑(φ + shiftTest f) = ⇑φ + dens f := by rw [← hcoe]; rfl
  rw [hsum, variance_eval H, variance_eval H, variance_eval H, hcoe2, hcoe,
    B_add φ.contDiff.continuous φ.hasCompactSupport hc (compact_dens hf), B_dens_right hf,
    B_dens_left hf φ.contDiff.continuous φ.hasCompactSupport] at h
  linarith

omit H in
private theorem B_shiftTest {f : ℂ → ℝ} (hf : Lateral f) : B (shiftTest f) (shiftTest f) = energy f := by
  have hcoe : ⇑(shiftTest f) = dens f := funext (shiftTest_apply hf)
  rw [hcoe, B_dens_right hf, energy]
  exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)

/-- The pairing with `-Δ f / (2π)` is centred Gaussian of variance `energy f`. -/
theorem law_shiftTest {f : ℂ → ℝ} (hf : Lateral f) :
    0 ≤ energy f ∧ P.map (fun h => h (shiftTest f)) = gaussianReal 0 (energy f).toNNReal := by
  rw [← B_shiftTest hf]
  exact law_eval H (shiftTest f)

/-- **The lateral shift**: the lateral field plus `f` has the density `exp (h φ - E / 2)`, `φ = -Δ f / (2π)`. -/
theorem gaussian_shift {f : ℂ → ℝ} (hf : Lateral f) :
    P.map (fun h => h + regular ⊤ f) =
      P.withDensity fun h => ENNReal.ofReal (Real.exp (h (shiftTest f) - energy f / 2)) := by
  have := H.1
  set X : PlaneTest → PlaneField → ℝ := fun φ h => h φ with hXdef
  have hX : IsGaussianProcess X P := isGaussianProcess_eval H
  have hmeas : ∀ φ, Measurable (X φ) := meas_eval
  have hcent : ∀ φ, ∫ h, X φ h ∂P = 0 := mean_eval H
  set σ : PlaneTest →₀ ℝ := Finsupp.single (shiftTest f) 1 with hσ
  have hsupp : σ.support = {shiftTest f} := Finsupp.support_single _ one_ne_zero
  have hcomb : QuantumZipper.CameronMartin.comb X σ = fun h => h (shiftTest f) := by
    funext h
    rw [QuantumZipper.CameronMartin.comb, hsupp, Finset.sum_singleton, hσ, Finsupp.single_eq_same, one_mul]
  have hc : Tendsto (fun _ : ℕ × ℕ => cov[QuantumZipper.CameronMartin.comb X σ,
      QuantumZipper.CameronMartin.comb X σ; P]) atTop (𝓝 (energy f)) := by
    rw [hcomb, covariance_self (meas_eval _).aemeasurable, variance_eval H, B_shiftTest hf]
    exact tendsto_const_nhds
  have hm : ∀ φ, Tendsto (fun _ : ℕ => QuantumZipper.CameronMartin.covShift X P σ φ) atTop
      (𝓝 (∫ z, φ z * f z)) := by
    intro φ
    have e : QuantumZipper.CameronMartin.covShift X P σ φ = ∫ z, φ z * f z := by
      rw [QuantumZipper.CameronMartin.covShift, hsupp, Finset.sum_singleton, hσ, Finsupp.single_eq_same, one_mul]
      exact cov_eval H hf φ
    rw [e]
    exact tendsto_const_nhds
  obtain ⟨Y, hYmeas, -, hlim, hlaw⟩ := IGBlueprint.Lib.GaussCM.exists_coordinate hX hmeas hcent (fun _ => σ)
    (energy f) (fun φ => ∫ z, φ z * f z) hc hm
  have hY : Y =ᵐ[P] fun h => h (shiftTest f) := by
    have h0 : eLpNorm (QuantumZipper.CameronMartin.comb X σ - Y) 2 P = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hlim
    have hYm : AEStronglyMeasurable (QuantumZipper.CameronMartin.comb X σ - Y) P := by
      rw [hcomb]
      exact ((meas_eval _).sub hYmeas).aestronglyMeasurable
    rw [eLpNorm_eq_zero_iff hYm two_ne_zero] at h0
    filter_upwards [h0] with h hh
    rw [hcomb] at hh
    exact (sub_eq_zero.1 hh).symm
  set ev : PlaneField → PlaneTest → ℝ := fun h φ => h φ with hev
  have hevm : Measurable ev := measurable_pi_iff.2 meas_eval
  have hT : Measurable fun h : PlaneField => h + regular ⊤ f := IGBlueprint.Lib.N25_2.measurable_add_fld _
  have e : (P.map fun h => h + regular ⊤ f).map ev =
      (P.withDensity fun h => ENNReal.ofReal (Real.exp (h (shiftTest f) - energy f / 2))).map ev := by
    have hd : (P.withDensity fun h => ENNReal.ofReal (Real.exp (h (shiftTest f) - energy f / 2))) =
        P.withDensity fun h => ENNReal.ofReal (Real.exp (Y h - energy f / 2)) := by
      refine withDensity_congr_ae ?_
      filter_upwards [hY] with h hh
      rw [hh]
    rw [hd, Measure.map_map hevm hT]
    refine Eq.trans ?_ hlaw.symm
    congr 1
    funext h φ
    have hf' : LocallyIntegrableOn f (points (⊤ : Window)) :=
      hf.smooth.continuous.locallyIntegrable.locallyIntegrableOn _
    show (h + regular ⊤ f) φ = h φ + ∫ z, φ z * f z
    show h φ + regular ⊤ f φ = h φ + ∫ z, φ z * f z
    rw [IGBlueprint.Lib.N25_2.regular_apply hf' φ]
    simp only [mul_comm]
  refine Measure.ext fun s hs => ?_
  obtain ⟨t, ht, rfl⟩ := hs
  have := congrArg (fun μ : Measure (PlaneTest → ℝ) => μ t) e
  simpa only [Measure.map_apply hevm ht] using this

end Process

/-! ### The cone field -/

/-- The density of a centred Gaussian shift is close to `1` when the variance is small. -/
private theorem abs_density_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {X : α → ℝ} (hXm : Measurable X) {v : ℝ} (hv : 0 ≤ v) (hX : μ.map X = gaussianReal 0 v.toNNReal) (s : Set α) :
    |(∫⁻ a in s, ENNReal.ofReal (Real.exp (X a - v / 2)) ∂μ).toReal - (μ s).toReal| ≤
      Real.sqrt (Real.exp v - 1) := by
  have he : ∀ t : ℝ, ∫ a, Real.exp (t * X a) ∂μ = Real.exp (v * t ^ 2 / 2) := by
    intro t
    rw [← integral_map (f := fun y : ℝ => Real.exp (t * y)) hXm.aemeasurable (by fun_prop), hX]
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v.toNNReal)) t
    simpa [mgf, Real.coe_toNNReal v hv] using h
  have hint : ∀ t : ℝ, Integrable (fun a => Real.exp (t * X a)) μ := by
    intro t
    have h := integrable_exp_mul_gaussianReal (μ := 0) (v := v.toNNReal) t
    rw [← hX] at h
    exact h.comp_measurable hXm
  set d : α → ℝ := fun a => Real.exp (X a - v / 2) with hd
  have e1 : d = fun a => Real.exp (-(v / 2)) * Real.exp (1 * X a) := by
    funext a; rw [← Real.exp_add, hd]; ring_nf
  have e2 : (fun a => d a ^ 2) = fun a => Real.exp (-v) * Real.exp (2 * X a) := by
    funext a; rw [← Real.exp_add, hd, sq, ← Real.exp_add]; ring_nf
  have i1 : Integrable d μ := by rw [e1]; exact (hint 1).const_mul _
  have i2 : Integrable (fun a => d a ^ 2) μ := by rw [e2]; exact (hint 2).const_mul _
  have m1 : ∫ a, d a ∂μ = 1 := by
    rw [e1, integral_const_mul, he, ← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have m2 : ∫ a, d a ^ 2 ∂μ = Real.exp v := by
    rw [e2, integral_const_mul, he, ← Real.exp_add]
    ring_nf
  have i3 : Integrable (fun a => d a - 1) μ := i1.sub (integrable_const _)
  have esq : (fun a => (d a - 1) ^ 2) = fun a => d a ^ 2 - 2 * d a + 1 := by
    funext a; ring
  have i4 : Integrable (fun a => (d a - 1) ^ 2) μ := by
    rw [esq]; exact (i2.sub (i1.const_mul 2)).add (integrable_const _)
  have m3 : ∫ a, (d a - 1) ^ 2 ∂μ = Real.exp v - 1 := by
    have i5 : Integrable (fun a => d a ^ 2 - 2 * d a) μ := i2.sub (i1.const_mul 2)
    have i6 : Integrable (fun a => 2 * d a) μ := i1.const_mul 2
    rw [esq, integral_add i5 (integrable_const _), integral_sub i2 i6, integral_const_mul, m1, m2, integral_const]
    simp
    ring
  have hL : MemLp (fun a => |d a - 1|) 2 μ := by
    refine (memLp_two_iff_integrable_sq i3.abs.aestronglyMeasurable).2 ?_
    simpa only [sq_abs] using i4
  have hsq : (∫ a, |d a - 1| ∂μ) ^ 2 ≤ Real.exp v - 1 := by
    have h := variance_nonneg (fun a => |d a - 1|) μ
    rw [variance_eq_sub hL] at h
    simp only [Pi.pow_apply, sq_abs] at h
    rw [m3] at h
    linarith
  have hdiff : (∫⁻ a in s, ENNReal.ofReal (d a) ∂μ).toReal - (μ s).toReal = ∫ a in s, (d a - 1) ∂μ := by
    rw [integral_sub i1.integrableOn (integrable_const _).integrableOn, setIntegral_const,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun a => (Real.exp_pos _).le)
        i1.integrableOn.aestronglyMeasurable]
    simp [measureReal_def, hd]
  show |(∫⁻ a in s, ENNReal.ofReal (d a) ∂μ).toReal - (μ s).toReal| ≤ _
  rw [hdiff]
  refine (abs_integral_le_integral_abs.trans (setIntegral_le_integral i3.abs
    (ae_of_all _ fun a => abs_nonneg _))).trans ((le_abs_self _).trans (Real.abs_le_sqrt hsq))

/-- The shifted cone field is the image of the sample space under the density of the lateral shift. -/
private theorem cone_shift_data {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {f : ℂ → ℝ} (hf : Lateral f) :
    ∃ Φ : TwoSided × PlaneField → PlaneField, Measurable Φ ∧ coneField γ W = (fieldSample ⊤ latC).map Φ ∧
      (coneField γ W).map (fun h => h + regular ⊤ f) = ((fieldSample ⊤ latC).withDensity fun p =>
        ENNReal.ofReal (Real.exp (p.2 (shiftTest f) - energy f / 2))).map Φ ∧
      0 ≤ energy f ∧ (fieldSample ⊤ latC).map (fun p => p.2 (shiftTest f)) =
        gaussianReal 0 (energy f).toNNReal := by
  have hG : IsGaussField ⊤ latC (gaussField ⊤ latC) := gaussField_spec exists_latC
  set G := gaussField ⊤ latC with hGdef
  set R : TwoSided × PlaneField → PlaneField := fun p => radField γ (firstHit 1 (coneDrift γ W) p.1) p.2 with hR
  have hRae : AEMeasurable R (fieldSample ⊤ latC) := aemeasurable_cone hγ hW
  set Φ := hRae.mk R with hΦ
  have hΦm : Measurable Φ := hRae.measurable_mk
  have hRΦ : R =ᵐ[fieldSample ⊤ latC] Φ := hRae.ae_eq_mk
  set T : PlaneField → PlaneField := fun h => h + regular ⊤ f with hTdef
  have hT : Measurable T := IGBlueprint.Lib.N25_2.measurable_add_fld _
  set D : PlaneField → ℝ≥0∞ := fun h => ENNReal.ofReal (Real.exp (h (shiftTest f) - energy f / 2)) with hD
  have hDm : Measurable D := by
    have := meas_eval (shiftTest f)
    exact (Real.measurable_exp.comp (this.sub_const _)).ennreal_ofReal
  have hcone : coneField γ W = (fieldSample ⊤ latC).map Φ := by
    unfold coneField
    exact Measure.map_congr hRΦ
  set S : TwoSided × PlaneField → TwoSided × PlaneField := Prod.map id T with hS
  have hSm : Measurable S := measurable_id.prodMap hT
  have hmapS : (fieldSample ⊤ latC).map S = (fieldSample ⊤ latC).withDensity fun p => D p.2 := by
    have h1 : (fieldSample ⊤ latC).map S = (twoSided.map id).prod (G.map T) :=
      (Measure.map_prod_map twoSided G measurable_id hT).symm
    rw [h1, Measure.map_id, gaussian_shift hG hf]
    exact prod_withDensity_right hDm
  have hac : (fieldSample ⊤ latC).map S ≪ fieldSample ⊤ latC := by
    rw [hmapS]; exact withDensity_absolutelyContinuous _ _
  refine ⟨Φ, hΦm, hcone, ?_, (law_shiftTest hG hf).1, ?_⟩
  · have h1 : (coneField γ W).map T = (fieldSample ⊤ latC).map (R ∘ S) := by
      unfold coneField
      rw [AEMeasurable.map_map_of_aemeasurable hT.aemeasurable hRae]
      congr 1
      funext p
      exact add_right_comm p.2 _ _
    have h2 : AEMeasurable R ((fieldSample ⊤ latC).map S) := hRae.mono_ac hac
    rw [h1, ← AEMeasurable.map_map_of_aemeasurable h2 hSm.aemeasurable, Measure.map_congr (hac.ae_eq hRΦ), hmapS]
  · have h1 : (fun p : TwoSided × PlaneField => p.2 (shiftTest f)) = (fun h => h (shiftTest f)) ∘ Prod.snd := rfl
    have h2 : (fieldSample ⊤ latC).map Prod.snd = G := by
      unfold fieldSample
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    rw [h1, ← Measure.map_map (meas_eval _) measurable_snd, h2, (law_shiftTest hG hf).2]

/-- The law of the cone field shifted by a lateral `f` is absolutely continuous with respect to the law of the cone
field. -/
theorem cone_shift_ac {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {f : ℂ → ℝ} (hf : Lateral f) :
    (coneField γ W).map (fun h => h + regular ⊤ f) ≪ coneField γ W := by
  obtain ⟨Φ, hΦ, h1, h2, -, -⟩ := cone_shift_data hγ hW hf
  rw [h2, h1]
  exact (withDensity_absolutelyContinuous _ _).map hΦ

/-- **Total variation** between the shifted cone field and the cone field, by the energy of the shift. -/
theorem cone_shift_tv {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {f : ℂ → ℝ} (hf : Lateral f) :
    IGBlueprint.tv ((coneField γ W).map fun h => h + regular ⊤ f) (coneField γ W) ≤
      Real.sqrt (Real.exp (energy f) - 1) := by
  obtain ⟨Φ, hΦ, h1, h2, hE, hlaw⟩ := cone_shift_data hγ hW hf
  refine csSup_le ⟨_, ∅, MeasurableSet.empty, rfl⟩ ?_
  rintro r ⟨A, hA, rfl⟩
  have hm : Measurable fun p : TwoSided × PlaneField => p.2 (shiftTest f) :=
    (LQGMetric.measurable_distOn_apply (shiftTest f)).comp measurable_snd
  rw [h2, h1, Measure.map_apply hΦ hA, Measure.map_apply hΦ hA, withDensity_apply _ (hΦ hA)]
  exact abs_density_sub_le hm hE hlaw _

end MoT.Pf.S20_N20_3a
