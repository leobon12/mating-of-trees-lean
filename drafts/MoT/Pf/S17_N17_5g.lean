import MoT.SrfLaws
import MoT.Pf.S17_N17_5f
import LQGMetric.Field.StandardBorelDist
import QuantumZipper.Proofs.GFF.K3.GreenLower3
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# N17.5: the lateral field vanishes on radial tests

The covariance `latC` has mean zero on circles about the origin, so the pairing of the lateral field with a radial test has variance zero.
By separability of the test functions this holds for all radial tests at once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open MoT.Pf.S17_N17_5f (Radial)
open scoped NNReal ENNReal Real Classical Distributions

namespace MoT.Pf.S17_N17_5g

lemma norm_symm {r : ℝ} (hr : 0 < r) (θ : ℝ) : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
  rw [Complex.norm_polarCoord_symm, abs_of_pos hr]

lemma symm_eq_circleMap (r θ : ℝ) : Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
  rw [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I]
  push_cast
  ring

lemma log_add_posLog {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    Real.log r + Real.posLog (r⁻¹ * a) = Real.log (max a r) := by
  rcases ha.eq_or_lt with h | h
  · simp [← h, max_eq_right hr.le]
  show Real.log r + max 0 (Real.log (r⁻¹ * a)) = _
  rw [Real.log_mul (inv_ne_zero hr.ne') h.ne', Real.log_inv]
  rcases le_total a r with hle | hle
  · have := Real.log_le_log h hle
    rw [max_eq_right hle, max_eq_left (by linarith), add_zero]
  · have := Real.log_le_log hr hle
    rw [max_eq_left hle, max_eq_right (by linarith)]
    ring

/-- The mean of `latC z` over a circle about the origin is zero. -/
lemma avg_latC (z : ℂ) {r : ℝ} (hr : 0 < r) : ∫ θ in Ioo (-π) π, latC z (Complex.polarCoord.symm (r, θ)) = 0 := by
  set g : ℝ → ℝ := fun θ => Real.log ‖circleMap 0 r θ - z‖ with hg
  have hcongr : ∀ θ, latC z (Complex.polarCoord.symm (r, θ)) = Real.log (max ‖z‖ r) - g θ := by
    intro θ
    unfold latC
    rw [norm_symm hr, symm_eq_circleMap, norm_sub_rev]
    simp only [hg]
    ring
  have hper : Function.Periodic g (2 * π) := fun θ => by
    simp only [hg]
    rw [(periodic_circleMap 0 r) θ]
  have hgi : IntervalIntegrable g volume (-π) π := by
    have h0 : IntervalIntegrable g volume 0 (2 * π) := circleIntegrable_log_norm_sub_const (a := z) (c := 0) r
    have := hper.intervalIntegrable (t := 0) Real.two_pi_pos.ne' (by simpa using h0) (-π) π
    exact this
  have hval : ∫ θ in (-π)..π, g θ = 2 * π * Real.log (max ‖z‖ r) := by
    have h1 := hper.intervalIntegral_add_eq (-π) 0
    rw [show -π + 2 * π = π by ring, zero_add] at h1
    rw [h1]
    have h2 : Real.circleAverage (fun w => Real.log ‖w - z‖) 0 r = Real.log (max ‖z‖ r) := by
      rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne', zero_sub, norm_neg,
        log_add_posLog hr (norm_nonneg z)]
    rw [Real.circleAverage_def] at h2
    rw [← h2, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  simp_rw [hcongr]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi,
    intervalIntegral.integral_sub intervalIntegrable_const hgi, hval, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma integrable_latC (z : ℂ) (φ : PlaneTest) : Integrable fun w => latC z w * φ w := by
  by_cases hz : z = 0
  · have : (fun w => latC z w * φ w) = fun _ => 0 := by
      funext w
      simp [latC, hz]
    rw [this]; exact integrable_zero _ _ _
  have hφc : Continuous (φ : ℂ → ℝ) := φ.contDiff.continuous
  have hφs : HasCompactSupport (φ : ℂ → ℝ) := φ.hasCompactSupport
  have h1 : Integrable fun w => Real.log ‖w - z‖ * φ w := by
    have hs : HasCompactSupport fun v : ℂ => φ (v + z) := hφs.comp_homeomorph (Homeomorph.addRight z)
    have := QuantumZipper.K3.locallyIntegrable_log_norm.integrable_smul_right_of_hasCompactSupport
      (g := fun v : ℂ => φ (v + z)) (by fun_prop) hs
    have := this.comp_sub_right z
    simpa [smul_eq_mul] using this
  have h2 : Integrable fun w => Real.log (max ‖z‖ ‖w‖) * φ w := by
    have hc : Continuous fun w : ℂ => Real.log (max ‖z‖ ‖w‖) :=
      Continuous.log (by fun_prop) fun w => (lt_max_of_lt_left (norm_pos_iff.2 hz)).ne'
    exact (hc.mul hφc).integrable_of_hasCompactSupport hφs.mul_left
  refine (h2.sub h1).congr (ae_of_all _ fun w => ?_)
  simp only [Pi.sub_apply, latC]
  rw [norm_sub_rev z w]
  ring

lemma int_latC (z : ℂ) (φ : PlaneTest) (hφ : Radial φ) : ∫ w, latC z w * φ w = 0 := by
  have hf := integrable_latC z φ
  set f : ℂ → ℝ := fun w => latC z w * φ w with hfd
  have hfm : Measurable f := by
    have : Measurable (φ : ℂ → ℝ) := φ.contDiff.continuous.measurable
    simp only [hfd, latC]; fun_prop
  have hint : IntegrableOn (fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p)) polarCoord.target := by
    have hm : Measurable fun p : ℝ × ℝ => Complex.polarCoord.symm p := by
      have : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) = fun p => circleMap 0 p.1 p.2 := by
        funext p; exact symm_eq_circleMap p.1 p.2
      rw [this]; unfold circleMap; fun_prop
    refine ⟨(measurable_fst.smul (hfm.comp hm)).aestronglyMeasurable, ?_⟩
    have h1 : ∫⁻ p in polarCoord.target, ‖p.1 • f (Complex.polarCoord.symm p)‖ₑ = ∫⁻ w, ‖f w‖ₑ := by
      rw [← Complex.lintegral_comp_polarCoord_symm]
      refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
      have h0 : 0 < p.1 := by rw [polarCoord_target] at hp; exact hp.1
      rw [enorm_smul, Real.enorm_of_nonneg h0.le, smul_eq_mul]
    unfold HasFiniteIntegral
    rw [h1]
    exact hf.hasFiniteIntegral
  rw [← Complex.integral_comp_polarCoord_symm]
  rw [polarCoord_target] at hint ⊢
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hint]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with r hr
  have hr0 : 0 < r := hr
  have h2 : ∀ θ, r • f (Complex.polarCoord.symm (r, θ)) =
      (r * φ (r : ℂ)) * latC z (Complex.polarCoord.symm (r, θ)) := by
    intro θ
    have := hφ (Complex.polarCoord.symm (r, θ))
    rw [norm_symm hr0] at this
    simp only [hfd, smul_eq_mul, this]
    ring
  simp only [h2, Pi.zero_apply]
  rw [integral_const_mul, avg_latC z hr0, mul_zero]

/-- A radial test pairs to zero with the lateral field. -/
lemma ae_zero (φ : PlaneTest) (hφ : Radial φ) : ∀ᵐ Y ∂gaussField ⊤ latC, Y φ = 0 := by
  by_cases H : ∃ P, IsGaussField ⊤ latC P
  swap
  · have : gaussField ⊤ latC = Measure.dirac 0 := by unfold gaussField; rw [dif_neg H]
    have hm : Measurable fun Y : PlaneField => Y φ := (measurable_pi_apply φ).comp (comap_measurable _)
    rw [this, ae_dirac_iff (p := fun Y : PlaneField => Y φ = 0) (hm (measurableSet_singleton 0))]
    rfl
  have hG : IsGaussField ⊤ latC (gaussField ⊤ latC) := by
    unfold gaussField; rw [dif_pos H]; exact H.choose_spec
  have := hG.1
  have hm : Measurable fun Y : PlaneField => Y φ := (measurable_pi_apply φ).comp (comap_measurable _)
  have hlaw : (gaussField ⊤ latC).map (fun Y => Y φ) = Measure.dirac 0 := by
    have := (Measure.isProbabilityMeasure_map_iff (μ := gaussField ⊤ latC) hm.aemeasurable).2 inferInstance
    refine Measure.ext_of_charFun (funext fun t => ?_)
    have hψ : Radial (t • φ) := fun z => by
      show t * φ z = t * φ (‖z‖ : ℂ)
      rw [hφ z]
    have h1 := hG.2 (t • φ)
    have h2 : (∫ z, ∫ w, latC z w * (t • φ) z * (t • φ) w) = 0 := by
      refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
      have : (fun w => latC z w * (t • φ) z * (t • φ) w) = fun w => (t • φ) z * (latC z w * (t • φ) w) := by
        funext w; ring
      simp only [this, Pi.zero_apply]
      rw [integral_const_mul, int_latC z _ hψ, mul_zero]
    rw [h2] at h1
    rw [charFun_dirac, charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
    have h3 : ∀ Y : PlaneField, Complex.exp ((t : ℂ) * (Y φ : ℂ) * Complex.I) = cis (Y (t • φ)) := by
      intro Y
      rw [map_smul, smul_eq_mul, cis]
      push_cast
      ring_nf
    simp_rw [h3]
    rw [h1]
    simp [charGaussian]
  have : ∀ᵐ x ∂(gaussField ⊤ latC).map (fun Y => Y φ), x = 0 := by
    rw [hlaw, ae_dirac_eq]; simp
  exact ae_of_ae_map hm.aemeasurable this

/-- Countably many radial tests decide whether a field vanishes on all radial tests. -/
lemma exists_radial_family : ∃ D : Set PlaneTest, D.Countable ∧ (∀ φ ∈ D, Radial φ) ∧
    ∀ Y : PlaneField, (∀ φ ∈ D, Y φ = 0) → ∀ φ : PlaneTest, Radial φ → Y φ = 0 := by
  set S : ∀ n : ℕ, Set 𝓓^{⊤}_{LQGMetric.exhaustK ⊤ n}(ℂ, ℝ) := fun n => {f | ∀ z, f z = f (‖z‖ : ℂ)} with hS
  have hD : ∀ n, ∃ D : Set (S n), D.Countable ∧ Dense D := fun n => TopologicalSpace.exists_countable_dense (S n)
  choose D hDc hDd using hD
  refine ⟨⋃ n, (fun f : S n => TestFunction.ofSupportedIn (LQGMetric.exhaustK_subset ⊤ n) f.1) '' D n,
    countable_iUnion fun n => (hDc n).image _, fun φ hφ => ?_, fun Y hY φ hφ => ?_⟩
  · obtain ⟨n, f, -, rfl⟩ := mem_iUnion.1 hφ
    exact fun z => f.2 z
  obtain ⟨n, hn⟩ := LQGMetric.exists_exhaustK_superset ⊤ φ.hasCompactSupport.isCompact φ.tsupport_subset
  let ψ : 𝓓^{⊤}_{LQGMetric.exhaustK ⊤ n}(ℂ, ℝ) :=
    ⟨φ, φ.contDiff, fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hn h)⟩
  have hψ : TestFunction.ofSupportedIn (LQGMetric.exhaustK_subset ⊤ n) ψ = φ := by ext; rfl
  have hc : Continuous fun g : S n => Y (TestFunction.ofSupportedIn (LQGMetric.exhaustK_subset ⊤ n) g.1) :=
    (map_continuous Y).comp
      ((TestFunction.ofSupportedInCLM ℝ (LQGMetric.exhaustK_subset ⊤ n)).continuous.comp continuous_subtype_val)
  have h2 := Continuous.ext_on (hDd n) hc continuous_const (g := fun _ => (0 : ℝ)) fun g hg =>
    hY _ (mem_iUnion.2 ⟨n, g, hg, rfl⟩)
  have h3 := congrFun h2 ⟨ψ, fun z => hφ z⟩
  rwa [hψ] at h3

/-- Almost surely the lateral field vanishes on every radial test. -/
lemma ae_all : ∀ᵐ Y ∂gaussField ⊤ latC, ∀ φ : PlaneTest, Radial φ → Y φ = 0 := by
  obtain ⟨D, hDc, hDr, hD⟩ := exists_radial_family
  have h1 : ∀ᵐ Y ∂gaussField ⊤ latC, ∀ φ ∈ D, Y φ = 0 :=
    (ae_ball_iff hDc).2 fun φ hφ => ae_zero φ (hDr φ hφ)
  filter_upwards [h1] with Y hY
  exact hD Y hY

end MoT.Pf.S17_N17_5g
