import MoT.POIAA

/-!
# 27.U3a, part A: a conditional law of a random measure, from Laplace functionals

`exists_kernel`: let `B` be a random measure. If on every event of `(C, M)` the test `e^{-B(F)}` has the same integral as a function of `M`, then this holds
for every test of `B` ("`B` is independent of `C` given `M`"). No space need be standard Borel.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace MoT.S27UC

open MoT.POIA

section

variable {Ω 𝓒 𝓜 E : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓒] [MeasurableSpace 𝓜] [MeasurableSpace E] {P : Measure Ω} [IsFiniteMeasure P]

omit [IsFiniteMeasure P] in
theorem lint_wd {X : Type*} [MeasurableSpace X] {g : Ω → ℝ≥0∞} {b : Ω → X} {u : X → ℝ≥0∞} (hg : AEMeasurable g P) (hb : AEMeasurable b P)
    (hu : Measurable u) : ∫⁻ x, u (b x) ∂P.withDensity g = ∫⁻ x, g x * u (b x) ∂P :=
  lintegral_withDensity_eq_lintegral_mul₀ hg (hu.comp_aemeasurable hb)

/-- The conditional expectation of `g ≥ 0` given `M`, as a function of `M`; no integrability. -/
theorem exists_mean {M : Ω → 𝓜} (hM : AEMeasurable M P) {g : Ω → ℝ≥0∞} (hg : AEMeasurable g P) :
    ∃ k : 𝓜 → ℝ≥0∞, Measurable k ∧ ∀ H : 𝓜 → ℝ≥0∞, Measurable H → ∫⁻ x, g x * H (M x) ∂P = ∫⁻ x, k (M x) * H (M x) ∂P := by
  set ν := (P.withDensity g).map M with hν
  have hM' : AEMeasurable M (P.withDensity g) := hM.mono_ac (withDensity_absolutelyContinuous _ _)
  have hac : ν ≪ P.map M := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [Measure.map_apply_of_aemeasurable hM hs] at h0
    rw [hν, Measure.map_apply_of_aemeasurable hM' hs]
    exact withDensity_absolutelyContinuous _ _ h0
  have hs : SFinite ν := by rw [hν]; infer_instance
  refine ⟨ν.rnDeriv (P.map M), Measure.measurable_rnDeriv _ _, fun H hH => ?_⟩
  have h1 : ∫⁻ x, g x * H (M x) ∂P = ∫⁻ m, H m ∂ν := by
    rw [hν, lintegral_map' hH.aemeasurable hM', lint_wd hg hM hH]
  rw [h1, ← Measure.withDensity_rnDeriv_eq _ _ hac, lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _) hH,
    Measure.withDensity_rnDeriv_eq _ _ hac, lintegral_map' ((Measure.measurable_rnDeriv _ _).mul hH).aemeasurable hM]
  rfl

theorem exists_kernel {C : Ω → 𝓒} {M : Ω → 𝓜} {B : Ω → Measure E} (hC : AEMeasurable C P) (hM : AEMeasurable M P) (hB : AEMeasurable B P)
    (h : ∀ F : E → ℝ≥0∞, Measurable F → ∃ G : 𝓜 → ℝ≥0∞, Measurable G ∧ ∀ S, MeasurableSet S → ∀ H : 𝓜 → ℝ≥0∞, Measurable H →
      ∫⁻ x in C ⁻¹' S, nexp (∫⁻ e, F e ∂B x) * H (M x) ∂P = ∫⁻ x in C ⁻¹' S, G (M x) * H (M x) ∂P)
    {f : Measure E → ℝ≥0∞} (hf : Measurable f) :
    ∃ k : 𝓜 → ℝ≥0∞, Measurable k ∧ ∀ S, MeasurableSet S → ∫⁻ x in C ⁻¹' S, f (B x) ∂P = ∫⁻ x in C ⁻¹' S, k (M x) ∂P := by
  obtain ⟨k, hk, hkm⟩ := exists_mean hM (hf.comp_aemeasurable hB)
  refine ⟨k, hk, fun S hS => ?_⟩
  have hSm : NullMeasurableSet (C ⁻¹' S) P := hC.nullMeasurableSet_preimage hS
  have hind : ∀ u : Ω → ℝ≥0∞, ∫⁻ x in C ⁻¹' S, u x ∂P = ∫⁻ x, (C ⁻¹' S).indicator (fun _ => 1) x * u x ∂P := fun u => by
    rw [← lintegral_indicator₀ hSm]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ C ⁻¹' S <;> simp [hx]
  obtain ⟨r, hr, hrm⟩ := exists_mean hM (aemeasurable_const.indicator₀ hSm : AEMeasurable ((C ⁻¹' S).indicator fun _ => (1 : ℝ≥0∞)) P)
  have hrM : AEMeasurable (fun x => r (M x)) P := hr.comp_aemeasurable hM
  have hrf : ∫⁻ x, r (M x) ∂P ≠ ⊤ := by
    have h1 := hrm 1 measurable_one
    simp only [Pi.one_apply, mul_one] at h1
    rw [← h1, lintegral_indicator₀ hSm, setLIntegral_one]
    exact measure_ne_top _ _
  have hB' : AEMeasurable B (P.withDensity fun x => r (M x)) := hB.mono_ac (withDensity_absolutelyContinuous _ _)
  have hfin : IsFiniteMeasure (P.withDensity fun x => r (M x)) := isFiniteMeasure_withDensity hrf
  have key : (P.restrict (C ⁻¹' S)).map B = (P.withDensity fun x => r (M x)).map B := by
    refine ext_measure fun F hF => ?_
    have hN : Measurable fun n : Measure E => nexp (∫⁻ x, F x ∂n) := measurable_nexp.comp (Measure.measurable_lintegral hF)
    obtain ⟨G, hG, hGm⟩ := h F hF
    rw [lintegral_map' hN.aemeasurable hB.restrict, lintegral_map' hN.aemeasurable hB',
      lint_wd hrM hB hN]
    have h1 := hGm S hS 1 measurable_one
    have h2 := hGm univ MeasurableSet.univ r hr
    simp only [Pi.one_apply, mul_one] at h1
    simp only [preimage_univ, Measure.restrict_univ] at h2
    rw [h1, hind, hrm G hG]
    refine Eq.trans ?_ (h2.symm.trans ?_) <;> exact lintegral_congr fun x => mul_comm _ _
  rw [hind fun x => k (M x), hrm k hk]
  have e1 : ∫⁻ x in C ⁻¹' S, f (B x) ∂P = ∫⁻ n, f n ∂(P.restrict (C ⁻¹' S)).map B := (lintegral_map' hf.aemeasurable hB.restrict).symm
  rw [e1, key, lintegral_map' hf.aemeasurable hB', lint_wd hrM hB hf]
  have h3 := hkm r hr
  refine Eq.trans ?_ (h3.trans ?_) <;> exact lintegral_congr fun x => mul_comm _ _

end

end MoT.S27UC
