import MoT.Num.N14_RD
import InteractingSLE.GFF.PushforwardLaw

/-! # Gaussian fields: uniqueness of the law, restriction, change of the covariance outside the window (for `N14_R`) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open IGBlueprint

namespace MoT.N14

theorem isGaussField_unique {V : Window} {G : ℂ → ℂ → ℝ} {P Q : Measure (Fld V)} (h1 : IsGaussField V G P)
    (h2 : IsGaussField V G Q) : P = Q := by
  have := h1.1
  have := h2.1
  refine InteractingSLE.RandomTest.ext_of_integral_cexp_rat fun s c => ?_
  have e : ∀ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) = cis x := fun x => by
    rw [cis, mul_comm]
  simp only [e]
  exact (h1.2 _).trans (h2.2 _).symm

theorem isGaussField_restrict {U V : Window} (hVU : V ≤ U) {G : ℂ → ℂ → ℝ} {P : Measure (Fld U)} (hP : IsGaussField U G P) :
    IsGaussField V G (P.map (restrictField V)) := by
  have := hP.1
  have hm := IGBlueprint.Lib.N2_3R.measurable_restrictField hVU
  refine ⟨⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩, fun φ => ?_⟩
  have hcis : Continuous cis := by
    unfold cis; fun_prop
  have hev : Measurable fun h : Fld V => h φ := (IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id) φ
  have hval : ∀ z, asTest U φ z = φ z := fun z => by
    rw [IGBlueprint.Lib.N2_3R.asTest_eq hVU]
    simp [IGBlueprint.Lib.N2_3R.incl, TestFunction.monoCLM_apply, hVU]
  rw [integral_map hm.aemeasurable (by exact (hcis.measurable.comp hev).aestronglyMeasurable)]
  simp_rw [IGBlueprint.Lib.N2_3R.restrictField_apply hVU]
  rw [hP.2 (asTest U φ)]
  simp_rw [hval]

theorem isGaussField_congr {V : Window} {G G' : ℂ → ℂ → ℝ} {P : Measure (Fld V)} (hP : IsGaussField V G P)
    (h : ∀ z ∈ points V, ∀ w ∈ points V, G z w = G' z w) : IsGaussField V G' P := by
  refine ⟨hP.1, fun φ => ?_⟩
  have h0 : ∀ z ∉ points V, φ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
  have e : (fun z => ∫ w, G' z w * φ z * φ w) = fun z => ∫ w, G z w * φ z * φ w := by
    funext z
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases hz : z ∈ points V
    · by_cases hw : w ∈ points V
      · simp only [h z hz w hw]
      · simp [h0 w hw]
    · simp [h0 z hz]
  rw [e]
  exact hP.2 φ

end MoT.N14
