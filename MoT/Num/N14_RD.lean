import MoT.SrfLaws
import IGBlueprint.Lib.N2_3Restrict

/-! # Adding an independent Gaussian constant to a Gaussian field adds the variance to the covariance (for `N14_R`) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open IGBlueprint

namespace MoT.N14

theorem isGaussField_add_const {V : Window} {G : ℂ → ℂ → ℝ} {P : Measure (Fld V)} (hP : IsGaussField V G P) (v : ℝ≥0)
    (k : Fld V) (hk : ∀ φ : Test V, k φ = ∫ z, φ z) (hmeas : Measurable fun p : Fld V × ℝ => p.1 + p.2 • k)
    (hφ : ∀ φ : Test V, Integrable fun z => φ z)
    (hG : ∀ φ : Test V, Integrable (fun p : ℂ × ℂ => G p.1 p.2 * φ p.1 * φ p.2) (volume.prod volume)) :
    IsGaussField V (fun z w => G z w + v) ((P.prod (gaussianReal 0 v)).map fun p => p.1 + p.2 • k) := by
  have := hP.1
  refine ⟨⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ]⟩, fun φ => ?_⟩
  have hcis : Continuous cis := by
    unfold cis; fun_prop
  have hev : Measurable fun h : Fld V => h φ := (IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id) φ
  rw [integral_map hmeas.aemeasurable (by
    exact (hcis.measurable.comp hev).aestronglyMeasurable)]
  have hsplit : (fun p : Fld V × ℝ => cis ((p.1 + p.2 • k) φ)) =
      fun p => cis (p.1 φ) * Complex.exp (((∫ z, φ z : ℝ) : ℂ) * (p.2 : ℂ) * Complex.I) := by
    funext p
    have : (p.1 + p.2 • k) φ = p.1 φ + p.2 * ∫ z, φ z := by
      rw [← hk φ]; rfl
    rw [this]
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsplit, integral_prod_mul (μ := P) (ν := gaussianReal 0 v) (fun h : Fld V => cis (h φ))
    (fun x : ℝ => Complex.exp (((∫ z, φ z : ℝ) : ℂ) * (x : ℂ) * Complex.I)), hP.2 φ]
  have hg := charFun_gaussianReal (μ := 0) (v := v) (∫ z, φ z)
  rw [charFun_apply_real] at hg
  rw [hg]
  have hvar : ∫ z, ∫ w, (G z w + v) * φ z * φ w = (∫ z, ∫ w, G z w * φ z * φ w) + v * (∫ z, φ z) ^ 2 := by
    have hc : Integrable (fun p : ℂ × ℂ => (v : ℝ) * (φ p.1 * φ p.2)) (volume.prod volume) :=
      ((hφ φ).mul_prod (hφ φ)).const_mul _
    have e : (fun p : ℂ × ℂ => (G p.1 p.2 + v) * φ p.1 * φ p.2) =
        fun p => G p.1 p.2 * φ p.1 * φ p.2 + (v : ℝ) * (φ p.1 * φ p.2) := by
      funext p; ring
    have hs : Integrable (fun p : ℂ × ℂ => (G p.1 p.2 + v) * φ p.1 * φ p.2) (volume.prod volume) := by
      rw [e]; exact (hG φ).add hc
    rw [integral_integral (f := fun z w => (G z w + v) * φ z * φ w) hs,
      integral_integral (f := fun z w => G z w * φ z * φ w) (hG φ), e, integral_add (hG φ) hc, integral_const_mul,
      integral_prod_mul (fun z => φ z) (fun w => φ w), sq]
  unfold charGaussian
  rw [hvar, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end MoT.N14
