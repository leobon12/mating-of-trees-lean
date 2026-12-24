import MoT.Pf.S17_N17_3b
import MoT.SrfOpen
import MoT.Anc_3_1
import MoT.Anc_3_text
import MoT.Anc_4_text

/-!
# N17.3, the facts on the lateral field and the radial process

The inputs of `S17_N17_3b`, taken from the statements of Sections 3 and 4 (`anc_3_1`, `anc_3_text_fields`,
`anc_4_text_level`, `anc_4_text_decay`, existence of the lateral field). Those are open, so what is proved here is reduced
to them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S17_N17_3c

open MoT.Pf.S17_N17_3b

/-- The pin of the lateral field of the plane, as the continuous part of the kernel. -/
def gC (z w : ℂ) : ℝ := Real.log (max ‖z‖ ‖w‖)

theorem cont_gC : Cont2 gC (points deletedPlane) := by
  unfold Cont2 gC
  refine ContinuousOn.log (by fun_prop) fun p hp => ?_
  have h1 : p.1 ≠ 0 := by
    have := hp.1
    rw [points_D] at this
    exact this
  exact (lt_of_lt_of_le (norm_pos_iff.2 h1) (le_max_left _ _)).ne'

theorem gauss_D (H : IsGaussField ⊤ latC (gaussField ⊤ latC)) :
    IsGaussField deletedPlane (bulkKer gC) ((gaussField ⊤ latC).map (restrictField deletedPlane)) := by
  have hm := IGBlueprint.Lib.N2_3R.measurable_restrictField (U := (⊤ : Window)) le_D
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, fun φ => ?_⟩
  have e : ∀ z, asTest (⊤ : Window) φ z = φ z := fun z => by
    rw [IGBlueprint.Lib.N2_3R.asTest_eq le_D]
    simp only [IGBlueprint.Lib.N2_3R.incl, TestFunction.monoCLM_apply, le_D, le_refl, and_self, ite_true]
  have hcis : Measurable fun k : Fld deletedPlane => cis (k φ) := by
    have h : Measurable fun k : Fld deletedPlane => k φ := IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id φ
    unfold cis
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h).mul_const _)
  rw [integral_map hm.aemeasurable hcis.aestronglyMeasurable]
  simp only [IGBlueprint.Lib.N2_3R.restrictField_apply le_D]
  rw [H.2]
  simp only [e]
  rfl

theorem inputs {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : Inputs γ := by
  have H31 := anc_3_1 hγ
  have hmeas : Measurable (qArea γ : Fld deletedPlane → Measure ℂ) := H31.2.2.1 deletedPlane
  have hgauss := gaussField_spec (U := ⊤) (G := latC) exists_latC
  have hres := IGBlueprint.Lib.N2_3R.measurable_restrictField (U := (⊤ : Window)) le_D
  have hloc : LocGFF deletedPlane ((gaussField ⊤ latC).map (restrictField deletedPlane)) := by
    have h := (anc_3_text_fields hγ).2.2.2.2.1.1
    have e : offMarks ![(0 : ℂ)] = deletedPlane := by
      unfold offMarks deletedPlane
      congr 2
      simp
    rwa [e] at h
  refine ⟨hmeas, ?_, ?_, ?_, ?_, ?_⟩
  · exact ae_of_ae_map hres.aemeasurable (H31.1 _ _ hloc)
  · intro N hN hND h0
    have h := H31.2.2.2.2.2.2.1 deletedPlane gC _ cont_gC (gauss_D hgauss) hloc N hND hN
    have hq : Measurable fun k : Fld deletedPlane => qArea γ k N := (Measure.measurable_coe hN).comp hmeas
    rw [setLIntegral_measure_zero _ _ h0, lintegral_map hq hres] at h
    exact (lintegral_eq_zero_iff (hq.comp hres)).1 h
  · obtain ⟨C, hC, h⟩ := H31.2.2.2.2.2.2.2.2.2.1 1 one_pos le_rfl
    exact ⟨C, hC, fun x => by simpa only [ENNReal.rpow_one] using h x⟩
  · refine (anc_4_text_decay (v := 1) (lam := γ) one_pos hγ.1).2 (coneDrift γ (4 - γ ^ 2)) ?_
    unfold coneDrift
    have h4 : 0 < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
    exact div_pos h4 (by linarith [hγ.1])
  · intro a
    have hd : 0 ≤ coneDrift γ (4 - γ ^ 2) := by
      unfold coneDrift
      have h4 : 0 ≤ 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
      exact div_nonneg h4 (by linarith [hγ.1])
    exact (anc_4_text_level Lat.cylinder hd a).2

end MoT.Pf.S17_N17_3c
