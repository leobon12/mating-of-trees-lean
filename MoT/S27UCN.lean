import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.Lib.N9_4Redraw
import IGBlueprint.S17Reversal
import IGBlueprint.S53Dual
import MoT.S27UCDef
import MoT.ZipItemsDef

/-!
# 27.U3a, part N: the sample on a standard Borel space

`exists_canon`: every coupling is, up to a null set, the image under one map `e` of a coupling on the space `PlaneField × C(ℝ,ℂ)`, which is standard Borel.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UC

open MoT.For MoT.Lev MoT.Sfc MoT.Sk26 MoT.Sk27

variable {γ : ℝ}

theorem ct_toF {c : Contour} (h : Continuous c.η) : ct (toF c) = c := by
  unfold toF ct; rw [dite_eq_left h]; rfl

theorem measurable_ct : Measurable ct := by
  refine measurable_comap_iff.2 (Measurable.prodMk (measurable_pi_iff.2 fun t => ?_) ?_)
  · exact (continuous_eval_const t).measurable
  · have : (fun f : C(ℝ, ℂ) => decide (Continuous (ct f).η)) = fun _ => true := funext fun f => decide_eq_true f.continuous
    show Measurable fun f : C(ℝ, ℂ) => decide (Continuous (ct f).η)
    rw [this]; exact measurable_const

theorem measurable_toF : Measurable toF := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have e : (fun c : Contour => toF c t) = fun c => if Continuous c.η then c.η t else 0 := by
    funext c
    unfold toF
    split_ifs <;> rfl
  rw [e]
  exact Measurable.ite Lib.N32_2Fin.meas_cont (Lib.N32_2Fin.meas_eval t) measurable_const

theorem exists_canon (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : Coupled γ P h ξ) :
    ∃ e : Ω → PlaneField × C(ℝ, ℂ), AEMeasurable e P ∧ Coupled γ (P.map e) Prod.fst (fun y => ct y.2) ∧
      ∀ᵐ x ∂P, (e x).1 = h x ∧ ct (e x).2 = ξ x := by
  have := hC.prob
  have hc : ∀ᵐ x ∂P, Continuous (ξ x).η := (Zip.HasLawOn.ae hC.curve (curveLaw_good hγ)).mono fun x hx => hx.1.1.1
  have he : AEMeasurable (fun x => (h x, toF (ξ x))) P := hC.field.1.prodMk (measurable_toF.comp_aemeasurable hC.curve.1)
  have hct : ∀ᵐ x ∂P, ct (toF (ξ x)) = ξ x := hc.mono fun x hx => ct_toF hx
  have hm : Measurable fun y : PlaneField × C(ℝ, ℂ) => ct y.2 := measurable_ct.comp measurable_snd
  have hfin : IsProbabilityMeasure (P.map fun x => (h x, toF (ξ x))) := (Measure.isProbabilityMeasure_map_iff he).2 inferInstance
  have e1 : (P.map fun x => (h x, toF (ξ x))).map Prod.fst = P.map h := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable he]; rfl
  have e2 : (P.map fun x => (h x, toF (ξ x))).map (fun y => ct y.2) = P.map ξ := by
    rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable he]
    exact Measure.map_congr hct
  have e3 : (P.map fun x => (h x, toF (ξ x))).map (fun y => (y.1, ct y.2)) = P.map fun x => (h x, ξ x) := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_fst.prodMk hm).aemeasurable he]
    exact Measure.map_congr (hct.mono fun x hx => Prod.ext rfl hx)
  refine ⟨_, he, ⟨hfin, ⟨measurable_fst.aemeasurable, e1.trans hC.field.2⟩, ⟨hm.aemeasurable, e2.trans hC.curve.2⟩, ?_⟩, hct.mono fun x hx => ⟨rfl, hx⟩⟩
  refine (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable hm.aemeasurable).2 ?_
  rw [e1, e2, e3]
  exact (indepFun_iff_map_prod_eq_prod_map_map hC.field.1 hC.curve.1).1 hC.indep

end MoT.S27UC
