import MoT.S27CDDDef
import MoT.Sk22Join

/-! # Definitions and lemmas for `S27CD` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27CD

open MoT.For MoT.Lev MoT.Sfc MoT.Sk26 MoT.Sk26t

variable {γ : ℝ}

/-- The path of the half is a planar Brownian motion. -/
theorem exists_bm (hγ : γ ∈ Ioo (√2) 2) : ∃ σ : ℝ, 0 < σ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      IsPlanarBM σ (Sk26t.corr γ) (fun t x => futPath γ (h x) (quantumCurve γ (h x) (ξ x)) t) P := by
  have h0 := pos_range hγ
  have hc := corr_pos hγ
  obtain ⟨v, hv, H⟩ := MoT.Sk22.join1_10 γ h0
  refine ⟨1 * √v⁻¹, by positivity, fun P h ξ hC => ?_⟩
  have h3 := (H P h ξ hC).1.rescale (v := v⁻¹) (by positivity)
  rw [(correlation_mem h0).1] at h3
  simp only [mul_inv_cancel_left₀ hv.ne'] at h3
  exact S31B1.planar_of_pair h3 (abs_le.2 ⟨by linarith [hc.1], hc.2.le⟩)

/-- The product space with the two projections is a coupling. -/
theorem canonical {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : Coupled γ P h ξ) :
    Coupled γ ((coneField γ (4 - γ ^ 2)).prod (curveLaw γ)) Prod.fst Prod.snd := by
  have := hC.prob
  have h1 : IsProbabilityMeasure (coneField γ (4 - γ ^ 2)) := hC.field.2 ▸ (Measure.isProbabilityMeasure_map_iff hC.field.1).2 inferInstance
  have h2 : IsProbabilityMeasure (curveLaw γ) := hC.curve.2 ▸ (Measure.isProbabilityMeasure_map_iff hC.curve.1).2 inferInstance
  exact ⟨inferInstance, ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩, ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩,
    indepFun_prod measurable_id measurable_id⟩

end MoT.S27CD
