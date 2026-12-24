import MoT.S27CDD
import MoT.Sk22Join

/-!
# 27.C4: the law of the two forests of the half

The law is computed once, on the space `PlaneField × Contour` with the product law
(`half_law`, part D). This gives the constant `κ`, which so depends on `γ` only. Every other sample is the image of this one under
`x ↦ (h x, ξ x)`: its clock is the one of the product space, because the count of the gaps (`GapClock`) determines the clock.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27CD

open MoT.For MoT.Lev MoT.Sfc MoT.Sk26 MoT.Sk27 MoT.Sk26t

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

/-- **27.C4, the law of the two forests.** -/
theorem n27_C4 : ∀ {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2),
    ∃ κ : ℝ≥0, 0 < κ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (σ : ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0),
      Sample γ σ P h ξ ℓ →
        HasLawOn P (fun x => halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x)) ((forestLaw γ .left).prod (forestLaw γ .right)) := by
  intro γ hγ
  by_cases hex : Coupled γ ((coneField γ (4 - γ ^ 2)).prod (curveLaw γ)) Prod.fst Prod.snd
  swap
  · exact ⟨1, one_pos, fun P h ξ σ ℓ hS => absurd (canonical hS.coupled) hex⟩
  obtain ⟨σ, hσ, H⟩ := exists_bm hγ
  obtain ⟨κ, hκ, ℓ₀, hg, hl⟩ := half_law hγ hσ hex (H _ _ _ hex)
  refine ⟨κ, hκ, fun {Ω} _ P h ξ σ' ℓ hS => ?_⟩
  have := hS.coupled.prob
  have hm : AEMeasurable (fun x => (h x, ξ x)) P := hS.coupled.field.1.prodMk hS.coupled.curve.1
  have hmap : P.map (fun x => (h x, ξ x)) = (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hS.coupled.field.1 hS.coupled.curve.1).1 hS.coupled.indep, hS.coupled.field.2, hS.coupled.curve.2]
  rw [← hmap] at hg hl
  have he : (fun x => halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x)) =ᵐ[P]
      (fun q : PlaneField × Contour => halfPair γ κ q.1 (quantumCurve γ q.1 q.2) (path ℓ₀ q)) ∘ fun x => (h x, ξ x) := by
    filter_upwards [ae_of_ae_map hm hg, hS.count] with x h1 h2
    show halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x) = halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ₀ (h x, ξ x))
    rw [S31B1.gapClock_unique h2 h1]
  refine ⟨(hl.1.comp_aemeasurable hm).congr he.symm, ?_⟩
  rw [Measure.map_congr he, ← AEMeasurable.map_map_of_aemeasurable hl.1 hm]
  exact hl.2

end MoT.S27CD
