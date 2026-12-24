import MoT.Sk28Join

/-! # Definitions and lemmas for `ZipItems` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Zip

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}
  {F : (e : Side) → Ω → For.Forest γ e.opp}

/-! ## DMS 1.18 -/

/-- **Theorem 31.1, last sentence; DMS 1.18, first assertion**: the full sides are independent singly forested wedges of weight `k - 2`,
as records (exterior, forest) and as surfaces. Derived from Theorem 28.1. -/
theorem thm31_1_sides (hγ : Range γ) (H : Setting γ P h c) :
    HasLawOn P (fun ω => ((For.exterior γ .left (one (h ω, c ω)), forestOf γ (h ω, c ω) .left),
        (For.exterior γ .right (one (h ω, c ω)), forestOf γ (h ω, c ω) .right)))
      (((wedge γ (γ ^ 2 - 2)).prod (For.forestLaw γ .left)).prod ((wedge γ (γ ^ 2 - 2)).prod (For.forestLaw γ .right))) ∧
    HasLawOn P (fun ω => (For.fullSide γ (one (h ω, c ω)) .left, For.fullSide γ (one (h ω, c ω)) .right))
      ((For.forestedWedge γ (γ ^ 2 - 2) .left).prod (For.forestedWedge γ (γ ^ 2 - 2) .right)) := by
  obtain ⟨h0, h1, h2⟩ := sq_range hγ
  have hc : crit (dual (γ ^ 2)) ≤ 0 := by
    have := (ctr_range hγ).2; unfold ctr at this; unfold crit; linarith
  have hW : For.sideW γ 0 = γ ^ 2 - 2 := by unfold For.sideW; ring
  have hw : For.wedge₀ γ (γ ^ 2 - 2) = wedge γ (γ ^ 2 - 2) := ite_eq_right (by linarith : ¬ γ ^ 2 - 2 = 0)
  have h3 := HasLawOn.trans' (one_law hγ H) (MoT.Sk28.join28_1_forest γ 0 0 hγ hc hc).2.2.1
  rw [hW, hw] at h3
  refine ⟨h3, ?_⟩
  have h4 : HasLawOn (((wedge γ (γ ^ 2 - 2)).prod (For.forestLaw γ .left)).prod ((wedge γ (γ ^ 2 - 2)).prod (For.forestLaw γ .right)))
      (Prod.map (For.forested (γ := γ) (s := .left)) (For.forested (γ := γ) (s := .right)))
      ((For.forestedWedge γ (γ ^ 2 - 2) .left).prod (For.forestedWedge γ (γ ^ 2 - 2) .right)) := by
    refine ⟨(For.measurable_forested.prodMap For.measurable_forested).aemeasurable, ?_⟩
    rw [← Measure.map_prod_map _ _ For.measurable_forested For.measurable_forested]
    unfold For.forestedWedge
    rw [hw]
  exact HasLawOn.trans' h3 h4

end MoT.Zip
