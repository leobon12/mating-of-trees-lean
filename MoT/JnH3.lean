import MoT.Pf.S21_H2ord

/-!
# 19.N19.3, the order of the chain, from `MoT.Pf.S21_H2ord.orderAt`
-/

namespace MoT.JnH3

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
theorem n19_3_order : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Set.Ioo 0 2) (P : MeasureTheory.Measure Ω) (h : Ω → IGBlueprint.PlaneField) (ξ : Ω → IGBlueprint.Contour)
    (hC : MoT.Sfc.Coupled γ P h ξ) (t : ℝ),
    ∀ᵐ x ∂P, let η := MoT.Sfc.quantumCurve γ (h x) (ξ x)
      ∀ (e : IGBlueprint.Side) (p p' : Piece),
        IsPiece planeRegion (fun s => MoT.Sfc.walk (γ ^ 2) η t (e.select s.opp s)) p →
        IsPiece planeRegion (fun s => MoT.Sfc.walk (γ ^ 2) η t (e.select s.opp s)) p' →
        IGBlueprint.IsComp (IGBlueprint.onSphere (IGBlueprint.win (MoT.Sfc.halfImage η t e))) p.U → IGBlueprint.IsComp (IGBlueprint.onSphere (IGBlueprint.win (MoT.Sfc.halfImage η t e))) p'.U →
        p.U ≠ p'.U →
        (p.a .left < p'.a .left ↔ (MoT.Sfc.outward η t e).firstIn p.U < (MoT.Sfc.outward η t e).firstIn p'.U) := fun γ hγ P h ξ hC t => MoT.Pf.S21_H2ord.orderAt γ hγ P h ξ hC t

end MoT.JnH3
