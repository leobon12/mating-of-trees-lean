import MoT.SfcConeDef
import MoT.SrfCut

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S19

open MoT MoT.Sfc

variable {Ω : Type} [MeasurableSpace Ω]

/-- **19.N19.3, the order of the chain.** The order of the blocks by the time along the left wall of the half (the order of
`CutData.Of` for one bead, hence of `halfChain` of N19.1) is the order in which the outward curve opens them. The walls
`fun s => walk (γ ^ 2) η t (e.select s.opp s)` are `halfWalls e` of N19.1: the future keeps the colours, the past exchanges
them. -/
theorem n19_3_order (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (t : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (p p' : Piece),
        IsPiece planeRegion (fun s => walk (γ ^ 2) η t (e.select s.opp s)) p →
        IsPiece planeRegion (fun s => walk (γ ^ 2) η t (e.select s.opp s)) p' →
        IsComp (onSphere (win (halfImage η t e))) p.U → IsComp (onSphere (win (halfImage η t e))) p'.U →
        p.U ≠ p'.U →
        (p.a .left < p'.a .left ↔ (outward η t e).firstIn p.U < (outward η t e).firstIn p'.U) := by
  sorry

end MoT.S19
