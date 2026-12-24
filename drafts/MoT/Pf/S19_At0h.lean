import MoT.Pf.S19_At0
import MoT.Pf.S19_N19_3l

/-!
# Proposition 19.1: the fields of the blocks of a half at time `0`

`halfFields` is the statement of `MoT.Pf.S19_main.halfFields`, with `WalkArc` as the only premise. It is
`MoT.Pf.S19_N19_3.halfFields_of`, whose two premises are the order of the blocks at time `0` (`S19_At0.order`) and the
chart of a block (19.N19.8, `S19_At0.marks`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_At0

open MoT MoT.Sfc MoT.Anc MoT.S19

variable {Ω : Type} [MeasurableSpace Ω]

/-- **19.N19.3**: at time `0` the fields of the blocks of each half, in their order, are the chain of that half of the
cut along the two root walks. -/
theorem halfFields (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (hArc : MoT.Pf.S19_N19_4.WalkArc γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (r : RawChain (Dec hWin 1)), IsHalf γ (h x) η 0 e r →
        plainBeads γ (forget r) = halfChain γ e (rootWalls γ (h x) η) :=
  MoT.Pf.S19_N19_3.halfFields_of γ hγ P h ξ hC (order γ hγ P h ξ hC hArc) (marks γ hγ P h ξ hC)

end MoT.Pf.S19_At0
