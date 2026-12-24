import MoT.S28C5D
import MoT.S28C4I

/-!
# Piece 28.C5: the three cut chains give back the decorated wedge

Text 42-general.tex, lines 168 to 194.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C5

open MoT.For MoT.Sk28 MoT.S28C1

/-- **28.C5. The inverse of the two cuts** (text lines 168 to 194). A wedge carries in each bead an independent counterflow line
`SLE_K(ρ₁; ρ₂)`, `K = 16/γ²`. The part on the left of the left wall, the middle with its traversals, and the part on the right of the right
wall, each as a chain of surfaces, determine the decorated wedge: it is a Borel function of the three, almost surely. -/
theorem three_chains_determine (γ ρ₁ ρ₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    Recovers (counterWedge γ ρ₁ ρ₂) (fun r => (exterior γ .left r, beads γ (mid γ r), exterior γ .right r)) (beads γ) :=
  recovers_of_law hγ h₁ h₂ (S28C4.joint hγ h₁ h₂)

end MoT.S28C5
