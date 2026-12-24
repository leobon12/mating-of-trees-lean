import MoT.AncItems

/-! # DMS 1.2 (welding and cutting for quantum wedges) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

/-- **DMS 1.2**, text Theorem 15.4. "For any `W₁, W₂ > 0` cut `W_{W₁+W₂}` from opening to closing by an
independent `SLE_k(W₁-2; W₂-2)` … The two sides, in order from left to right, have law
`W_{W₁} ⊗ W_{W₂}`."

Qualifications (`paper/README.md`): all positive weights, with a thin ambient wedge (independent
curves in the beads, given the wedge) and the critical weight; each side is the *entire ordered chain*
of its components, since a thin side of a thick wedge has infinitely many components. -/
theorem item1_2 (γ W₁ W₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    HasLawOn (cutWedge γ W₁ W₂) (fun r => (sector γ 0 r, sector γ 1 r))
      ((wedge γ W₁).prod (wedge γ W₂)) :=
  MoT.Anc.item1_2_of γ W₁ W₂ hγ h₁ h₂

end MoT
