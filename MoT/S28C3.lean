import MoT.S28C1
import MoT.S28C3B

/-!
# Piece 28.C3: every component of the complement lies outside the left wall, outside the right wall, or between them

Text 42-general.tex, lines 129 to 146.
`components_of_shape` is the deterministic form, for every curve with `WallShape`. The almost sure form
takes `WallShape` from 28.C1 (`S28C1.walls`, first clause).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C3

open MoT.For MoT.S28C1

/-- **28.C3 for one curve** with the shape `WallShape`: the three clauses of `components`. -/
theorem components_of_shape {c : Curve} (h : WallShape c) :
      (∀ s U, Outer c s U ↔ ∃ p, IsPiece half (extWalls s fun _ => c) p ∧ p.U = U) ∧
      (∀ U, IsComp (half \ c.trace) U →
        (Outer c .left U ∨ Outer c .right U ∨ ∃ p, IsPiece half (wall c) p ∧ U ⊆ p.U) ∧ ¬ (Outer c .left U ∧ Outer c .right U) ∧
        ∀ p, IsPiece half (wall c) p → U ⊆ p.U → (∀ s, ¬ Outer c s U) ∧ ∀ p', IsPiece half (wall c) p' → U ⊆ p'.U → p'.U = p.U) ∧
      ∀ p, IsPiece half (wall c) p → ∀ U ⊆ p.U,
        (IsComp (half \ c.trace) U ↔ IsComp (half \ (pieceRead p c).trace) (half ∩ p.F ⁻¹' U)) :=
  ⟨outer_piece h, fun _ hU => kinds h hU, fun _ hp _ hU => inner h hp hU⟩

/-- **28.C3. Left and right of the curve** (text lines 129 to 146). Almost surely, for `c = SLE_K(ρ₁;ρ₂)`:
1. the components outside the wall of side `s` are exactly the pieces between the ray `s` and this wall;
2. every component of the complement of `c` is of exactly one of three kinds: outside on the left, outside on the right, or inside
   exactly one piece `p` between the walls;
3. inside a piece `p` the components are, in the chart, those of the critical chord `pieceRead p c` (so "left" and "right" of it are the two
   sides of 27.3).
That the walls are measurable functions of the curve is in `S28C1.walls`. -/
theorem components (γ ρ₁ ρ₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂,
      (∀ s U, Outer c s U ↔ ∃ p, IsPiece half (extWalls s fun _ => c) p ∧ p.U = U) ∧
      (∀ U, IsComp (half \ c.trace) U →
        (Outer c .left U ∨ Outer c .right U ∨ ∃ p, IsPiece half (wall c) p ∧ U ⊆ p.U) ∧ ¬ (Outer c .left U ∧ Outer c .right U) ∧
        ∀ p, IsPiece half (wall c) p → U ⊆ p.U → (∀ s, ¬ Outer c s U) ∧ ∀ p', IsPiece half (wall c) p' → U ⊆ p'.U → p'.U = p.U) ∧
      ∀ p, IsPiece half (wall c) p → ∀ U ⊆ p.U,
        (IsComp (half \ c.trace) U ↔ IsComp (half \ (pieceRead p c).trace) (half ∩ p.F ⁻¹' U)) := by
  filter_upwards [(S28C1.walls γ ρ₁ ρ₂ hγ h₁ h₂).1] with c h using components_of_shape h

end MoT.S28C3
