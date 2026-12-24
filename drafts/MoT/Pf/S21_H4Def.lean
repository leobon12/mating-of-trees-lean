import MoT.SfcTree

/-!
# 21.H4: chains of links of the two trees (definitions)

`docs/reading/sections-21-22.md`, node H4. A link is `s ∼_i t` for one of the two contours, with both times in a set `I`
("using only times of that half").
-/

set_option autoImplicit false
noncomputable section

open Set
open IGBlueprint (Side)
open MoT.Sfc (coord treeRel)

namespace MoT.Pf.S21_H4

/-- One link: `s, t ∈ I` and `s ∼_i t` for a colour `i` of the contour pair `z`. -/
def link (z : C(ℝ, ℝ × ℝ)) (I : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ I ∧ p.2 ∈ I ∧ ∃ i : Side, p ∈ treeRel fun u => coord i (z u)}

/-- `s` and `t` are joined by a chain of at most `n` links. -/
def chain (z : C(ℝ, ℝ × ℝ)) (I : Set ℝ) : ℕ → Set (ℝ × ℝ)
  | 0 => {p | p.1 ∈ I ∧ p.1 = p.2}
  | n + 1 => chain z I n ∪ {p | ∃ t, (p.1, t) ∈ chain z I n ∧ (t, p.2) ∈ link z I}

/-- "Linked by a finite chain". -/
def linkRel (z : C(ℝ, ℝ × ℝ)) (I : Set ℝ) : Set (ℝ × ℝ) := ⋃ n, chain z I n

end MoT.Pf.S21_H4
