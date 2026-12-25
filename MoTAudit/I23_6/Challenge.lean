import MoTAudit.DefsN23

/-! # Mating of trees, statement 23.6 (challenge)

The statement is copied word for word from `MoT/Num/N23_6.lean`; only its name is changed. It stands in the namespace of its
source, so that every name in it is resolved as there. `MoTAudit/DefsN23.lean` imports Mathlib only and copies, under their
own names, the declarations which the statement uses. The comparator checks that each of them is identical to the one the
proof is checked against.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open IGBlueprint

namespace MoT.N23

/-- **Proposition 23.6.** There is a pair of Minkowski lengths, and it determines the curve up to rotation. -/
theorem _root_.MoTAudit.item_23_6 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ H : Contour → ℝ → ℝ × ℝ, IsContentPair γ H ∧
      ∃ G : (ℝ → ℝ × ℝ) → Contour, Measurable G ∧ ∀ᵐ c ∂Sfc.curveLaw γ, ∃ θ : ℝ, c = Sfc.rotate θ (G (H c)) := by
  sorry

end MoT.N23
