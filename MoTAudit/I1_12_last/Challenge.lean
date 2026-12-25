import MoTAudit.DefsN23

/-! # Mating of trees, statement 1.12, last sentence (challenge)

The statement is copied word for word from `MoT/Num/N23_6Remark.lean`; only its name is changed. It stands in the namespace
of its source, so that every name in it is resolved as there. `MoTAudit/DefsN23.lean` imports Mathlib only and copies, under
their own names, the declarations which the statement uses. The comparator checks that each of them is identical to the one
the proof is checked against.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal
open IGBlueprint

namespace MoT.N23

/-- **Remark 1.12, last sentence.** Let `c` be the whole-plane space-filling `SLE_{κ'}` from `∞` to `∞`, `κ' = 16/γ² > 4`, with Lebesgue area as
time and `0` at time `0`. There is a Euclidean analogue `H` of the pair `(L, R)`, and the curve can be recovered from it, up to a rotation
about `0`.

*In Lean:* 1. There is a pair `H` of Minkowski lengths (`IsContentPair`): a Borel function of the curve, almost surely continuous in the time,
whose two values at each fixed time are almost surely the net Minkowski contents, of dimension `1 + 2/κ'`, of the left and of the right
frontier ray. 2. For every such pair one Borel function `G` of the pair gives almost surely the curve, up to a rotation.

*Differences from the paper.* The remark speaks of a Euclidean domain; here it is the whole plane, the case of the theorem of Holden and
Sun. The rotation is not mentioned in the remark. It cannot be left out: contents, and the law of the curve, do not change
under a rotation. -/
theorem _root_.MoTAudit.item_1_12_last (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    (∃ H : Contour → ℝ → ℝ × ℝ, IsContentPair γ H) ∧
      ∀ H : Contour → ℝ → ℝ × ℝ, IsContentPair γ H →
        ∃ G : (ℝ → ℝ × ℝ) → Contour, Measurable G ∧ ∀ᵐ c ∂Sfc.curveLaw γ, ∃ θ : ℝ, c = Sfc.rotate θ (G (H c)) := by
  sorry

end MoT.N23
