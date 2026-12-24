import MoT.S25BRAC
import MoT.Sk25Join

/-!
# 25.4: the words of the statement

`paper/proof.tex`, lines 13044 to 13052 (label `l:windside`). The inserted loop is `rootFill K s u` with `u` of the law `s.rootLaw K`, in the chart of the component,
root at `∞` (`MoT.Sk25.IsSwallowed.filled`); `s` is the side of the passive force and `K = 16/γ²`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num

open MoT.Sk25

/-- **The loop `A` of side `s` visits the boundary points `x i` once each, and in order from the root `∞`**: clockwise, that is with decreasing real
coordinate, for the right force; counterclockwise for the left force. -/
def VisitsInOrder (s : Side) (A : Curve) {n : ℕ} (x : Fin n → ℝ) : Prop :=
  (∀ i, ∃! t, t ∈ A.times (realPt (x i))) ∧
    ∀ i j, x i < x j → s.select (A.precedes (realPt (x i)) (realPt (x j))) (A.precedes (realPt (x j)) (realPt (x i)))

end MoT.Num
