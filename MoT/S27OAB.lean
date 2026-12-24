import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S17CutData
import IGBlueprint.S76QuantumData
import MoT.LevTreeDef

/-!
# Piece 27.O1, part B: such a homeomorphism keeps the order of the circles (deterministic)

`Match x x' Θ E`: `Θ` maps the looptree of `x` to that of `x'`, the initial point to the initial point, the circle of `r` onto the circle of `E r`, and
keeps the direction of the circles. `Stack x`: of two jumps `r < t` with the same line coordinate and `t` not on the circle of `r`, there is a
circle which contains both, `t` strictly lower. Then `E` is increasing (`Match.order`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Classical

namespace MoT.S27OA

open MoT.Lev

variable {x x' : ℝ≥0 → ℝ} {r t a : ℝ≥0} {u u' : ℝ} {E : ℝ≥0 → ℝ≥0} {Θ : Looptree x ≃ₜ Looptree x'}

/-- The stack property. -/
def Stack (x : ℝ≥0 → ℝ) : Prop := ∀ r ∈ jumps x, ∀ t ∈ jumps x, r < t →
  lineCoord x r < lineCoord x t ∨ 0 < height x r t ∨ ∃ a ∈ jumps x, a < r ∧ 0 < height x a t ∧ height x a t < height x a r

end MoT.S27OA
