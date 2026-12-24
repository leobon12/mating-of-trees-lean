import Mathlib
import QuantumZipper.Proofs.Probability.BMExistence

/-!
# 2.C9: the words

`largeSum J x ε v`: the sum of the sizes `x w > ε` at the labels `w ≤ v` of `J`.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped NNReal

namespace MoT.S02C9

/-- The sum of the sizes `x w` larger than `ε` at the labels `w ≤ v` which belong to `J`. -/
def largeSum (J : Set ℝ≥0) (x : ℝ≥0 → ℝ) (ε : ℝ) (v : ℝ≥0) : ℝ := ∑' w : {w // w ∈ J ∧ w ≤ v ∧ ε < x w}, x w

end MoT.S02C9
