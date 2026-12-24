import MoT.SfcLength

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Sfc

/-- `GoodWalks.ends`, `GoodWalks.common` and `GoodWalks.simple` for the walk of colour `i` at the time `t`. -/
def WalkLength (γ : ℝ) (h : PlaneField) (c : Contour) (t : ℝ) (i : Side) : Prop :=
  let A := walk (γ ^ 2) c t i
  let ν := wallLen γ h A
  (A.start = pt (c.η t) ∧ A.finish = pole ∧ A.times pole = {1}) ∧
  (IsCommonLength γ h A ν ∧ (∀ a, ν {a} = 0) ∧ (∀ a b, 0 ≤ a → a < b → b ≤ 1 → 0 < ν (Ioo a b)) ∧
    (∀ b < 1, ν (Iic b) < ⊤) ∧ ν univ = ⊤) ∧
  ν {a ∈ unitInterval | A.run a ∈ A.multiple} = 0

end MoT.Sfc
