import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N9_3_OneLaunch
import MoT.SfcTree

/-!
# 26.TrH, part A: tools for one curve

* `late_curve`, `late_links`: the curve of a bead which begins at the time `s` is a curve of the closed disk on `[0,ζ]`, and keeps the bound (F).
* `curve_zero`, `curve_const`, `curve_null`: the root, the constant ends, and the null set of boundary times of a timed disk.
* `mark_apply`, `exp_apply`: the paths `e` and `e_n`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TRH

open MoT.Sfc

/-! ## The paths -/

theorem coord_sub (j : Side) (p q : ℝ × ℝ) : coord j (p - q) = coord j p - coord j q := by cases j <;> rfl

end MoT.S26TRH
