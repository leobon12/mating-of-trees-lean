import MoT.Sk24tJoin

/-!
# Number 24.5 of the text (Proposition `p:diskmarks`), the statement which 33.P1 and 33.P1b use

** No Lean form of it existed; it is written
here, and only here, in the form agreed (N9b, "resampling"): for one perimeter `l > 0` and every measurable function `F` of a
disk with two ordered marks, `E F(D; p, q) = l⁻² E ∬ F(D; a, b) len(da) len(db)`. When the other half has its own statement, this file is to be
replaced by it. Everything else of the prefix `S33P1` is proved.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P1

/-- **24.5.** "For the disk measure `n_{k-2}` conditional on any perimeter `l > 0`, the two marks have the law of independent samples from
normalized boundary length given the unmarked disk." -/
theorem prop24_5 {γ : ℝ} (hγ : Zip.Range γ) {l : ℝ} (hl : 0 < l) (F : Bead γ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ h, F (Bead.of γ h) ∂diskAt γ 2 l =
      ∫⁻ h, (ENNReal.ofReal l)⁻¹ ^ 2 * ∫⁻ b, ∫⁻ a, F (Bead.of γ (chg γ hWin (markChart a b) h)) ∂qLen γ h ∂qLen γ h ∂diskAt γ 2 l :=
  MoT.Sk24t.thm24_5 hγ hl F hF

end MoT.S33P1
