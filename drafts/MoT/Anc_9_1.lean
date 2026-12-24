import MoT.SrfFan
import IGBlueprint.S76Quantum

/-!
# Anchor 9.1: the inward cut (text Theorem 9.1, `t:inward`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- **Theorem 9.1 (The inward cut)** (`paper/parts/12-inward.tex`, lines 3 to 8). Take a cone of weight
`w > 0` and independently the inward whole-plane `SLE_k(w-2)` from `∞` to `0`. Cut along the curve and order
the marked components from zero to infinity. The surface obtained has the law of the wedge of weight `w`.

Readings (`docs/reading/sections-07-10.md`, Section 9): the inward curve is the image under `1/z` of the outward one
(`thinInwardLaw`); it is read backwards, from `0` to `∞` (`zipperOrientedLaw`), as `coneCut` reads its curve,
so the opening point of a component is the one nearer to `0`, and left and right are those of the direction
from `0` to `∞`. This change of the parametrization does not use reversibility. All weights are included:
one component for `w ≥ k/2`, also at `w = k/2`, a chain for `w < k/2`. No repair changes the statement. -/
theorem anc_9_1 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) :
    HasLawOn ((coneField γ w).prod (oneCurve (zipperOrientedLaw γ w))) (coneCut γ) (wedge γ w) := by
  sorry

end MoT.Anc
