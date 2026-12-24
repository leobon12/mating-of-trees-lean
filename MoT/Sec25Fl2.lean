import IGBlueprint.S48Reverse
import IGBlueprint.S51Boundary
import IGBlueprint.S60Lap

/-! # The words of 25.Fl2: the filling of a bead read outwards, and seeds in different faces of the chord -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Sec25Fl2

open MoT

/-- The filling of a bead read outwards, in `(ℍ; 0, ∞)`, from its IG field. -/
def outwardFill (K : ℝ) (g : HField) : Curve := (pairedFill K g).rev.map exchange

/-- The seeds `z (l j)` lie in different faces of the chord `c`. -/
def Separated (c : Curve) (z : SeedList) {n : ℕ} (l : Fin n → ℕ) : Prop :=
  Function.Injective fun j => connectedComponentIn (half \ c.trace) (pt (z (l j)))

end MoT.Sec25Fl2
