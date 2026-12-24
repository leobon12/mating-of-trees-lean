import MoT.ZipDisk

/-!
# Lemma 29.2 as a whole, words

`areaSet`, `areaCount`: the disks of quantum area above `ε` which the chord has disconnected by the capacity time `t`; the companion for areas of
`Zip.cutCount`. `areaClockApp`: their normalized number, the companion of `Zip.clockApp`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S29AR

open MoT.Zip

/-- The set `{B : d_B ≤ t, |B|_H > ε}` of the text, for the field and chord `x`: the components `B` of the complement of the *whole* chord in `ℍ` (on both
sides, circle disks and exterior beads) which are disconnected from `∞` by the capacity time `t` and have quantum area `|B|` above `ε` in the field. -/
def areaSet (γ : ℝ) (x : HField × Curve) (t : ℝ≥0) (ε : ℝ) : Set (Set ℂ) :=
  {B | IsComp (IGBlueprint.H \ range (capOf x.2).η) B ∧ closeCap (capOf x.2) B ≤ t ∧ ENNReal.ofReal ε < qArea γ x.1 B}

/-- The number `#{B : d_B ≤ t, |B|_H > ε}`. -/
def areaCount (γ : ℝ) (x : HField × Curve) (t : ℝ≥0) (ε : ℝ) : ℕ := (areaSet γ x t ε).ncard

/-- The normalized count by areas `ε^q / (2 C) · #{B : d_B ≤ t, |B|_H > ε}`, `q = p/2 = 2/γ²`. -/
def areaClockApp (γ C : ℝ) (x : HField × Curve) (t : ℝ≥0) (ε : ℝ) : ℝ := ε ^ (pIdx γ / 2) / (2 * C) * areaCount γ x t ε

end MoT.S29AR
