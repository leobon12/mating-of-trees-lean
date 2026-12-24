import IGBlueprint.Lib.N36_3Pair
import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.S48Reverse
import IGBlueprint.S51Boundary
import IGBlueprint.S53Dual
import IGBlueprint.S60Lap
import MoT.S26TR7B

/-!
# 26.Tr11, words: the curve of a timed disk as a solution of a Borel relation

`Tm d y`: `d = (c, a, L)` is a path of the plane with a time interval `[a, a + L]`, and `y = (G, β)` a conformal chart of the interior of the image of the
interval, with the path in this chart. For the path of a sample there is one solution `β`, the curve of the timed disk (part F). `Tm` is Borel (part E), so
events which are stated with the curves of timed disks are analytic, hence measurable for the completed law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal NNReal unitInterval

namespace MoT.S26TR11

open MoT.Sfc MoT.Sk26 MoT.Lev MoT.Pf.S24_N10

/-- The open half-plane as a space. -/
abbrev HH : Type := {z : ℂ | 0 < z.im}

instance : LocallyCompactSpace HH := (isOpen_lt continuous_const Complex.continuous_im).locallyCompactSpace
instance : SigmaCompactSpace HH := sigmaCompactSpace_of_locallyCompact_secondCountable
instance : Nonempty HH := ⟨⟨Complex.I, by simp⟩⟩

/-- A path with a time interval, given by its left end and its length. -/
abbrev Dt : Type := C(ℝ, ℂ) × ℝ × ℝ

/-- A map of the half-plane and a curve on the sphere. -/
abbrev Sol : Type := C(HH, ℂ) × C(ℝ≥0, Sph)

/-- The map as a function on the plane. -/
def out (G : C(HH, ℂ)) (z : ℂ) : ℂ := by
  classical exact if h : 0 < z.im then G ⟨z, h⟩ else 0

/-- `y = (G, β)` reads the path `d.1` on the interval `[d.2.1, d.2.1 + d.2.2]`: `G` is conformal, `β` is the path in this chart, begins at `∞`, is balanced;
`inner`: at a time at which the path is in the interior of its image, `β` is in the open half-plane. -/
structure Tm (d : Dt) (y : Sol) : Prop where
  pos : 0 < d.2.2
  hol : DifferentiableOn ℂ (out y.1) {z | 0 < z.im}
  inj : Function.Injective y.1
  mem : ∀ u, y.2 u ∈ closure half
  zero : y.2 0 = pole
  stop : ∀ u : ℝ≥0, y.2 (d.2.2.toNNReal + u) = y.2 d.2.2.toNNReal
  onto : ∀ n, ∃ u : ℝ≥0, (u : ℝ) ≤ d.2.2 ∧ y.2 u = pt (TopologicalSpace.denseSeq HH n : ℂ)
  lift : ∀ (u : ℝ≥0) (z : HH), (u : ℝ) ≤ d.2.2 → y.2 u = pt (z : ℂ) → y.1 z = d.1 (d.2.1 + u)
  inner : ∀ (u : ℝ≥0) (r : ℝ), 0 < r → (u : ℝ) ≤ d.2.2 →
    (∀ k : closedBall (0 : ℂ) 1, ∃ v : I, d.1 (d.2.1 + v * d.2.2) = d.1 (d.2.1 + u) + r * k) → y.2 u ∈ half
  bdry : leb {u : ℝ≥0 | u ≤ d.2.2.toNNReal ∧ y.2 u ∉ half} = 0
  bal : IsBalanced (S26TR7.occ d.2.2.toNNReal y.2)

end MoT.S26TR11
