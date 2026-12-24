import IGBlueprint.S76QuantumData
import MoT.SfcCurve

/-!
# Words of 22.G6c

`HalfChart`: what is used of the future half at a time `t` for `k ≤ 2`: one chart `f` of the open future by the half-plane, and the curve after `t` lifted
by it to the closed half-plane, in its own clock.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S22G6C

/-- `f` is a conformal map of `ℍ` onto the interior of the future at `t`, given by the map `F` of the sphere; `b` is a continuous curve from `0` to `∞` in the
closed half-plane over the curve after `t`, in the open half-plane when the curve is in the open future, which happens at a dense set of times. -/
structure HalfChart (c : Contour) (t : ℝ) (F : SphereMap) (f : ℂ → ℂ) (b : ℝ → Sph) : Prop where
  conf : SupercriticalConformalCovariance.IsConformalBijection f QuantumZipper.H (interior (Sfc.future c t))
  value : ∀ z ∈ QuantumZipper.H, F (pt z) = pt (f z)
  cont : ContinuousOn b (Ici 0)
  mem : ∀ u, 0 ≤ u → b u ∈ closure half
  lies : ∀ u, 0 ≤ u → F (b u) = pt (c.η (t + u))
  inner : ∀ u, 0 ≤ u → c.η (t + u) ∈ interior (Sfc.future c t) → b u ∈ (half : Set Sph)
  dense : Ici 0 ⊆ closure {u | 0 ≤ u ∧ c.η (t + u) ∈ interior (Sfc.future c t)}
  zero : b 0 = pt 0
  infty : Tendsto b atTop (𝓝 pole)

end MoT.S22G6C
