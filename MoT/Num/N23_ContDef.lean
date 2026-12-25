import MoT.SfcLength

/-! # Definitions for 23.5 and 23.6: the `d`-dimensional content

Text, "Using Minkowski lengths": `d = 1 + k/8 = 1 + 2/K` with `k = γ²`, and `Cont_d` is the limit of the area of the
`ε`-neighbourhood multiplied by `ε^{d-2}`. The natural occupation measure is read on a directed traversal from the contents of
its subarcs away from the seed, and it has no atom at the seed. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open IGBlueprint

namespace MoT.N23

/-- `d = 1 + γ²/8`, the dimension of the frontier rays. -/
def dim (γ : ℝ) : ℝ := 1 + γ ^ 2 / 8

/-- `Cont_d(S) = c`: the area of the closed `ε`-neighbourhood of `S`, times `ε^{d-2}`, tends to `c` as `ε ↓ 0`. -/
def HasContent (d : ℝ) (S : Set ℂ) (c : ℝ≥0∞) : Prop :=
  Tendsto (fun ε : ℝ => volume (Metric.cthickening ε S) * ENNReal.ofReal (ε ^ (d - 2))) (𝓝[>] 0) (𝓝 c)

/-- The point of `ℂ` at the time `t` of the curve (`0` if the curve is at `∞`). -/
def point (A : Curve) (t : ℝ) : ℂ := value (A.run t)

/-- The points of `ℂ` which the curve visits between the times `s` and `t`. -/
def arc (A : Curve) (s t : ℝ) : Set ℂ := pt ⁻¹' (A.run '' Icc s t)

/-- `m` is the natural occupation measure of the directed curve `A`, on the times `(0,1)` of its traversal: every compact
interval of interior times has a finite `d`-content, equal to its `m`-mass; `m` has no atoms and charges every nondegenerate
interval. -/
structure IsContentMeasure (d : ℝ) (A : Curve) (m : Measure ℝ) : Prop where
  supp : m (Ioo 0 1)ᶜ = 0
  content : ∀ s t : ℝ, 0 < s → s ≤ t → t < 1 → HasContent d (arc A s t) (m (Icc s t))
  finite : ∀ s t : ℝ, 0 < s → t < 1 → m (Icc s t) ≠ ∞
  diffuse : ∀ t : ℝ, m {t} = 0
  full : ∀ s t : ℝ, 0 < s → s < t → t < 1 → 0 < m (Icc s t)

end MoT.N23
