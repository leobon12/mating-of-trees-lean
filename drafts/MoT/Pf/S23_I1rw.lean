import MoT.SfcCone
import MoT.Sec23Records

/-! # 23.I1: the two words of the reading in a half -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open IGBlueprint MoT MoT.Sec23 MoT.Sfc

/-- The area filled by the curve `b`, read in the chart `f`, up to its time `u`. With `f = id` it is the clock of the bead in
its own chart. -/
def i23_fill (μ : Measure ℂ) (f : SphereMap) (b : Curve) (u : ℝ) : ℝ≥0∞ :=
  μ (pt ⁻¹' (f '' (half ∩ b.run '' Icc 0 u)))

/-- A chart of the sphere which takes the closed half-plane to the closed unit disk. -/
def i23_cay (z : Sph) : ℂ := Option.elim z 1 fun w => (w - Complex.I) / (w + Complex.I)
