/- The words of 23.P3: an interval of the curve which covers no small disk. -/
import IGBlueprint.S32ContourData

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint

namespace MoT.Sfc

def ratPoint (p : ℚ × ℚ) : ℂ := ⟨(p.1 : ℝ), (p.2 : ℝ)⟩

/-- Some interval image between two points of `ℚ²` lies in `B₃`, has diameter at least `1/2` and contains no open
disk of radius `β`. -/
def ThinPiece (ξ : Contour) (β : ℝ) : Prop :=
  ∃ a b : ℚ × ℚ, ∃ I : Set ℂ, I = ξ.interval (ξ.through (ratPoint a)) (ξ.through (ratPoint b)) ∧
    I ⊆ Metric.ball 0 3 ∧ 1 / 2 ≤ Metric.diam I ∧ ∀ c : ℂ, ¬ Metric.ball c β ⊆ I

end MoT.Sfc
