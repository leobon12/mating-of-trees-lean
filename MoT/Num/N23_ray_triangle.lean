import MoT.Num.N23_ray_content
import MoT.Num.N23_ray_triangle_of

/-! # 23.6: the tree triangle inequality for the lengths of the rays

Among the three mergers of three rays two agree, and a common tail has one content measure. The proof is in
`N23_ray_triangle_of.lean`, for rays which have content measures; `ray_content` gives them. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

open MoT.N23

theorem ray_triangle (γ : ℝ) (hγ : γ ∈ Ioo 0 2)
    (hrays : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c t i) μ)
    (S : Set ℝ) (hS : S.Countable) (y : ℕ → ℂ) :
    ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∀ r ∈ S ∪ Sfc.markTimes c y, ∀ s ∈ S ∪ Sfc.markTimes c y, ∀ t ∈ S ∪ Sfc.markTimes c y,
      rayDist γ c r t i ≤ rayDist γ c r s i + rayDist γ c s t i :=
  ray_triangle_of γ hγ S hS y (ray_content γ hγ hrays S hS y)

end MoT.N23.Piece
