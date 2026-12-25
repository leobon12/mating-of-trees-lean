import MoT.Num.N23_RayTail
import MoT.Num.N23_RayTimes

/-! # 23.6: the triangle inequality from the content measures on the rays

For the rays from countably many fixed times and from the marks: two of them from different times merge for good
(`rays_merge`), and with content measures on the rays the inequality is `curveDist_triangle`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

open MoT.N23

/-- **`ray_triangle` from the content measures on the rays**, that is from the conclusion of `ray_content`. -/
theorem ray_triangle_of (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (S : Set ℝ) (hS : S.Countable) (y : ℕ → ℂ)
    (hcont : ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∀ s ∈ S ∪ Sfc.markTimes c y,
      ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c s i) μ) :
    ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∀ r ∈ S ∪ Sfc.markTimes c y, ∀ s ∈ S ∪ Sfc.markTimes c y, ∀ t ∈ S ∪ Sfc.markTimes c y,
      rayDist γ c r t i ≤ rayDist γ c r s i + rayDist γ c s t i := by
  filter_upwards [rays_merge γ hγ S hS y, hcont] with c hm hc i r hr s hs t ht
  have ray : ∀ u ∈ S ∪ Sfc.markTimes c y, RayLike γ (Sfc.walk (γ ^ 2) c u i) := fun u hu =>
    ⟨(hm i u hu).1.1, (hm i u hu).1.2, hc i u hu⟩
  have merge : ∀ u ∈ S ∪ Sfc.markTimes c y, ∀ v ∈ S ∪ Sfc.markTimes c y,
      Sfc.walk (γ ^ 2) c u i ≠ Sfc.walk (γ ^ 2) c v i →
      IsLeast ((Sfc.walk (γ ^ 2) c u i).tailPairs (Sfc.walk (γ ^ 2) c v i))
        ((Sfc.walk (γ ^ 2) c u i).merger (Sfc.walk (γ ^ 2) c v i)) := fun u hu v hv hne =>
    (hm i u hu).2 v hv fun e => hne (by rw [e])
  simp only [rayDist_eq]
  exact curveDist_triangle (ray t ht) (ray s hs) (ray r hr) (merge t ht s hs) (merge s hs r hr) (merge t ht r hr)

/-- **The case without fixed times**, the only one that the root uses. -/
theorem ray_triangle_empty (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (y : ℕ → ℂ)
    (hcont : ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∀ s ∈ Sfc.markTimes c y,
      ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c s i) μ) :
    ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∀ r ∈ Sfc.markTimes c y, ∀ s ∈ Sfc.markTimes c y, ∀ t ∈ Sfc.markTimes c y,
      rayDist γ c r t i ≤ rayDist γ c r s i + rayDist γ c s t i := by
  have h := ray_triangle_of γ hγ ∅ countable_empty y (by simpa only [empty_union] using hcont)
  simpa only [empty_union] using h

end MoT.N23.Piece
