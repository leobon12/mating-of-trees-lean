import MoT.Num.N23_ray_net_aemeasurable

/-! # 23.6: content measures on the rays from the marks

A ray from the visit of a point is the translate of the ray from `0` of the reanchored curve, which has the same law
(`MoT.Pf.S17_N17_2.curveLaw_mark`, `MoT.Sfc.reroot`); the content measure is invariant under translation. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

open MoT.N23

theorem ray_content (γ : ℝ) (hγ : γ ∈ Ioo 0 2)
    (hrays : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c t i) μ)
    (S : Set ℝ) (hS : S.Countable) (y : ℕ → ℂ) :
    ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∀ s ∈ S ∪ Sfc.markTimes c y,
      ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c s i) μ := by
  have h1 : ∀ᵐ c ∂Sfc.curveLaw γ, ∀ s ∈ S, ∀ i,
      ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c s i) μ :=
    (ae_ball_iff hS).2 fun s _ => hrays s
  have h2 : ∀ᵐ c ∂Sfc.curveLaw γ, ∀ (k : ℕ) (i : Side),
      ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c (c.through (y k)) i) μ := by
    refine ae_all_iff.2 fun k => ?_
    have hL := content_at_mark γ hγ hrays (y k) .left
    have hR := content_at_mark γ hγ hrays (y k) .right
    filter_upwards [hL, hR] with c hcL hcR i
    cases i
    · exact hcL
    · exact hcR
  filter_upwards [h1, h2] with c hc1 hc2 i s hs
  rcases hs with hs | ⟨k, rfl⟩
  · exact hc1 s hs i
  · exact hc2 k i

end MoT.N23.Piece
