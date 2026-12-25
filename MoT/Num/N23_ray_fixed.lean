import MoT.Num.N23_ray_fixed_of
import MoT.Num.N23_ray_small
import MoT.Num.N23_ray_cocycle
import MoT.Num.N23_ray_content

/-! # 23.6: the rays at a fixed time

Text ("we verify the version at each fixed Euclidean time"): augment the marks by a dense family moved by one point,
and re-root at `t`; the rays from `t` and from the marks then have the small distances and the additivity. The point
is taken in a set of full Lebesgue measure, so the family of marks can be fixed: the law of the statement is a point
mass. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

open MoT.N23

theorem ray_fixed (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (hchart : type_of% @content_change_of_chart) (h5 : type_of% (n23_5 γ hγ))
    (hcov : ∀ S : Set Curve, (∀ᵐ C ∂adjLaw (γ ^ 2) 0 0, C ∈ S) → ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i,
      MoT.N23.Rays.Covered S (Sfc.walk (γ ^ 2) c t i))
    (hcon : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, MoT.N23.Rays.ContactsNull (dim γ) (Sfc.walk (γ ^ 2) c t i))
    (hrays : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c t i) μ)
    (y : ℕ → ℂ) (hy : DenseRange y) (t : ℝ) :
    ∃ ρ : Measure (ℕ → ℂ), IsProbabilityMeasure ρ ∧ ∀ᵐ p ∂(Sfc.curveLaw γ).prod ρ, range y ⊆ range p.2 ∧
      ∀ i, Small γ p.1 i (insert t (Sfc.markTimes p.1 p.2)) ∧ Additive γ p.1 i (insert t (Sfc.markTimes p.1 p.2)) :=
  ray_fixed_of γ hγ (ray_small γ hγ m hm hchart h5 hcov hcon hrays) (ray_triangle γ hγ hrays) (ray_cocycle γ hγ hrays)
    (ray_content γ hγ hrays) y hy t

end MoT.N23.Piece
