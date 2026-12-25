import MoT.Num.N23_cover_close

/-! # 23.6 (the rays): the frontier rays are covered by conformal images of pieces of chords

Fix a set `S` of curves to which the chord from a point to a point of the same side (`adjLaw (γ²) 0 0`) belongs almost surely.
For every time `t`, almost surely, each of the two frontier walks at the time `t` is covered in the interior of its traversal by
countably many conformal images of pieces of curves of `S` (`MoT.N23.Rays.Covered`). This is the local absolute continuity of
the pieces of a flow line with respect to the chord (the last part of the removability lemma of the paper). It is the premise
`hcov` of `MoT.N23.Piece.n23_6_rays_of_cover`, word for word. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

open MoT.N23.Rays

theorem n23_6_rays_cover (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∀ S : Set Curve, (∀ᵐ C ∂adjLaw (γ ^ 2) 0 0, C ∈ S) →
      ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, Covered S (Sfc.walk (γ ^ 2) c t i) :=
  MoT.N23.Cover.cover_closed γ hγ

/-- The statement is the premise of the root of the rays, as it stands. -/
example (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (hchart : type_of% @content_change_of_chart)
    (hcon : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ContactsNull (dim γ) (Sfc.walk (γ ^ 2) c t i)) :
    ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c t i) μ :=
  n23_6_rays_of_cover γ hγ m hm hchart (n23_6_rays_cover γ hγ) hcon

end MoT.N23.Piece
