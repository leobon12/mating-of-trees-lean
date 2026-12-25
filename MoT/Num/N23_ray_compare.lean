import MoT.Num.N23_ray_compare_of

/-! # 23.6: the local comparison

Text (eq:minkcomp): on the disk `ball w (1/10)`, the chordal content is at most a constant times the expected quantum
length of an independent cone centred at `w - 1/2`, on the event that its area near the centre is bounded. The rays
are those from the visits of a list `y` of points (the marks). The integral is a lower integral, so no measurability
of the quantum length in the field is asked here. `hcov` and `hcon` are the covering of the rays by chart pieces of
chords and the vanishing of the content of the contacts; the proof is `ray_compare_of`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

open MoT.N23

theorem ray_compare (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (hchart : type_of% @content_change_of_chart) (h5 : type_of% (n23_5 γ hγ))
    (hcov : ∀ S : Set Curve, (∀ᵐ C ∂adjLaw (γ ^ 2) 0 0, C ∈ S) → ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i,
      MoT.N23.Rays.Covered S (Sfc.walk (γ ^ 2) c t i))
    (hcon : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, MoT.N23.Rays.ContactsNull (dim γ) (Sfc.walk (γ ^ 2) c t i))
    (hrays : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c t i) μ)
    (y : ℕ → ℂ) (w : ℂ) (n : ℕ) (hn : 2 ≤ n) :
    ∃ A C : ℝ≥0, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∀ s ∈ Sfc.markTimes c y, ∀ t ∈ Sfc.markTimes c y,
      c.η '' uIcc s t ⊆ Metric.ball w (1 / 10) →
      rayDist γ c s t i ≤ C * qMean γ w n A c s t i :=
  ray_compare_of γ hγ m hm hchart h5 hcov hcon hrays y w n hn

end MoT.N23.Piece
