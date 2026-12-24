import MoT.S19BRAG

/-!
# S19BRA: 19.N19.3, the half with its clock, from the blocks

Parts: A, B the time change of a bead; C the law; D the clock in the charts; E, F one bead; G the list.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory IGBlueprint

namespace MoT.S19BRA

open MoT.Sfc MoT.SkB

open scoped ProbabilityTheory Filter Topology NNReal ENNReal Real Classical in
/-- **19.N19.3, second part: every block has a timed lift.** -/
theorem n19_3_lift : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (a : ℝ) (e : Side),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      (∃ r, IsHalf γ (h x) η a e r) ∧
        ∀ V p, IsComp (openHalf η a e) V → IsBlock γ (h x) (outward η a e) V p → ∃ F b, BeadLift γ (h x) η a e V p F b := by
  intro Ω _ γ hγ P h ξ hC a e
  filter_upwards [ae_shp hγ hC a e, ae_good hγ hC a e] with x h1 h2
  exact ⟨h1.1, fun V p hV hp => exists_beadLift h2.1.proper h2.1.surj h2.1.facts.balls h2.1.facts hV (h2.1.single V hV) hp⟩

open scoped ProbabilityTheory Filter Topology NNReal ENNReal Real Classical in
/-- **19.N19.3, third part: the reading of the half.** -/
theorem n19_3_read : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (a : ℝ) (e : Side),
    ∀ᵐ x ∂P, ∀ r V F b, HalfLift γ (h x) (quantumCurve γ (h x) (ξ x)) a e r V F b →
      HalfRead γ (h x) (quantumCurve γ (h x) (ξ x)) a e r V b := by
  intro Ω _ γ hγ P h ξ hC a e
  filter_upwards [ae_shp hγ hC a e, ae_good hγ hC a e] with x h1 h2 r V F b hL
  exact halfRead h2.1 h2.2 hL (h1.2 r hL.isHalf)

end MoT.S19BRA
