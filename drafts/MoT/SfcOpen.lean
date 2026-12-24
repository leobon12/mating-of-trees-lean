import MoT.SfcCone

/-!
# Open obligations about the curve

Facts which Section 17 ("Conventions for the curve") quotes from the edition and for which the library has no statement of its
own; and the uniqueness of the list of a half, used silently in Section 19. The bodies are open.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Sfc

/-- "It is equivariant in law for similarities": rotation and dilation, back in area time. -/
theorem curveLaw_dilate (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (a : ℂ) (ha : a ≠ 0) :
    HasLawOn (curveLaw γ) (fun c => clocked volume (dilate a c)) (curveLaw γ) := by
  sorry

/-- "including translation with reanchoring of time at a prescribed spatial mark". -/
theorem curveLaw_mark (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (z : ℂ) :
    HasLawOn (curveLaw γ) (fun c => reroot c (c.through z)) (curveLaw γ) := by
  sorry

/-- Stationarity in Lebesgue area time (in the text only in the dropped Proposition 23.4). -/
theorem curveLaw_reroot (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (t : ℝ) :
    HasLawOn (curveLaw γ) (fun c => reroot c t) (curveLaw γ) := by
  sorry

/-- "Adding `P/2` to `H` reverses the order": the reversed curve has the same law. -/
theorem curveLaw_reverse (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    HasLawOn (curveLaw γ) (fun c => retime c fun t => -t) (curveLaw γ) := by
  sorry

/-- "Reflection `z ↦ -z̄` … preserves the order". -/
theorem curveLaw_reflect (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    HasLawOn (curveLaw γ) (fun c => (⟨fun t => -star (c.η t)⟩ : Contour)) (curveLaw γ) := by
  sorry

/-- "Every open time interval … contains all visits of some open ball", and "each interval image, including a half-image, is
the closure of its interior". -/
theorem curveLaw_balls (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ c ∂curveLaw γ, (∀ s t, s < t → ∃ z, ∃ r > 0, c.η ⁻¹' Metric.ball z r ⊆ Ioo s t) ∧
      (∀ s t, s < t → c.interval s t = closure (interior (c.interval s t))) ∧
      ∀ t e, halfImage c t e = closure (interior (halfImage c t e)) := by
  sorry

/-- The list of a half is unique as an ordered chain of decorated surfaces: "No randomness of the ordering of disks is left". -/
theorem isHalf_unique (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (t : ℝ) (e : Side) :
    ∀ᵐ x ∂P, ∀ r r', IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) t e r →
      IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) t e r' → beads γ r = beads γ r' := by
  sorry

end MoT.Sfc
