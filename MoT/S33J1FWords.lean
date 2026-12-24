import MoT.S29N1M

/-! # Definitions and lemmas for `S33J1F` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33J1

open MoT.For MoT.Zip MoT.Sk28

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-- The clock is the inverse of the contour time. -/
theorem clock (hγ : Range γ) (H : Setting γ P h c) : ∀ᵐ ω ∂P, let x := (h ω, c ω)
    ContourTime γ x (cTime γ x) ∧ (∀ u, cClock γ x (cTime γ x u) = u) ∧ (∀ q, cTime γ x (cClock γ x q) = q) ∧ StrictMono (cClock γ x) := by
  filter_upwards [(MoT.S29N1.contour_time hγ H).1] with ω h2
  have hT : ContourTime γ (h ω, c ω) (cTime γ (h ω, c ω)) := Classical.epsilon_spec h2.exists
  have hsur : Function.Surjective (cTime γ (h ω, c ω)) := fun y => by
    obtain ⟨b, hb⟩ := (hT.top.eventually_ge_atTop y).exists
    obtain ⟨z, -, hz⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ b) hT.cont.continuousOn ⟨by rw [hT.zero]; exact zero_le, hb⟩
    exact ⟨z, hz⟩
  have k1 : ∀ u, cClock γ (h ω, c ω) (cTime γ (h ω, c ω) u) = u := Function.leftInverse_invFun hT.mono.injective
  have k2 : ∀ t, cTime γ (h ω, c ω) (cClock γ (h ω, c ω) t) = t := Function.rightInverse_invFun hsur
  exact ⟨hT, k1, k2, fun q q' hq => hT.mono.lt_iff_lt.1 (by rw [k2, k2]; exact hq)⟩

end MoT.S33J1
