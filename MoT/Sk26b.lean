import MoT.Sk26Def

/-!
# Section 26, pieces 3: the coupled experiments, Tr9.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk26

open MoT.Sfc MoT.Lev

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ m : ℝ≥0 → Ω → ℝ≥0}

/-- The pair of lengths after time zero, as a process. -/
abbrev futZ (γ : ℝ) (h : Ω → PlaneField) (ξ : Ω → Contour) (t : ℝ≥0) (x : Ω) : ℝ × ℝ := futPath γ (h x) (quantumCurve γ (h x) (ξ x)) t

end MoT.Sk26
