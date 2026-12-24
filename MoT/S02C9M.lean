import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N9_3_OneLaunch
import MoT.S02C9F

/-!
# 2.C9, part M: the compensated limit of the jumps, and the moments (a)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec2 MoT.Pf.S02_C0 MoT.Pf.S27_F1
open scoped NNReal ENNReal

namespace MoT.S02C9

universe u
variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ β : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {n : Measure Mk} {c : ℝ}

/-- The constant is determined by the process. -/
lemma const_unique {p c c' : ℝ} {X : ℝ≥0 → Ω → ℝ} (h : IsPosStable p c X P) (h' : IsPosStable p c' X P) : c = c' := by
  have := (h.laplace 1 1 zero_le_one).symm.trans (h'.laplace 1 1 zero_le_one)
  simpa using this

end MoT.S02C9
