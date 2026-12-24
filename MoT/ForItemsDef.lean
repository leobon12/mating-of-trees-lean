import MoT.ForCut

/-! # Definitions and lemmas for `ForItems` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.For

/-! ## The items of DMS -/

/-- `W_i ≥ 0`, and `0 < W_i < k/2` (a thin wedge) exactly for `K/2 - 4 < ρ_i < K/2 - 2`. -/
theorem sideW_range {γ ρ : ℝ} (hγ : 0 < γ) :
    (0 ≤ sideW γ ρ ↔ crit (dual (γ ^ 2)) ≤ ρ) ∧ (0 < sideW γ ρ ↔ crit (dual (γ ^ 2)) < ρ) ∧
      (sideW γ ρ < γ ^ 2 / 2 ↔ ρ < avoid (dual (γ ^ 2))) := by
  have h : 0 < γ ^ 2 := by positivity
  have h1 : sideW γ ρ = γ ^ 2 / 4 * (ρ - crit (dual (γ ^ 2))) := by
    unfold sideW crit dual; field_simp; ring
  have h2 : sideW γ ρ - γ ^ 2 / 2 = γ ^ 2 / 4 * (ρ - avoid (dual (γ ^ 2))) := by
    unfold sideW avoid dual; field_simp; ring
  have h4 : 0 < γ ^ 2 / 4 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, mul_nonneg_iff_of_pos_left h4, sub_nonneg]
  · rw [h1, mul_pos_iff_of_pos_left h4, sub_pos]
  · rw [← sub_neg, h2, ← sub_neg (b := avoid _)]
    exact ⟨fun h => by by_contra h'; exact absurd h (not_lt.2 (mul_nonneg h4.le (not_lt.1 h'))), mul_neg_of_pos_of_neg h4⟩

end MoT.For
