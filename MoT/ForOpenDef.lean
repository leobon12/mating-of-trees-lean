import IGBlueprint.S17CutData
import IGBlueprint.S76WeldingData
import MoT.ForBase

/-! # Definitions and lemmas for `ForOpen` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.For

variable {γ : ℝ} {s : Side}

/-! ## 1. -/

/-- The record of a forested line (path and disks at its jumps) is a measurable function of the sample from which it is made. -/
theorem aemeasurable_toForest (hγ : γ ∈ Ioo (√2) 2) : AEMeasurable (toForest γ s) (rawForest γ) := by sorry

theorem index_range (hγ : γ ∈ Ioo (√2) 2) : 1 < 4 / γ ^ 2 ∧ 4 / γ ^ 2 < 2 := by
  have h0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  have h1 : 2 < γ ^ 2 := by have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num); nlinarith [hγ.1, Real.sqrt_nonneg 2]
  have h2 : γ ^ 2 < 4 := by nlinarith [hγ.2]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

end MoT.For
