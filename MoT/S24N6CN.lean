import MoT.S33P1Def

/-!
# 24.N6b1, part N: the length of a bank is Borel, and finite on the rings of a countable partition

Copied from the join file `Sk24tJoinA`, which must not be imported here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N6C

theorem measurable_bank (γ : ℝ) (s : Side) : Measurable fun h : HField => bankTotal γ h s := by
  simp_rw [bankTotal_eq]
  exact (Measure.measurable_coe (measurable_const_mul _ measurableSet_Ioi)).comp (S33P1.measurable_qLen γ)

theorem qLen_props (γ : ℝ) (h : HField) : qLen γ h ({0}ᶜ : Set ℝ)ᶜ = 0 ∧ ∀ K, IsCompact K → K ⊆ {0}ᶜ → qLen γ h K < ⊤ := by
  unfold qLen qLenOn
  split_ifs with H
  · exact ⟨H.choose_spec.1, H.choose_spec.2.1⟩
  · simp

/-- A cut of the line without `0` into countably many sets which stay away from `0` and `∞`. -/
def ringNo (x : ℝ) : ℕ := if x = 0 then 0 else ⌊|x|⌋₊ + ⌊|x|⁻¹⌋₊

theorem measurable_ringNo : Measurable ringNo :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    ((Nat.measurable_floor.comp measurable_norm).add (Nat.measurable_floor.comp measurable_norm.inv))

theorem ring_fin (γ : ℝ) (h : HField) (n : ℕ) : qLen γ h (ringNo ⁻¹' {n}) < ⊤ := by
  have hsub : ringNo ⁻¹' {n} ⊆ ({0}ᶜ : Set ℝ)ᶜ ∪ (Metric.closedBall 0 ((n : ℝ) + 1) ∩ {x | ((n : ℝ) + 1)⁻¹ ≤ |x|}) := by
    intro x hx
    by_cases h0 : x = 0
    · exact Or.inl (by simp [h0])
    · right
      have hx' : ⌊|x|⌋₊ + ⌊|x|⁻¹⌋₊ = n := by
        have : ringNo x = n := hx
        rwa [ringNo, ite_eq_right h0] at this
      have hp : 0 < |x| := abs_pos.2 h0
      have h1 : |x| < n + 1 := (Nat.lt_floor_add_one _).trans_le (by
        have : ⌊|x|⌋₊ ≤ n := by omega
        have : (⌊|x|⌋₊ : ℝ) ≤ n := by exact_mod_cast this
        linarith)
      have h2 : |x|⁻¹ < n + 1 := (Nat.lt_floor_add_one _).trans_le (by
        have : ⌊|x|⁻¹⌋₊ ≤ n := by omega
        have : (⌊|x|⁻¹⌋₊ : ℝ) ≤ n := by exact_mod_cast this
        linarith)
      refine ⟨by simpa using h1.le, ?_⟩
      exact (inv_le_comm₀ (by positivity) hp).2 h2.le
  refine lt_of_le_of_lt ((measure_mono hsub).trans (measure_union_le _ _)) (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · rw [(qLen_props γ h).1]; exact ENNReal.zero_lt_top
  · refine (qLen_props γ h).2 _ ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_abs)) ?_
    rintro x ⟨-, hx⟩ h0
    have h0' : x = 0 := h0
    have : ((n : ℝ) + 1)⁻¹ ≤ 0 := by simpa [h0'] using hx
    exact absurd this (not_le.2 (by positivity))

end MoT.S24N6C
