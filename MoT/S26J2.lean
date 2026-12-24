import MoT.S26TR6
import MoT.Sk26b

/-!
# 26.J2: equal records in the coupling (`39-transfer.tex` 370-383)

**Change against `S26J2.n26_J2`: the hypothesis `0 < M` is added.** For `M = 0` there is almost surely no selected jump, so `selInt = 0`; the clauses of
`IsSelected` then allow a law `N` which is carried by a null set of `P`, where field and curve are arbitrary, and nothing can be said about the records.
The only user, 26.TrH (`S26TRH.n26_TrH`), has `0 < v₀` as a hypothesis, and so has 26.Tr9.

Proved pieces used: `S26TR2.n26_Tr2`
(records in the disk) and `S26TR6.n26_Tr6` (only `selInt ≠ 0`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S26J2

open MoT.Sfc MoT.Lev MoT.Sk26

/-! ## The piece -/

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ m : ℝ≥0 → Ω → ℝ≥0}

/-- There are jumps of colour `L` above `1` with label at most `M > 0`, with positive weight. -/
theorem selInt_ne_zero (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) {M : ℝ≥0} (hM : 0 < M) : selInt P ℓ (futZ γ h ξ) .left 1 M 1 ≠ 0 := by
  have := hS.coupled.prob
  have h0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  have h2 : 2 < γ ^ 2 := by have := Real.lt_sq_of_sqrt_lt hγ.1; exact this
  have h4 : γ ^ 2 < 4 := by nlinarith [hγ.2]
  have hpi := Real.pi_pos
  have hρ : 0 < -Real.cos (π * γ ^ 2 / 4) ∧ -Real.cos (π * γ ^ 2 / 4) < 1 := by
    constructor
    · exact neg_pos.2 (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith))
    · have h5 := Real.strictAntiOn_cos (a := π * γ ^ 2 / 4) (b := π) ⟨by positivity, by nlinarith⟩ ⟨hpi.le, le_rfl⟩ (by nlinarith)
      rw [Real.cos_pi] at h5
      linarith
  have he : expo (-Real.cos (π * γ ^ 2 / 4)) / 2 = 2 / γ ^ 2 := by
    rw [expo_eq ⟨by positivity, h4.le⟩]; ring
  exact (S26TR6.n26_Tr6 hS.pos hρ hS.bm hS.meas hS.clock (by rw [he]; exact hS.count) .left one_pos hM).2.1.ne'

end MoT.S26J2
