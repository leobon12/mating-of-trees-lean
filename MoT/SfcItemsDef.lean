import MoT.SfcConeDef

/-! # Definitions and lemmas for `SfcItems` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Sfc

/-- The parameter `κ' = 16/γ²` of the space-filling curve. -/
def kappa' (γ : ℝ) : ℝ := 16 / γ ^ 2

/-- (1.9) of the paper: up to a deterministic linear change of time (`t ↦ v t`, `v` depending on `γ` only), the pair of
boundary lengths is a two-sided Brownian motion, zero at zero, with `var L_t = var R_t = |t|` and
`cov(L_t, R_t) = -cos(4π/κ') |t|`. The pair is the continuous version of the net lengths of the two frontiers, for each fixed
time almost surely equal to them. -/
def BrownianLengths (γ : ℝ) : Prop :=
  ∃ v > 0, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
    let η := fun x => quantumCurve γ (h x) (ξ x)
    let Z := fun x => lengthPair γ (h x) (η x)
    BrownianPair 1 (-Real.cos (4 * π / kappa' γ)) (fun t x => Z x (v * t)) P ∧
      (∀ᵐ x ∂P, IsPair γ (h x) (η x) (Z x)) ∧
      ∀ t, ∀ᵐ x ∂P, ∀ i, coord i (Z x t) = increment γ (h x) (η x) i 0 t

/-! ### First tests -/

theorem item1_9_range {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : kappa' γ ∈ Ioc 4 8 ↔ 2 ≤ γ ^ 2 := by
  have h0 : 0 < γ ^ 2 := by have := hγ.1; positivity
  have h4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  unfold kappa'
  constructor
  · rintro ⟨-, h⟩
    rw [div_le_iff₀ h0] at h; linarith
  · intro h
    exact ⟨by rw [lt_div_iff₀ h0]; linarith, by rw [div_le_iff₀ h0]; linarith⟩

/-- The correlation `-cos(4π/κ')` is `-cos(πγ²/4)` and lies strictly between `-1` and `1`. -/
theorem correlation_mem {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    -Real.cos (4 * π / kappa' γ) = -Real.cos (π * γ ^ 2 / 4) ∧ -Real.cos (4 * π / kappa' γ) ∈ Ioo (-1 : ℝ) 1 := by
  have h0 : 0 < γ ^ 2 := by have := hγ.1; positivity
  have h4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have e : 4 * π / kappa' γ = π * γ ^ 2 / 4 := by unfold kappa'; field_simp; ring
  have hp := Real.pi_pos
  have a0 : 0 < π * γ ^ 2 / 4 := by positivity
  have a1 : π * γ ^ 2 / 4 < π := by nlinarith
  rw [e]
  refine ⟨rfl, ?_, ?_⟩
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl a1.le a0
    rw [Real.cos_zero] at this; linarith
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi a0.le le_rfl a1
    rw [Real.cos_pi] at this; linarith

end MoT.Sfc
