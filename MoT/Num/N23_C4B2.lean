import MoT.Num.N23_C4Def

/-! # Case B, the error

The curve meets `B(z,e)`, but only after the radius of `w` has fallen to `c₁/8`. Before that time and after the first approach to
`z` there is a time at which the sine of one of the points is at most `C (c/|z-w|)^{1/8}`. From there: `w` has a small sine and the
curve must come closer to `w`; or `z` has a small sine and its distance falls by the factor `1 - x` or more; or the distance of `z`
was already within the factor `1 - x` of `e`, which by the one-point estimate with a rate has a probability of order `x e^λ`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal

namespace MoT.N23

open QuantumZipper

/-- **Case B, error.** For every `x ∈ (0, 1/2]`. -/
theorem caseB_error {κ η c₀ C₀ α : ℝ} (hη : FarRange κ η) (hη2 : 2 * η ≤ 1 - κ / 8) (h1 : OnePointWith κ c₀ C₀ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B P → ∀ (D : Set ℂ) (f : ℂ → ℂ) (z w : ℂ), TwoPoints D f z w → ∀ c c₁ e e' x : ℝ, 0 < e → 10000 * e ≤ c →
      100 * c ≤ c₁ → 100 * c₁ ≤ 1 → 100 * c₁ ≤ ‖z - w‖ → 0 < e' → 10000 * e' ≤ c₁ → 0 < x → x ≤ 1 / 2 →
      P.real {ω | CaseB f (drive κ B ω) z w c c₁ ∧ ¬MainB D f (drive κ B ω) z w c c₁ e ∧ Hits D f (drive κ B ω) z e ∧
          Hits D f (drive κ B ω) w e'} ≤
        C * ((c / ‖z - w‖) ^ (1 / 8 : ℝ) * x ^ (-2 : ℝ) * (e * e') ^ (1 - κ / 8 - η) * (1 + ‖z - w‖ ^ (-(1 - κ / 8))) +
          (e' / c₁) ^ (1 - κ / 8) * e ^ (1 - κ / 8) * (x + e ^ α + (c / ‖z - w‖) ^ (1 / 8 : ℝ) * x ^ (-2 : ℝ))) := by
  sorry

end MoT.N23
