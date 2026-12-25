import MoT.Num.N23_C4CaseB1

/-! # Case B, the main part

At the time at which the radius of `w` is `c₁/8` the disc `B(w, c₁/16)` lies in what is left of the domain, and the event `MainB`
belongs to the past. The one-point estimate with its rate in the rest of the domain gives the probability of meeting `B(w,e')` up to
a relative error `(e'/c₁)^α`, and its main term is exactly proportional to `e'^λ`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal

namespace MoT.N23

open QuantumZipper

/-- **Case B, main part.** -/
theorem caseB_main {κ η c₀ C₀ α : ℝ} (hη : FarRange κ η) (hη2 : 2 * η ≤ 1 - κ / 8) (h1 : OnePointWith κ c₀ C₀ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B P → ∀ (D : Set ℂ) (f : ℂ → ℂ) (z w : ℂ), TwoPoints D f z w → ∀ c c₁ e e₁ e₂ : ℝ, 0 < e → e ≤ 1 →
      0 < e₂ → e₂ ≤ e₁ → 10000 * e₁ ≤ c₁ → 100 * c₁ ≤ 1 →
      |e₁ ^ (-(1 - κ / 8)) * P.real {ω | MainB D f (drive κ B ω) z w c c₁ e ∧ Hits D f (drive κ B ω) w e₁} -
          e₂ ^ (-(1 - κ / 8)) * P.real {ω | MainB D f (drive κ B ω) z w c c₁ e ∧ Hits D f (drive κ B ω) w e₂}| ≤
        C * (c₁ ^ (-(1 - κ / 8)) * (e₁ / c₁) ^ α * (e * c₁) ^ (1 - κ / 8 - η) * (1 + ‖z - w‖ ^ (-(1 - κ / 8)))) := by
  exact caseB_main_proof hη hη2 h1

end MoT.N23
