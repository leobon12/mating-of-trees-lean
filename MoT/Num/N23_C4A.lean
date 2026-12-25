import MoT.Num.N23_C4AProof

/-! # Case A: the curve comes to a middle distance of both points before it comes close to one

At some time before the time of `CaseA` the sine of one of the two points is at most `C (c₁/|z-w|)^{1/8}`; from there the curve has
to come closer to this point again, and this has a probability of the order of the sine, also after weighting with the
supermartingale of the other point. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal

namespace MoT.N23

open QuantumZipper

/-- **Case A.** The two-point bound with a small loss, times `(c₁/|z-w|)^{1/8}`. -/
theorem caseA_le {κ η : ℝ} (hη : FarRange κ η) (hη2 : 2 * η ≤ 1 - κ / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B P → ∀ (D : Set ℂ) (f : ℂ → ℂ) (z w : ℂ), TwoPoints D f z w → ∀ c c₁ e : ℝ, 0 < e → 10000 * e ≤ c →
      100 * c ≤ c₁ → 100 * c₁ ≤ 1 → 100 * c₁ ≤ ‖z - w‖ →
      P.real {ω | CaseA f (drive κ B ω) z w c c₁ ∧ Hits D f (drive κ B ω) z e ∧ Hits D f (drive κ B ω) w e} ≤
        C * ((c₁ / ‖z - w‖) ^ (1 / 8 : ℝ) * (e * e) ^ (1 - κ / 8 - η) * (1 + ‖z - w‖ ^ (-(1 - κ / 8)))) := by
  exact caseA_le' hη hη2

end MoT.N23
