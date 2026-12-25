import MoT.Num.N23_C3Q7
import MoT.Num.N23_C3Q8Proof
import QuantumZipper.SLE.Defs
import Mathlib.Probability.BrownianMotion.Basic

/-! # The one-point probability in another domain -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal Real

namespace MoT.N23

/-- **The one-point estimate in a domain** (Lawler and Rezaei, arXiv 1211.4146v2, Proposition 4.3). Let `f` map the open set `D`
conformally onto the upper half-plane, so that the curve in `D` is the preimage of the chordal curve. If the disc `B(z, R)` lies
in `D` and `0 < ε ≤ R / 2`, the probability that the curve meets `B(z, ε)` is
`c (ε |f'(z)| / Im f(z))^{1 - κ/8} sin^{8/κ-1}(arg f(z)) (1 + O((ε / R)^β))`, with constants depending on `κ` only. -/
theorem one_point_domain {κ : ℝ} (hκ : κ ∈ Ioo 0 4) :
    ∃ c C β : ℝ, 0 < c ∧ 0 < C ∧ 0 < β ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ (D : Set ℂ) (f : ℂ → ℂ), IsOpen D → DifferentiableOn ℂ f D →
      BijOn f D {w | 0 < w.im} → ∀ (z : ℂ) (R ε : ℝ), ball z R ⊆ D → 0 < ε → ε ≤ R / 2 →
      |P.real {ω | (f '' ball z ε ∩ QuantumZipper.sleTrace κ B ω '' Ici 0).Nonempty} -
          c * ((ε * ‖deriv f z‖ / (f z).im) ^ (1 - κ / 8) * Real.sin (Complex.arg (f z)) ^ (8 / κ - 1))| ≤
        C * ((ε * ‖deriv f z‖ / (f z).im) ^ (1 - κ / 8) * Real.sin (Complex.arg (f z)) ^ (8 / κ - 1)) * (ε / R) ^ β :=
  one_point_domain_of_estimate hκ image_ball_between (one_point_rate hκ)

end MoT.N23
