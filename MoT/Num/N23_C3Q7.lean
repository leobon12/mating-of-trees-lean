import MoT.Num.N23_C3Q1
import MoT.Num.N23_C3Q3
import MoT.Num.N23_C3L3
import MoT.Num.N23_C3Q5
import MoT.Num.N23_C3Q7Proof
import QuantumZipper.SLE.Defs
import Mathlib.Probability.BrownianMotion.Basic

/-! # The one-point probability for the distance, with a rate -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal Real

namespace MoT.N23

/-- **The one-point estimate with a rate** (Lawler and Rezaei, arXiv 1211.4146v2, Theorem 4.2): for every `0 < ε < Im z / 2`,
`P{dist(z, γ) < ε} = c (ε / Im z)^{1 - κ/8} sin^{8/κ-1}(arg z) (1 + O((ε / Im z)^β))`, with `c`, `β` and the constant of the
error depending on `κ` only. -/
theorem one_point_rate {κ : ℝ} (hκ : κ ∈ Ioo 0 4) :
    ∃ c C β : ℝ, 0 < c ∧ 0 < C ∧ 0 < β ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ z : ℂ, 0 < z.im → ∀ ε : ℝ, 0 < ε → ε < z.im / 2 →
      |P.real {ω | infDist z (QuantumZipper.sleTrace κ B ω '' Ici 0) < ε} -
          c * ((ε / z.im) ^ (1 - κ / 8) * Real.sin (Complex.arg z) ^ (8 / κ - 1))| ≤
        C * ((ε / z.im) ^ (1 - κ / 8) * Real.sin (Complex.arg z) ^ (8 / κ - 1)) * (ε / z.im) ^ β :=
  one_point_rate_of_distortion hκ (tilt_identity hκ) (tiltEq_mono hκ.1) (stationary_copy hκ) image_ball_between

end MoT.N23
