import MoT.Num.N23_C3Def
import QuantumZipper.SLE.Defs

/-! # The restart of the chord at a fixed clock time: the statement

Seen from `z`, at the clock time `s` the future of the curve is again a chordal curve. The disc about `z` is carried by the
Loewner map to a set that lies between two discs about the image of `z`. Hence the probability that the curve comes within `ε`
of `z` lies between two averages, over the angle at the clock time `s`, of the same probability for a point of modulus one. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace MoT.N23

/-- The probability that the curve driven by `B` comes within `v sin φ` of the point `e^{iφ}`. -/
def hitProb (κ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (φ v : ℝ) : ℝ :=
  P.real {ω | infDist (Complex.exp (φ * Complex.I)) (QuantumZipper.sleTrace κ B ω '' Ici 0) < v * Real.sin φ}

/-- **Restart at a fixed clock time.** `Θ` is the angle on the event `A` that the clock time `s` is reached; `v` is `ε`
divided by the conformal radius at that time. -/
def RestartSandwich (κ : ℝ) : Prop :=
  ∃ K v₀ : ℝ, 0 < K ∧ 0 < v₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
    (∀ v : ℝ, Measurable fun φ => hitProb κ P B φ v) ∧
    ∀ z : ℂ, 0 < z.im → ∀ s : ℝ≥0, ∃ (Θ : Ω → ℝ) (A : Set Ω), Measurable Θ ∧ MeasurableSet A ∧
      (∀ E : Set ℝ, MeasurableSet E → P (angleEvent κ B z s E) = P (A ∩ Θ ⁻¹' E)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ v : ℝ, v = ε / z.im * Real.exp (4 / κ * s) → v ≤ v₀ →
        (∫ ω in A, hitProb κ P B (Θ ω) (v * (1 - K * v)) ∂P ≤
            P.real {ω | infDist z (QuantumZipper.sleTrace κ B ω '' Ici 0) < ε}) ∧
          P.real {ω | infDist z (QuantumZipper.sleTrace κ B ω '' Ici 0) < ε} ≤
            ∫ ω in A, hitProb κ P B (Θ ω) (v * (1 + K * v)) ∂P

end MoT.N23
