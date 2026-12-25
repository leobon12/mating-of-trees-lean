import QuantumZipper.Proofs.RS.OnePointState
import IGBlueprint.RadialMarkov

/-! # Definitions for the sharp one-point estimate of the chord

`κ ∈ (0,4)`. Seen from a point `z` of the upper half-plane, chordal `SLE_κ` is run in the clock `s` in which the logarithm of
the conformal radius decreases at the constant rate `4/κ`. In this clock the angle `θ = arg f_t(z)` solves
`dθ = (1 - 4/κ) cot θ ds + dW` until `z` is swallowed; tilted by the one-point martingale it solves `dθ = (4/κ) cot θ ds + dW`
and stays in `(0,π)` for ever (Lawler and Rezaei, arXiv 1211.4146v2, Section 4.1; their `a` is `2/κ` and `s` is the clock of
their `θ̂`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.N23

/-- The tilted angle: a continuous path in `(0,π)` with `θ_s = θ_0 + W_s + (4/κ) ∫_0^s cot θ_u du`. -/
def TiltEq (κ : ℝ) (W θ : ℝ≥0 → ℝ) : Prop :=
  Continuous θ ∧ (∀ s, θ s ∈ Ioo 0 π) ∧
    ∀ s : ℝ≥0, θ s = θ 0 + W s + 4 / κ * ∫ u in (0 : ℝ)..s, Real.cot (θ u.toNNReal)

/-- The invariant law of the tilted angle: density proportional to `sin^{8/κ}` on `(0,π)`. -/
def tiltLaw (κ : ℝ) : Measure ℝ :=
  IGBlueprint.normalize (IGBlueprint.weight (volume.restrict (Ioo 0 π)) fun x => Real.sin x ^ (8 / κ))

/-- `θ` is a tilted angle started from the point `x`, driven by the Brownian motion `W`, on a probability space `(Ω, P)`. -/
structure IsTiltedAngle (κ x : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W θ : ℝ≥0 → Ω → ℝ) : Prop where
  brownian : IsBrownianReal W P
  measurable : ∀ s, Measurable (θ s)
  start : ∀ᵐ ω ∂P, θ 0 ω = x
  equation : ∀ᵐ ω ∂P, TiltEq κ (fun s => W s ω) fun s => θ s ω

/-- The event that the curve reaches the clock time `s` before it swallows `z`, and that the angle is then in `A`. The
conformal radius is normalised to be `Im z` at the start, and it decreases strictly, so that the time `t` is unique. -/
def angleEvent (κ : ℝ) {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (z : ℂ) (s : ℝ) (A : Set ℝ) : Set Ω :=
  {ω | ∃ t : ℝ, 0 ≤ t ∧ z ∉ QuantumZipper.fwdHull (QuantumZipper.drive κ B ω) t ∧
    QuantumZipper.FwdClock.fwdLogCR (QuantumZipper.drive κ B ω) t z = Real.log z.im - 4 / κ * s ∧
    Complex.arg (QuantumZipper.fwdMap (QuantumZipper.drive κ B ω) t z) ∈ A}

end MoT.N23
