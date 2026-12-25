import MoT.Num.N23_FarBDef
import QuantumZipper.SLE.Defs
import Mathlib.Probability.BrownianMotion.Basic

/-! # Definitions for the decorrelation estimate of the chord

`κ ∈ (0,4)`, `λ = 1 - κ/8`. The curve lives in an open set `D` which `f` maps conformally onto the upper half-plane; it is the
preimage of the chordal curve. For two points `z`, `w` at distance at least `1` from the complement of `D` the estimate says that
`E[Q_r(z) Q_r(w)]` is small, where `Q_r(z)` compares the events that the curve comes within `e^{-r}` and within `e^{-r-δ}` of `z`
(Lawler and Rezaei, arXiv 1211.4146v2, Theorem 3.2). The proof here is another one: it stops the curve when the conformal radius of
one of the points reaches a level, and uses no crosscuts.

For `κ < 4` a given point is almost surely never swallowed, so the events below carry no clause for swallowed points. The radius
`slitRad` is half the conformal radius; it lies between one half and twice the distance to the boundary. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal

namespace MoT.N23

open QuantumZipper

/-- `Q_r(z) = e^{λr} (1{the curve meets B(z,e^{-r})} - e^{δλ} 1{the curve meets B(z,e^{-r-δ})})`. -/
def hitDiff (κ : ℝ) (D : Set ℂ) (f : ℂ → ℂ) (U : ℝ → ℝ) (z : ℂ) (r δ : ℝ) : ℝ :=
  Real.exp ((1 - κ / 8) * r) *
    ({V | Hits D f V z (Real.exp (-r))}.indicator 1 U -
      Real.exp (δ * (1 - κ / 8)) * {V | Hits D f V z (Real.exp (-(r + δ)))}.indicator 1 U)

/-- The preimage under `f` of the curve driven by `U`, up to time `t`, meets the disc `B(z,e)`, inside `D`. -/
def HitsBy (D : Set ℂ) (f : ℂ → ℂ) (U : ℝ → ℝ) (z : ℂ) (e t : ℝ) : Prop :=
  (f '' (ball z e ∩ D) ∩ trace U '' Icc 0 t).Nonempty

/-- **Case A**: at some time both radii are between `c` and `c₁`. -/
def CaseA (f : ℂ → ℂ) (U : ℝ → ℝ) (z w : ℂ) (c c₁ : ℝ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ slitRad f U z t ∈ Icc c c₁ ∧ slitRad f U w t ∈ Icc c c₁

/-- **Case B**: at some time the radius of `z` is below `c` and the radius of `w` is still above `c₁`. -/
def CaseB (f : ℂ → ℂ) (U : ℝ → ℝ) (z w : ℂ) (c c₁ : ℝ) : Prop :=
  ∃ s : ℝ, 0 ≤ s ∧ slitRad f U z s < c ∧ c₁ < slitRad f U w s

/-- The main part of case B: the curve meets `B(z,e)` before the time `t` at which the radius of `w` is `c₁/8`. The gap between
`c₁` and `c₁/8` makes the tip come close to `w` between the two times. -/
def MainB (D : Set ℂ) (f : ℂ → ℂ) (U : ℝ → ℝ) (z w : ℂ) (c c₁ e : ℝ) : Prop :=
  ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ slitRad f U z s < c ∧ c₁ < slitRad f U w s ∧ slitRad f U w t = c₁ / 8 ∧ HitsBy D f U z e t

/-- The one-point estimate with a rate, in every domain, with the constants `c₀`, `C₀` and the rate `α`: the statement of
`one_point_domain`. It is a hypothesis in this group of files. -/
def OnePointWith (κ c₀ C₀ α : ℝ) : Prop :=
  0 < c₀ ∧ 0 < C₀ ∧ 0 < α ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ (D : Set ℂ) (f : ℂ → ℂ), IsOpen D → DifferentiableOn ℂ f D →
    BijOn f D {w | 0 < w.im} → ∀ (z : ℂ) (R ε : ℝ), ball z R ⊆ D → 0 < ε → ε ≤ R / 2 →
    |P.real {ω | (f '' ball z ε ∩ QuantumZipper.sleTrace κ B ω '' Ici 0).Nonempty} -
        c₀ * ((ε * ‖deriv f z‖ / (f z).im) ^ (1 - κ / 8) * Real.sin (Complex.arg (f z)) ^ (8 / κ - 1))| ≤
      C₀ * ((ε * ‖deriv f z‖ / (f z).im) ^ (1 - κ / 8) * Real.sin (Complex.arg (f z)) ^ (8 / κ - 1)) * (ε / R) ^ α

/-- The situation of the estimate: `f` maps the open set `D` conformally onto the upper half-plane, and the unit discs about the
two different points `z`, `w` lie in `D`. -/
structure TwoPoints (D : Set ℂ) (f : ℂ → ℂ) (z w : ℂ) : Prop where
  isOpen : IsOpen D
  holo : DifferentiableOn ℂ f D
  bij : BijOn f D {u | 0 < u.im}
  left : ball z 1 ⊆ D
  right : ball w 1 ⊆ D
  ne : z ≠ w

theorem TwoPoints.symm {D : Set ℂ} {f : ℂ → ℂ} {z w : ℂ} (h : TwoPoints D f z w) : TwoPoints D f w z :=
  ⟨h.isOpen, h.holo, h.bij, h.right, h.left, h.ne.symm⟩

end MoT.N23
