import MoT.Num.N23_Chord
import MoT.Num.N23_6Def

/-! # The definitions of the root of 23.5 and 23.6

They are used by the lemmas of `N23_Root.lean` and by the files which prove them. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23

/-- The conclusion of `chord_content`, for the choice `m`. -/
def IsChordContent (γ : ℝ) (m : Curve → Measure ℝ) : Prop :=
  Measurable m ∧ (∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, IsContentMeasure (dim γ) A (m A)) ∧
    ∃ C : ℝ≥0, ∀ (n j : ℤ) (k : ℕ), 0 < k →
      ∫⁻ A, ((m A).map (point A) (dyadicSquare n j k)) ^ 2 ∂adjLaw (γ ^ 2) 0 0 ≤
        C * ENNReal.ofReal ((2 : ℝ) ^ (-(dim γ) * (n : ℝ))) *
          ∫⁻ z in dyadicSquare n j k, ENNReal.ofReal (green γ z)

/-- `ρ` has finite `p`-energy on every compact part of `ℍ`. -/
def HasFiniteEnergy (ρ : Measure ℂ) (p : ℝ) : Prop :=
  ∀ K : Set ℂ, K ⊆ IGBlueprint.H → IsCompact K → ∫⁻ z in K, ∫⁻ w in K, edist z w ^ (-p) ∂ρ ∂ρ < ⊤

/-- `z` is the difference of the content masses, up to their merger, of the rays of colour `i` from `c.η t` and from `0`. -/
def IsNetMass (γ : ℝ) (c : Contour) (t : ℝ) (i : Side) (z : ℝ) : Prop :=
  let A := Sfc.walk (γ ^ 2) c t i
  let B := Sfc.walk (γ ^ 2) c 0 i
  ∃ mA mB : Measure ℝ, IsContentMeasure (dim γ) A mA ∧ IsContentMeasure (dim γ) B mB ∧ (A = B → z = 0) ∧
    (A ≠ B → mA (Icc 0 (A.merger B).1) ≠ ∞ ∧ mB (Icc 0 (A.merger B).2) ≠ ∞ ∧
      z = (mA (Icc 0 (A.merger B).1)).toReal - (mB (Icc 0 (A.merger B).2)).toReal)

/-- A Borel continuous pair whose value at each fixed time is almost surely the net mass. -/
structure IsMassPair (γ : ℝ) (H : Contour → ℝ → ℝ × ℝ) : Prop where
  meas : Measurable H
  cont : ∀ c, Continuous (H c)
  value : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, IsNetMass γ c t i (Sfc.coord i (H c t))

end MoT.N23
