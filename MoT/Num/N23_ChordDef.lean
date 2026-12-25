import MoT.Num.N23_ContDef

/-! # The Green function and the dyadic squares

The definitions which the statement `chord_content` of `N23_Chord` uses, in a file which does not contain that statement,
so that its proof can use them. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint

namespace MoT.N23

/-- The one-point Green function of chordal `SLE_{γ²}` up to a constant, `(Im z)^{d-2} (sin arg z)^{8/γ²-1}`. -/
def green (γ : ℝ) (z : ℂ) : ℝ := z.im ^ (dim γ - 2) * (z.im / ‖z‖) ^ (8 / γ ^ 2 - 1)

/-- The dyadic square `[j2^{-n}, (j+1)2^{-n}) × i[k2^{-n}, (k+1)2^{-n})`. -/
def dyadicSquare (n j : ℤ) (k : ℕ) : Set ℂ :=
  {z | z.re ∈ Ico ((j : ℝ) * (2 : ℝ) ^ (-n)) (((j : ℝ) + 1) * (2 : ℝ) ^ (-n)) ∧
    z.im ∈ Ico ((k : ℝ) * (2 : ℝ) ^ (-n)) (((k : ℝ) + 1) * (2 : ℝ) ^ (-n))}

end MoT.N23
