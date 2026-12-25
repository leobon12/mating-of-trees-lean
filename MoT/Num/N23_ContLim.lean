import MoT.Num.N23_ChordDef

/-! # Definitions for the content of the chord on dyadic squares

The chord has the law `adjLaw (γ^2) 0 0`, `0 < γ < 2`, and `d = 1 + γ²/8`. For a square `S` the scaled area
`boxApprox d A S r` is `e^{(2-d)r}` times the area of the points of `S` at distance at most `e^{-r}` from the curve, and
`boxLim d A S` is its limit as `r → ∞`. Only the squares `dyadicSquare n j k` with `k ≥ 1` occur; their closures lie in the
open half-plane. Source: Lawler and Rezaei, arXiv 1211.4146, Section 3 (there `J_r(Γ)`).

The two inputs from the law of the curve are `OnePoint` and `PairStep`; of the latter only the weaker forms `SquareStep` and
`StepBound` are used. They are statements to be proved, not theorems of this file. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint

namespace MoT.N23

/-- The scaled area `e^{(2-d)r} · area {z ∈ S : dist (z, A) ≤ e^{-r}}`. The point at infinity of the curve is left out. -/
def boxApprox (d : ℝ) (A : Curve) (S : Set ℂ) (r : ℝ) : ℝ≥0∞ :=
  volume (S ∩ {z | Metric.infDist z A.finiteTrace ≤ Real.exp (-r)}) * ENNReal.ofReal (Real.exp ((2 - d) * r))

/-- The upper limit of the scaled area as `r → ∞` through the reals. Where the limit exists it is the limit. -/
def boxLim (d : ℝ) (A : Curve) (S : Set ℂ) : ℝ≥0∞ := limsup (boxApprox d A S) atTop

/-- The squares of level `m` in the closed upper half-plane whose closure meets the boundary of `S`. -/
def strip (S : Set ℂ) (m : ℤ) : Set ℂ :=
  ⋃ (j : ℤ) (k : ℕ) (_ : (closure (dyadicSquare m j k) ∩ frontier S).Nonempty), dyadicSquare m j k

/-- The limits on squares: they exist and are finite, they add over the four children, they vanish in the limit on thin strips
along the sides of a square, and they are zero on a square whose closure does not meet the curve. -/
structure BoxLimits (d : ℝ) (A : Curve) : Prop where
  conv : ∀ (n j : ℤ) (k : ℕ), 0 < k →
    Tendsto (boxApprox d A (dyadicSquare n j k)) atTop (𝓝 (boxLim d A (dyadicSquare n j k)))
  finite : ∀ (n j : ℤ) (k : ℕ), 0 < k → boxLim d A (dyadicSquare n j k) ≠ ∞
  children : ∀ (n j : ℤ) (k : ℕ), 0 < k → boxLim d A (dyadicSquare n j k) =
    ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, boxLim d A (dyadicSquare (n + 1) (2 * j + a) (2 * k + b))
  strips : ∀ (n j : ℤ) (k : ℕ), 0 < k →
    Tendsto (fun m : ℕ => boxLim d A (strip (dyadicSquare n j k) m)) atTop (𝓝 0)
  off : ∀ (n j : ℤ) (k : ℕ), 0 < k → Disjoint (closure (dyadicSquare n j k)) A.finiteTrace →
    boxLim d A (dyadicSquare n j k) = 0

/-- On every compact part of the open half-plane the largest limit on a square of level `n` tends to zero as `n → ∞`. -/
def SmallBoxes (d : ℝ) (A : Curve) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ IGBlueprint.H →
    Tendsto (fun n : ℕ => ⨆ (j : ℤ) (k : ℕ) (_ : 0 < k) (_ : dyadicSquare n j k ⊆ K), boxLim d A (dyadicSquare n j k))
      atTop (𝓝 0)

/-- `IsContentMeasure` without its last clause, that every arc has positive content. -/
structure IsArcMeasure (d : ℝ) (A : Curve) (m : Measure ℝ) : Prop where
  supp : m (Ioo 0 1)ᶜ = 0
  content : ∀ s t : ℝ, 0 < s → s ≤ t → t < 1 → HasContent d (arc A s t) (m (Icc s t))
  finite : ∀ s t : ℝ, 0 < s → t < 1 → m (Icc s t) ≠ ∞
  diffuse : ∀ t : ℝ, m {t} = 0

/-- The image of `m` on the plane gives every square its limit. -/
def BoxMass (d : ℝ) (A : Curve) (m : Measure ℝ) : Prop :=
  ∀ (n j : ℤ) (k : ℕ), 0 < k → m.map (point A) (dyadicSquare n j k) = boxLim d A (dyadicSquare n j k)

/-- The two-sided bound for the probability that the chord comes within `e` of the point `z`, up to constants, for `e < Im z / 2`. -/
def OnePoint (γ : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : ℂ, 0 < z.im → ∀ e : ℝ, 0 < e → e < z.im / 2 →
    ENNReal.ofReal (c * green γ z * e ^ (2 - dim γ)) ≤ adjLaw (γ ^ 2) 0 0 {A | Metric.infDist z A.finiteTrace ≤ e} ∧
      adjLaw (γ ^ 2) 0 0 {A | Metric.infDist z A.finiteTrace ≤ e} ≤ ENNReal.ofReal (C * green γ z * e ^ (2 - dim γ))

/-- The mean square of the change of the scaled area on `S` between `r` and `r + δ`. The scaled area is finite on bounded sets. -/
def stepSq (γ : ℝ) (S : Set ℂ) (δ r : ℝ) : ℝ≥0∞ :=
  ∫⁻ A, ENNReal.ofReal (((boxApprox (dim γ) A S (r + δ)).toReal - (boxApprox (dim γ) A S r).toReal) ^ 2)
    ∂adjLaw (γ ^ 2) 0 0

/-- The scaled areas at two near scales are close in mean square, with constants which may depend on the square and on the step. -/
def StepBound (γ : ℝ) : Prop :=
  ∀ (n j : ℤ) (k : ℕ), 0 < k → ∀ δ ∈ Ioo (0 : ℝ) (1 / 10), ∃ C β r₀ : ℝ, 0 < β ∧
    ∀ r : ℝ, r₀ ≤ r → stepSq γ (dyadicSquare n j k) δ r ≤ ENNReal.ofReal (C * Real.exp (-β * r))

/-- The change of the scaled indicator at the point `z` between `r` and `r + δ` (there `Q_r^δ(z)`). -/
def pointStep (d : ℝ) (A : Curve) (δ r : ℝ) (z : ℂ) : ℝ :=
  (if Metric.infDist z A.finiteTrace ≤ Real.exp (-r) then Real.exp ((2 - d) * r) else 0) -
    if Metric.infDist z A.finiteTrace ≤ Real.exp (-(r + δ)) then Real.exp ((2 - d) * (r + δ)) else 0

/-- **The bound for pairs of points.** The source (Theorem 3.2) has `|z-w|^{β-2}` in place of the maximum; the maximum is the weaker
claim for points far apart, and the pieces use only pairs in one square of side one, where `|z-w| ≤ √2`. The case `z = w` is left
out on purpose: there the power is read as `0` and the claim would be false. -/
def PairStep (γ : ℝ) : Prop :=
  ∃ C β : ℝ, 0 < β ∧ ∀ δ ∈ Ioo (0 : ℝ) (1 / 10), ∀ r : ℝ, 0 ≤ r → ∀ z w : ℂ, 1 ≤ z.im → 1 ≤ w.im → z ≠ w →
    ∫ A, pointStep (dim γ) A δ r z * pointStep (dim γ) A δ r w ∂adjLaw (γ ^ 2) 0 0 ≤
      C * Real.exp (-β * r) * max 1 (‖z - w‖ ^ (β - 2))

/-- `StepBound` with one constant and one exponent for all squares of side one with `Im z ≥ 1`. It follows from `PairStep`
(`squareStep_of_pairStep` in `N23_C6`). No factor `G` is asked for. -/
def SquareStep (γ : ℝ) : Prop :=
  ∃ C β : ℝ, 0 < β ∧ ∀ (j : ℤ) (k : ℕ), 0 < k → ∀ δ ∈ Ioo (0 : ℝ) (1 / 10), ∀ r : ℝ, 0 ≤ r →
    stepSq γ (dyadicSquare 0 j k) δ r ≤ ENNReal.ofReal (C * Real.exp (-β * r))

/-- The second moment of the limit on a square of side `s = 2^{-n}` is at most `C s^{2d}`, with one `C`. This is weaker than the
last clause of `chord_content`, which has the factor `s^d ∫_S G` instead. -/
def SquareMoment (γ : ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ (n j : ℤ) (k : ℕ), 0 < k →
    ∫⁻ A, boxLim (dim γ) A (dyadicSquare n j k) ^ 2 ∂adjLaw (γ ^ 2) 0 0 ≤
      C * ENNReal.ofReal ((2 : ℝ) ^ (-(2 * dim γ) * (n : ℝ)))

end MoT.N23
