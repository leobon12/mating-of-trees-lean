import MoT.Num.N23_ContDef

/-! # Definitions for Proposition 23.6: the pair of Minkowski lengths

`ξ` is the filling in Lebesgue area time, with law `Sfc.curveLaw γ`; `ℓ^i_x` is the directed frontier walk of colour `i` from
`x`, here `Sfc.walk (γ²) c t i` for `x = ξ(t)`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open IGBlueprint

namespace MoT.N23

/-- `r` is an increasing parametrization of the ray `A` by `[0,∞)`, starting at zero. -/
def IsRayParam (A : Curve) (r : ℝ → ℂ) : Prop :=
  ∃ φ : ℝ → ℝ, ContinuousOn φ (Ici 0) ∧ StrictMonoOn φ (Ici 0) ∧ φ 0 = 0 ∧ Tendsto φ atTop (𝓝 1) ∧
    ∀ s, 0 ≤ s → pt (r s) = A.run (φ s)

/-- `z` is the net Minkowski length of colour `i` between the times `0` and `t` of `c`. With `A` the ray from `c.η t` and `B`
the ray from the origin: in all increasing parametrizations the truncated differences `A((e,∞)) \ B` and `B((e,∞)) \ A` have
finite contents, and the difference of these tends to `z` as `e ↓ 0`; both rays carry content measures, and `z` is the
difference of the masses up to the merger of the two rays. -/
def IsNetContent (γ : ℝ) (c : Contour) (t : ℝ) (i : Side) (z : ℝ) : Prop :=
  let A := Sfc.walk (γ ^ 2) c t i
  let B := Sfc.walk (γ ^ 2) c 0 i
  (∃ r, IsRayParam A r) ∧ (∃ r, IsRayParam B r) ∧
  (∀ r r₀ : ℝ → ℂ, IsRayParam A r → IsRayParam B r₀ → ∃ a b : ℝ → ℝ≥0∞,
    (∀ e : ℝ, 0 < e → a e ≠ ∞ ∧ b e ≠ ∞ ∧ HasContent (dim γ) (r '' Ioi e \ B.finiteTrace) (a e) ∧
      HasContent (dim γ) (r₀ '' Ioi e \ A.finiteTrace) (b e)) ∧
    Tendsto (fun e => (a e).toReal - (b e).toReal) (𝓝[>] 0) (𝓝 z)) ∧
  ∃ mA mB : Measure ℝ, IsContentMeasure (dim γ) A mA ∧ IsContentMeasure (dim γ) B mB ∧
    (A ≠ B → mA (Icc 0 (A.merger B).1) ≠ ∞ ∧ mB (Icc 0 (A.merger B).2) ≠ ∞ ∧
      z = (mA (Icc 0 (A.merger B).1)).toReal - (mB (Icc 0 (A.merger B).2)).toReal)

/-- `H = (H_L, H_R)` is the pair of Minkowski lengths: a Borel function of the curve, almost surely continuous, whose value at
each fixed time is almost surely the net content of the two colours. -/
structure IsContentPair (γ : ℝ) (H : Contour → ℝ → ℝ × ℝ) : Prop where
  meas : Measurable H
  cont : ∀ᵐ c ∂Sfc.curveLaw γ, Continuous (H c)
  value : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, IsNetContent γ c t i (Sfc.coord i (H c t))

end MoT.N23
