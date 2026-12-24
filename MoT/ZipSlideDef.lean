import MoT.ZipCode

/-! # Definitions and lemmas for `ZipSlide` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Zip

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}
  {F : (e : Side) → Ω → For.Forest γ e.opp}

/-! ## Section 34 -/

/-- The process of side `e` as a function on `ℝ`; only `t ≥ 0` is used. -/
def netReal (γ : ℝ) (x : HField × Curve) (e : Side) (t : ℝ) : ℝ := netPath γ x e t.toNNReal

/-- `|F^u(y)|`: the place, in the chart after the cut at capacity time `t`, of the original real point at distance `y` on side `e`. -/
def imgPos (a : Stage) (e : Side) (t : ℝ≥0) (y : ℝ) : ℝ := e.sign * (a.centered t ((e.sign * y : ℝ) : ℂ)).re

/-- `ν_{g^* h}([0, F(y)]) - ν_h([0, y])`, with ordinary boundary length on the open banks and no mass at the marked tip. -/
def bankDiff (γ : ℝ) (x : HField × Curve) (e : Side) (t : ℝ≥0) (y : ℝ) : ℝ :=
  (bankLen γ (cutField γ x.1 (capOf x.2) t) e (Ioc 0 (imgPos (capOf x.2) e t y))).toReal - (bankLen γ x.1 e (Ioc 0 y)).toReal

/-- The net change of the length of the bank `e`, computed with one point beyond the outermost hit. -/
def netChange (γ : ℝ) (x : HField × Curve) (e : Side) (u : ℝ≥0) : ℝ :=
  bankDiff γ x e (qnt γ x u) (outer (capOf x.2) e (qnt γ x u) + 1)

end MoT.Zip
