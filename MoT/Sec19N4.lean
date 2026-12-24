import IGBlueprint.S32Contour
import IGBlueprint.S76QuantumData

/-! 19.N19.4: the arms of a time, read from its block. Two halves (two theorems, independent of each other)., node N19.4.

Words: `walk`, `outward`, `halfImage`, `quantumCurve`, `Coupled` (Sfc), `Curve.merger`, `tailPairs`, `inBlock`, `ChordChart`,
`IsComp`, `onSphere`, `win`. New words: `BlockChart` (the chart and filling clauses of `IsBlock`, without the field),
`axisEnd` (x_i(u)) and `chartSide`.

The time is 0. `e` is the half (left: past), `V` a block, `f` its chart, `b` its filling in the closed half-plane.
`s > 0` is the time on the side `e`, `t = e.sign * s` the global time; `u` is the parameter of `b.run` at which `b` is at the
point `z` with `f z = η t`. So `u` is a parameter of constant clock speed and is never compared with a time.
`K_u = b.run '' Icc 0 u`, what is left is `b.run '' Icc u 1`.

POINTS A READER SHOULD CHECK FIRST
 (1) Sides. The chart sends the negative ray to the bank on the left as seen going out from the opening. In the past half the
     walk of colour `i` is on the other hand going out, so the side in the chart is `e.select i.opp i`. The node says "past:
     reversed"; please check this against the geometry.
 (2) `x_i(u)` is finite and not 0: `BddAbove` and `0 < axisEnd` (a `sSup` over an unbounded set would be 0).
 (3) "A^i_t up to m_i(0,t) is F of alpha_i(u)": `α.map f = B.part 0 m.1`, `α` a curve (not simple when k > 8/3: the walk hits itself) from `z` to the point
     `x_i(u)` of the ray inside `K_u ∩ (what is left)`. These properties alone may not fix `α` when the two arcs of `u`
     touch (k > 2), so the second theorem says that the pulled back walk is one Borel function of `(b, u)`.
 (4) "The merger is the visit of A^i_0 given by the prime end x_i(u)": `τ` reads the bank on the side of the chart as
     parameters of `A^i_0`, increasing from the opening; the merger has `m.2 = τ x`.
 (5) The second theorem is what N19.5 (a) needs: the same function for both halves and for every block, so that
     length(alpha_i(u)) - bank length of [0, x_i(u)] is a function of the decorated block and `u`.
THE END OF THE RAY. `axisEnd` is the end of the filled INITIAL SEGMENT of the ray. The supremum of all filled points of the
ray is wrong for 2 < gamma^2 < 4: the filling closes a bubble at `y` and fills it from a point `x < y` towards `y`, so `y`
is filled before the ray below it, and the walk merges at `x`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S19

/-- `f` is a chart `(ℍ; 0, ∞)` of the block `V` of the curve `A`, and `b` the filling of `V` seen in this chart. -/
def BlockChart (A : Curve) (V : Region) (f : SphereMap) (b : Curve) : Prop :=
  (∃ x y, ChordChart f V x y) ∧ b.start = pt 0 ∧ b.finish = pole ∧ b.trace = closure half ∧ b.map f = A.inBlock V

/-- The distances from 0 of the points of the ray of side `σ` which `b` has filled up to the parameter `u`. -/
def axisSet (b : Curve) (u : ℝ) (σ : Side) : Set ℝ :=
  {r | 0 ≤ r ∧ ∀ r' ∈ Icc 0 r, realPt (σ.sign * r') ∈ b.run '' Icc 0 u}

/-- `x_i(u)`, as a distance from 0. -/
def axisEnd (b : Curve) (u : ℝ) (σ : Side) : ℝ := sSup (axisSet b u σ)

/-- The side of the chart on which the colour `i` of the half `e` is. -/
def chartSide (e i : Side) : Side := e.select i.opp i

end MoT.S19
