import IGBlueprint.S76QuantumData
import MoT.SfcSides
import MoT.SfcTree

/-!
# 21.H1 and 21.H2: links respect the intrinsic half; records are the banks (statements on paper, no proofs)

paper/proof.tex, the proof of
Theorem t:fibers and the paragraphs on records and banks around it. `0 < γ < 2`. One event, then all cuts `a` in a specified list `T : ℕ → ℝ` or rational, and both sides `e` (`.right` future,
`.left` past); a constant list gives any specified deterministic cut.
Times of the half are read outwards: `u ≥ 0` is the time `a + e.sign * u`. No quotient space and no curve parameter is used:
a point of the intrinsic half is named by a component `V` of the open half and a point of the closed half-plane in its chart.

`BlockChart` and `chartSide` are the words of 19.N19.4. New:
`timesIn`, `landing`, `halfSame` (the "equal points of the intrinsic half" of the reading; `u = v` for the residual times,
which by 22.C1 are visited once), `IsRec`.
`landing` is the closure of the graph `{(w, u) : f w = η(a + e.sign * u)}` over the open half-plane; `f` is continuous on the
closed half-plane (`Extended`), and the times in `V` are dense in its traversal interval, so the graph has one `w` for each
time of the closed traversal interval and none elsewhere.
Traversal intervals are never written with `sInf`, `sSup`: for `k ≤ 2` there is one bead, with an unbounded interval.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sec21H

open MoT MoT.Sfc

/-- `f` is a chart `(ℍ; 0, ∞)` of the block `V` of the curve `A`, and `b` the filling of `V` seen in this chart. -/
def BlockChart (A : Curve) (V : Region) (f : SphereMap) (b : Curve) : Prop :=
  (∃ x y, ChordChart f V x y) ∧ b.start = pt 0 ∧ b.finish = pole ∧ b.trace = closure half ∧ b.map f = A.inBlock V

/-- The side of the chart on which the colour `i` of the half `e` is. -/
def chartSide (e i : Side) : Side := e.select i.opp i

/-- The outward times at which the curve is in `V`. -/
def timesIn (c : Contour) (a : ℝ) (e : Side) (V : Region) : Set ℝ := {u | 0 ≤ u ∧ pt (c.η (a + e.sign * u)) ∈ V}

/-- `(w, u)`: at the outward time `u` the curve lands at the point `w` of the chart `f`. -/
def landing (c : Contour) (a : ℝ) (e : Side) (f : SphereMap) : Set (Sph × ℝ) :=
  closure {q | 0 ≤ q.2 ∧ q.1 ∈ half ∧ f q.1 = pt (c.η (a + e.sign * q.2))}

/-- The outward times `u`, `v` give the same point of the intrinsic half. -/
def halfSame (c : Contour) (a : ℝ) (e : Side) (u v : ℝ) : Prop :=
  u = v ∨ ∃ (V : Region) (f : SphereMap) (b : Curve), IsComp (onSphere (win (halfImage c a e))) V ∧
    BlockChart (outward c a e) V f b ∧ ∃ w, (w, u) ∈ landing c a e f ∧ (w, v) ∈ landing c a e f

/-- `T` is a record (running minimum, weak) of the coordinate of colour `i` of the outward pair `z`. -/
def IsRec (z : ℝ → ℝ × ℝ) (i : Side) (T : ℝ) : Prop := 0 ≤ T ∧ ∀ s ∈ Icc 0 T, coord i (z T) ≤ coord i (z s)

end MoT.Sec21H
