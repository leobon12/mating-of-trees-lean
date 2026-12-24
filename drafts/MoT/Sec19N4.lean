import MoT.SfcCone

/-! 19.N19.4: the arms of a time, read from its block. Two halves (two theorems, independent of each other).
docs/reading/sections-17-20.md, node N19.4.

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

open MoT.Sfc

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

variable {Ω : Type} [MeasurableSpace Ω]

/-- **19.N19.4, first half.** In every block and at almost every time in it, the walk of colour `i` up to its merger with the
root walk is an arc of the filled piece in the chart, ending on the ray of this colour, and the merger is there. -/
theorem n19_4_walk (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (V : Region) (f : SphereMap) (b : Curve), IsComp (onSphere (win (halfImage η 0 e))) V →
        BlockChart (outward η 0 e) V f b → ∀ i : Side,
        let σ := chartSide e i
        let B₀ := walk (γ ^ 2) η 0 i
        ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ici 0) ∧ (∀ r, 0 ≤ r → τ r ∈ unitInterval ∧ B₀.run (τ r) = f (realPt (σ.sign * r))) ∧
          ∀ᵐ s : ℝ, 0 < s → pt (η.η (e.sign * s)) ∈ V →
            ∀ u ∈ unitInterval, ∀ z ∈ half, b.run u = z → f z = pt (η.η (e.sign * s)) →
              let B := walk (γ ^ 2) η (e.sign * s) i
              let m := B.merger B₀
              let X := axisEnd b u σ
              BddAbove (axisSet b u σ) ∧ 0 < X ∧ IsLeast (B.tailPairs B₀) m ∧ m.2 = τ X ∧
                ∃ α : Curve, α.start = z ∧ α.finish = realPt (σ.sign * X) ∧
                  α.trace ⊆ b.run '' Icc 0 u ∩ b.run '' Icc u 1 ∧ α.map f = B.part 0 m.1 := by
  sorry

/-- **19.N19.4, second half.** The walk up to the merger, pulled back to the chart, is one Borel function of the filling and
the parameter. -/
theorem n19_4_arc (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ a : Side → Curve × ℝ → Curve, (∀ σ, Measurable (a σ)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          ∀ (e : Side) (V : Region) (f : SphereMap) (b : Curve), IsComp (onSphere (win (halfImage η 0 e))) V →
            BlockChart (outward η 0 e) V f b → ∀ i : Side,
            ∀ᵐ s : ℝ, 0 < s → pt (η.η (e.sign * s)) ∈ V →
              ∀ u ∈ unitInterval, ∀ z ∈ half, b.run u = z → f z = pt (η.η (e.sign * s)) →
                let B := walk (γ ^ 2) η (e.sign * s) i
                ∀ α : Curve, α.trace ⊆ closure half → α.map f = B.part 0 (B.merger (walk (γ ^ 2) η 0 i)).1 →
                  α = a (chartSide e i) (b, u) := by
  sorry

end MoT.S19
