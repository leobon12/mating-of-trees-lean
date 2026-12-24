import MoT.SfcCone

/-!
# 21.H1 and 21.H2: links respect the intrinsic half; records are the banks (statements on paper, no proofs)

`docs/reading/sections-21-22.md`, nodes H1 and H2, and section 4 (words `halfRel`, `β_i`); paper/proof.tex, the proof of
Theorem t:fibers and the paragraphs on records and banks around it. `0 < γ < 2`. One event, then all cuts `a` in a specified list `T : ℕ → ℝ` or rational, and both sides `e` (`.right` future,
`.left` past); a constant list gives any specified deterministic cut.
Times of the half are read outwards: `u ≥ 0` is the time `a + e.sign * u`. No quotient space and no curve parameter is used:
a point of the intrinsic half is named by a component `V` of the open half and a point of the closed half-plane in its chart.

WORDS. `BlockChart` and `chartSide` are the words of 19.N19.4. New:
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

/-- **21.H1.** Two times of one half which are linked in one colour give the same point of the intrinsic half. -/
theorem h21_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (T : ℕ → ℝ) :
    ∀ᵐ x ∂P, ∀ a ∈ range T ∪ range ((↑) : ℚ → ℝ), ∀ (e : Side),
      let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      ∀ (i : Side) (u v : ℝ), 0 ≤ u → 0 ≤ v →
        (a + e.sign * u, a + e.sign * v) ∈ treeRel (fun t => coord i (Z t)) → halfSame η a e u v := by
  sorry

/-- **21.H2, where a record is.** Every block has a chart; for every choice `F` of charts, at a record time `τ` of colour `i`
at level `-x`: (a) if `τ` is inside the traversal of a block `V`, the curve is on the bank of colour `i` of its chart, and `x`
is the total bank length of the earlier blocks plus the length of the bank from `0` to that point; (b) if `τ` is inside no
traversal (a pinch), `x` is the total bank length of the blocks already closed. -/
theorem h21_2_record (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (T : ℕ → ℝ) :
    ∀ᵐ x ∂P, ∀ a ∈ range T ∪ range ((↑) : ℚ → ℝ), ∀ (e : Side),
      let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      let z : ℝ → ℝ × ℝ := fun u => Z (a + e.sign * u) - Z a
      let W := onSphere (win (halfImage η a e))
      let S := timesIn η a e
      (∀ V, IsComp W V → ∃ f b, BlockChart (outward η a e) V f b) ∧
      ∀ F : Region → SphereMap, (∀ V, IsComp W V → ∃ b, BlockChart (outward η a e) V (F V) b) →
        ∀ (i : Side) (τ : ℝ), IsRec z i τ →
          let σ := chartSide e i
          let g := fun V => chg γ hWin (localCoord (F V)) (h x)
          (∀ V, IsComp W V → (∃ u ∈ S V, u < τ) → (∃ u ∈ S V, τ < u) →
            ∃ r : ℝ, 0 ≤ r ∧ (realPt (σ.sign * r), τ) ∈ landing η a e (F V) ∧
              ENNReal.ofReal (-coord i (z τ)) =
                (∑' V' : {V' : Region // IsComp W V' ∧ V' ≠ V ∧ ∀ u ∈ S V', ∀ v ∈ S V, u < v},
                    bankTotal γ (g V'.1) σ) + bankLen γ (g V) σ (Ioc 0 r)) ∧
          ((∀ V, IsComp W V → (∀ u ∈ S V, u ≤ τ) ∨ (∀ u ∈ S V, τ ≤ u)) →
            ENNReal.ofReal (-coord i (z τ)) =
              ∑' V : {V : Region // IsComp W V ∧ ∀ u ∈ S V, u ≤ τ}, bankTotal γ (g V.1) σ) := by
  sorry

/-- **21.H2, continuous and onto the bank.** On each bank of each block the length from `0` is finite, continuous and strictly
increasing (so the point at a given length is a continuous function of the length), and each of its points is reached at a
record time of its colour, at the level given by that length. -/
theorem h21_2_onto (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (T : ℕ → ℝ) :
    ∀ᵐ x ∂P, ∀ a ∈ range T ∪ range ((↑) : ℚ → ℝ), ∀ (e : Side),
      let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      let z : ℝ → ℝ × ℝ := fun u => Z (a + e.sign * u) - Z a
      let W := onSphere (win (halfImage η a e))
      let S := timesIn η a e
      ∀ F : Region → SphereMap, (∀ V, IsComp W V → ∃ b, BlockChart (outward η a e) V (F V) b) →
        ∀ (i : Side) (V : Region), IsComp W V →
          let σ := chartSide e i
          let g := fun V => chg γ hWin (localCoord (F V)) (h x)
          let len := fun r : ℝ => bankLen γ (g V) σ (Ioc 0 r)
          (∀ r, len r < ⊤) ∧ ContinuousOn len (Ici 0) ∧ StrictMonoOn len (Ici 0) ∧
          ∀ r : ℝ, 0 ≤ r → ∃ τ : ℝ, IsRec z i τ ∧ (realPt (σ.sign * r), τ) ∈ landing η a e (F V) ∧
            ENNReal.ofReal (-coord i (z τ)) =
              (∑' V' : {V' : Region // IsComp W V' ∧ V' ≠ V ∧ ∀ u ∈ S V', ∀ v ∈ S V, u < v},
                  bankTotal γ (g V'.1) σ) + len r := by
  sorry

end MoT.Sec21H
