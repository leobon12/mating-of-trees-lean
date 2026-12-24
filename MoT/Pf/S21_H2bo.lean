import IGBlueprint.Lib.N17_1FinScale
import IGBlueprint.Lib.N73_1FinSym
import MoT.Sec21H1
import MoT.Anc16Def
import MoT.Sec19N1
import MoT.SfcLength

/-!
# The facts which piece 2b of 21.H2 takes from elsewhere

All are stated at one deterministic quantum time `t`. `FilledCut` and `RayAt` are not yet part of a proved node.
`ShoresAt` is the conclusion of 19.N19.1 and `OrderAt` is the order statement of 19.N19.3, both at the time `t`.
-/

namespace MoT.Sec21H

open MeasureTheory Set MoT MoT.Sfc MoT.Srf MoT.Anc MoT.S19 IGBlueprint
open scoped unitInterval

/-- The fillings in the charts of a cut of each half. There is a list of the pieces of the half of side `e` at time `t`,
cut along the two walks from the tip, such that the curve of every piece is filled in the chart of this piece, by a curve
which reaches `∞` only at its end. -/
def FilledCut (γ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (t : ℝ) : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    let q : Dec ⊤ 2 := (h x, ![walk (γ ^ 2) η t .left, walk (γ ^ 2) η t .right])
    ∀ e : Side, ∃ d : CutData, IsHalfCut γ q e d ∧ ∀ m, (d.out m).isSome →
      ∃ b : Curve, BlockChart (outward η t e) (d.piece m).U (d.piece m).F b ∧
        ∀ u ∈ unitInterval, b.run u = pole → u = 1

/-- **The ray at the time `t`** (the clause `ray` of `TreeOf`, at a time which need not be a mark): the walk of colour
`i` from the tip at time `t` is the ray of the tree of `Z^i`, parametrized by its quantum length. -/
def RayAt (γ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (t : ℝ) : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    ∀ i : Side, let A := walk (γ ^ 2) η t i
      ∀ r ∈ Ico (0 : ℝ) 1, A.run r =
        pt (lengthWalk η.η (fun s => coord i (lengthPair γ (h x) η s)) t (wallLen γ (h x) A (Icc 0 r)).toReal)

/-- The pieces of a cut of a half at the time `t` are the components of its interior, and their walls fill the two walls
of the half, one after the other. -/
def ShoresAt (γ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (t : ℝ) : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    let q : Dec ⊤ 2 := (h x, ![walk (γ ^ 2) η t .left, walk (γ ^ 2) η t .right])
    ∀ (e : Side) (d : CutData), IsHalfCut γ q e d →
      (∀ U, IsComp (onSphere (win (halfImage η t e))) U ↔ ∃ m, (d.out m).isSome ∧ (d.piece m).U = U) ∧
      (∀ s, shoreLen γ d s = wallLen γ (h x) (halfWalls e q.2 s)) ∧
      ∀ s m, (d.out m).isSome →
        wallLen γ (h x) (halfWalls e q.2 s) (Iic ((d.piece m).a s)) = prefixLen γ d.out s m ∧
        wallLen γ (h x) (halfWalls e q.2 s) (Iic ((d.piece m).b s)) =
          prefixLen γ d.out s m + bankTotal γ (fieldAt d.out m) s

/-- The order of the pieces along the left wall is the order in which the outward curve fills them. -/
def OrderAt (γ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (t : ℝ) : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    ∀ (e : Side) (p p' : Piece),
      IsPiece planeRegion (fun s => walk (γ ^ 2) η t (e.select s.opp s)) p →
      IsPiece planeRegion (fun s => walk (γ ^ 2) η t (e.select s.opp s)) p' →
      IsComp (onSphere (win (halfImage η t e))) p.U → IsComp (onSphere (win (halfImage η t e))) p'.U →
      p.U ≠ p'.U →
      (p.a .left < p'.a .left ↔ (outward η t e).firstIn p.U < (outward η t e).firstIn p'.U)

end MoT.Sec21H
