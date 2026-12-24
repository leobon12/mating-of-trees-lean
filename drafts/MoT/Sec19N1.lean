/-
19.N19.1: the two root walks cut the cone into two independent chains of beads.
docs/reading/sections-17-20.md, node N19.1; paper/proof.tex, Proposition p:halves and the proof of Proposition 19.1.

Words used: `Coupled`, `quantumCurve`, `walk`, `halfImage`, `wallLen` (Sfc drafts); `cut`, `CutData.Of`, `planeRegion`, `wedge`,
`bankTotal`, `fieldAt`, `sideOf` (surface drafts); `shoreLen`, `prefixLen` (Anc16Def, AncLen). Four new words below:
`rootWalls`, `halfWalls`, `IsHalfCut`, `halfChain`. None of them says anything which the drafts say already.

The two halves are indexed as in `halfImage`: `left` is the past, `right` the future. Both are read outwards from the origin.
Seen outwards the future has the walk of colour `left` on its left bank; the past has it on its right bank, so the past is cut
with the two walks exchanged. A piece in the sense of `IsPiece` has the prescribed wall on each bank of its chart, so
`IsHalfCut` for one half cannot pick up a component of the other one.

POINTS A READER SHOULD CHECK FIRST
 (1) The orientation: `halfWalls e` for `e = right` (future) is (walk left, walk right), for `e = left` (past) exchanged.
 (2) The chain is ordered as in `CutData.Of`: by the time along the left wall of the half. That this is also the order in which
     the outward curve visits the components (`IsHalf`, labels `firstIn`) is NOT said here: it is about the curve, node N19.3.
 (3) "The wall lengths are the bank lengths on both sides" is the equality of `shoreLen` (bank lengths of all pieces, read on
     the time of the wall) with `wallLen`, for both walls and both halves, and the position of each bead: the length of the
     wall up to the opening point of a piece is the sum of the bank lengths of the pieces before it.
 (4) "All components of the complement" is the first clause of `n19_1_pieces` together with the equivalence in the second.
-/
import MoT.SfcCone
import MoT.Anc16Def

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S19

open MoT MoT.Sfc MoT.Anc

/-- The field with the two walks from the origin at time zero: entry `0` the walk of colour `left`, entry `1` of colour
`right`. -/
def rootWalls (γ : ℝ) (h : PlaneField) (c : Contour) : Dec ⊤ 2 :=
  (h, ![walk (γ ^ 2) c 0 .left, walk (γ ^ 2) c 0 .right])

/-- The walls of the half `e`, seen outwards: the future (`right`) keeps the colours, the past (`left`) exchanges them. -/
def halfWalls (e : Side) (c : Fin 2 → Curve) (s : Side) : Curve := c (sideOf (e.select s.opp s))

/-- `d` lists the pieces of the half `e` of the plane cut along the two walls. -/
def IsHalfCut (γ : ℝ) (q : Dec ⊤ 2) (e : Side) (d : CutData) : Prop :=
  d.Of γ planeRegion (halfWalls e) (RawChain.single q)

/-- The half `e` as an ordered chain of surfaces. -/
def halfChain (γ : ℝ) (e : Side) (q : Dec ⊤ 2) : Chain (Bead γ) :=
  cut γ planeRegion (halfWalls e) (RawChain.single q)

variable {Ω : Type} [MeasurableSpace Ω]

/-- **N19.1, the law.** The past and the future, cut along the two walks, are two independent wedges of weight `2 - k/2`. -/
theorem n19_1_law (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    let q := fun x => rootWalls γ (h x) (quantumCurve γ (h x) (ξ x))
    HasLawOn P (fun x => (halfChain γ .left (q x), halfChain γ .right (q x)))
      ((wedge γ (2 - γ ^ 2 / 2)).prod (wedge γ (2 - γ ^ 2 / 2))) := by
  sorry

/-- **N19.1, the pieces.** Every component of the complement of the two walls lies in exactly one half. The pieces of a half
are exactly the components of its interior, and the lengths of the walls are the bank lengths of the pieces. -/
theorem n19_1_pieces (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let q := rootWalls γ (h x) η
      (∀ U, IsComp (planeRegion \ ((q.2 0).trace ∪ (q.2 1).trace)) U →
        ∃! e : Side, IsComp (onSphere (win (halfImage η 0 e))) U) ∧
      ∀ e : Side, (∃ d, IsHalfCut γ q e d) ∧ ∀ d, IsHalfCut γ q e d →
        (∀ U, IsComp (onSphere (win (halfImage η 0 e))) U ↔ ∃ m, (d.out m).isSome ∧ (d.piece m).U = U) ∧
        (∀ s, shoreLen γ d s = wallLen γ (h x) (halfWalls e q.2 s)) ∧
        ∀ s m, (d.out m).isSome →
          wallLen γ (h x) (halfWalls e q.2 s) (Iic ((d.piece m).a s)) = prefixLen γ d.out s m ∧
          wallLen γ (h x) (halfWalls e q.2 s) (Iic ((d.piece m).b s)) =
            prefixLen γ d.out s m + bankTotal γ (fieldAt d.out m) s := by
  sorry

end MoT.S19
