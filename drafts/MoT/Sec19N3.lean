/- 19.N19.3: the blocks of the two halves at a time (what node N19.3 says beyond Proposition 19.1).
docs/reading/sections-17-20.md, node N19.3; paper/proof.tex, proof of Proposition 19.1.

The first part of the node, Proposition 19.1 as in Lean, is typed already: `MoT.Sfc.prop19_1` in `drafts/MoT/SfcCone.lean`.
It is not repeated here. Words: `IsHalf`, `outward`, `halfImage` (SfcSides), `Curve.singleBlock`, `firstIn`, `lastIn`
(IGBlueprint/Fillings), `quantumCurve`, `planeArea`, `Coupled`, `IsPiece`, `planeRegion` (surface words, SrfCut). No new word.

`A = outward η t e` is the curve of a half, directed outwards; `W` is the open half; its components are the blocks, and
`IsHalf` labels the block `U` by `A.firstIn U`. The parameters of `A.run` (hence `firstIn`, `lastIn`) are those of the
representative of constant clock speed (IGBlueprint/Curves, `rep`): they give the order of the blocks but are not times.
The time on the side `e` is `s > 0`, at the point `η (t + e.sign * s)`; `I U` below is the set of the times in the block `U`.

POINTS A READER SHOULD CHECK
 (1) "stays in the closed block during its time interval": `A.singleBlock U` (in the parameters of `A`), and in times:
     between two times in `U` the curve stays in `closure U`.
 (2) "visits the blocks in order of their labels": the open parameter intervals of different blocks are disjoint, and in
     times: all times of a block with the smaller label come before all times of a block with the larger one.
 (3) "times outside all open block intervals are null": the times at which the curve is in no block are Lebesgue null.
 (4) Added, from the proof of the node ("the clock is the area in the block, summed"): the set of times in a block has
     length equal to the quantum area of the block (both sides infinite for an unbounded block).
 (5) Added later, `n19_3_order` (the only new theorem; the other one is unchanged): the order of blocks by the time on the
     left wall of the half, which is how `CutData.Of` orders the chain of N19.1, is the order of the labels `firstIn`.
     Neither N19.1 nor `n19_3_blocks` says this.
-/
import MoT.SfcCone
import MoT.SrfCut

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S19

open MoT MoT.Sfc

variable {Ω : Type} [MeasurableSpace Ω]

/-- At a fixed quantum time, in both halves: every block is filled in one interval and the blocks one after the other, in
the order of their labels; the times in a block have length equal to its area; almost every time is in some block. -/
theorem n19_3_blocks (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (t : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ e : Side, let A := outward η t e; let W := onSphere (win (halfImage η t e))
        let I := fun U : Set Sph => {s : ℝ | 0 < s ∧ pt (η.η (t + e.sign * s)) ∈ U}
        (∀ U, IsComp W U → A.singleBlock U ∧
            (∀ s₁ ∈ I U, ∀ s₂ ∈ I U, ∀ s ∈ Icc s₁ s₂, pt (η.η (t + e.sign * s)) ∈ closure U) ∧
            volume (I U) = planeArea γ (h x) (pt ⁻¹' U)) ∧
          (∀ U U', IsComp W U → IsComp W U' → U ≠ U' →
            Disjoint (Ioo (A.firstIn U) (A.lastIn U)) (Ioo (A.firstIn U') (A.lastIn U'))) ∧
          (∀ U U', IsComp W U → IsComp W U' → A.firstIn U < A.firstIn U' → ∀ s ∈ I U, ∀ s' ∈ I U', s < s') ∧
          volume {s : ℝ | 0 < s ∧ ∀ U, IsComp W U → pt (η.η (t + e.sign * s)) ∉ U} = 0 := by
  sorry

/-- **19.N19.3, the order of the chain.** The order of the blocks by the time along the left wall of the half (the order of
`CutData.Of` for one bead, hence of `halfChain` of N19.1) is the order in which the outward curve opens them. The walls
`fun s => walk (γ ^ 2) η t (e.select s.opp s)` are `halfWalls e` of N19.1: the future keeps the colours, the past exchanges
them. -/
theorem n19_3_order (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (t : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (p p' : Piece),
        IsPiece planeRegion (fun s => walk (γ ^ 2) η t (e.select s.opp s)) p →
        IsPiece planeRegion (fun s => walk (γ ^ 2) η t (e.select s.opp s)) p' →
        IsComp (onSphere (win (halfImage η t e))) p.U → IsComp (onSphere (win (halfImage η t e))) p'.U →
        p.U ≠ p'.U →
        (p.a .left < p'.a .left ↔ (outward η t e).firstIn p.U < (outward η t e).firstIn p'.U) := by
  sorry

end MoT.S19
