import MoT.Sec21H1
import MoT.Pf.S21_H4Def

/-!
# 21.H3: in a half, equal intrinsic points are finite chains of links on that side (statement, no proof)

paper/proof.tex, Theorem t:fibers, last sentence; `docs/reading/sections-21-22.md`, node H3. `0 < γ < 2`. One event, then
all cuts `a` in a specified list `T : ℕ → ℝ` or rational, and both sides `e` (a constant list gives any specified
deterministic cut); times of the half are read outwards, `u ≥ 0` is the time `a + e.sign * u`.

WORDS. `BlockChart`, `chartSide`, `timesIn`, `landing`, `halfSame`: `drafts/MoT/Sec21H1.lean`. `halfSame c a e u v` says that the
two times land at one point of the chart of one block. The relation of the node, `halfRel` of its section 4, is the least
equivalence which contains it, `Relation.EqvGen (halfSame c a e)`; that is the left side below. `linkRel z I`: `drafts/MoT/Pf/S21_H4Def.lean`; `I` is the
closed set of the times of the side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sec21H

open MoT MoT.Sfc MoT.Pf.S21_H4

/-- **21.H3.** -/
theorem h21_3 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (T : ℕ → ℝ) :
    ∀ᵐ x ∂P, ∃ z : C(ℝ, ℝ × ℝ), ⇑z = lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) ∧
      ∀ a ∈ range T ∪ range ((↑) : ℚ → ℝ), ∀ (e : Side) (u v : ℝ), 0 ≤ u → 0 ≤ v →
        (Relation.EqvGen (halfSame (quantumCurve γ (h x) (ξ x)) a e) u v ↔
          (a + e.sign * u, a + e.sign * v) ∈ linkRel z ((fun w : ℝ => a + e.sign * w) '' Ici 0)) := by
  sorry

end MoT.Sec21H
