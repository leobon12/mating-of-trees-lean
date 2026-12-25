import MoTAudit.Defs

/-! # Mating of trees, item 1.6 (a WRONG copy: the comparator must refuse it).

This is `Challenge.lean` with one change, made on purpose: in the statement `IsClosed {p :` has become
`IsOpen {p :`. The comments are those of the true statement.

B. Duplantier, J. Miller, S. Sheffield, "Liouville quantum gravity as a mating of trees", item 1.6.
The definitions are in `MoTAudit/Defs.lean`, which imports Mathlib only: copied there, under their own names, from the
files of the library. The comparator checks that each declaration which the statement uses is identical to the one the proof is
checked against. The theorem is at the end.
-/

set_option autoImplicit false

/-! ## The statement -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical
open MoT

/-- **Proposition 1.6.** Let `X, Y` be independent Brownian excursions on `[0,T]` and `C` larger than the maximum of `X + Y`. On the rectangle
`R = [0,T] × [0,C]` take the finest equivalence relation which joins any two points of a vertical segment from `(t, X_t)` to `(t, C - Y_t)`,
and any two points of a horizontal segment below the graph of `X` or above the graph of `C - Y`. Almost surely it is topologically closed:
if `x_j → x`, `y_j → y` and `x_j ~ y_j` for all `j`, then `x ~ y`.

*In Lean:* `hX`, `hY` say that `X`, `Y` are Brownian excursions of duration `T`, `hXY` that they are independent. `Top.matingSetoid` is the
relation. The conclusion: its graph is a closed subset of `R × R`.

*Difference from the paper.* None; one null set serves all heights `C`. -/
theorem MoTAudit.item_1_6 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ} {X Y : ℝ → Ω → ℝ} (hT : 0 < T) (hX : Top.IsBrownianExcursion T X P) (hY : Top.IsBrownianExcursion T Y P) (hXY : Top.IndepOn T X Y P) :
    ∀ᵐ ω ∂P, ∀ C, (∀ t ∈ Icc 0 T, X t ω + Y t ω < C) →
      IsOpen {p : Top.Rect T C × Top.Rect T C | Top.matingSetoid T (X · ω) (Y · ω) C p.1 p.2} := by
  sorry
