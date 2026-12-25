import MoTAudit.Defs

/-! # Mating of trees, item 1.8 (a WRONG copy: the comparator must refuse it).

This is `Challenge.lean` with one change, made on purpose: in the statement `∀ a, IsConnected {b | r a b}ᶜ` has become
`∀ a, IsConnected {b | r a b}`. The comments are those of the true statement.

B. Duplantier, J. Miller, S. Sheffield, "Liouville quantum gravity as a mating of trees", item 1.8.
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

/-- **Proposition 1.8 (R. L. Moore).** Let `~` be a topologically closed equivalence relation on `S²` whose classes are connected and not the
whole sphere. Then `S²/~` is homeomorphic to `S²` if and only if no class separates the sphere.

*In Lean:* `hclosed`, `hconn`, `hproper` are the three hypotheses, in this order. "Does not separate" is: the complement of the class is
connected.

*Difference from the paper.* None. -/
theorem MoTAudit.item_1_8 (r : Setoid Top.S2) (hclosed : IsClosed {p : Top.S2 × Top.S2 | r p.1 p.2}) (hconn : ∀ a, IsConnected {b | r a b})
    (hproper : ∀ a, {b | r a b} ≠ univ) : Top.IsTopSphere (Quotient r) ↔ ∀ a, IsConnected {b | r a b} := by
  sorry
