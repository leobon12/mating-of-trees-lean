import MoTAudit.Defs

/-! # Mating of trees, item 1.7 (a WRONG copy: the comparator must refuse it).

This is `Challenge.lean` with one change, made on purpose: in the statement `Function.Surjective φ` has become
`Function.Injective φ`. The comments are those of the true statement.

B. Duplantier, J. Miller, S. Sheffield, "Liouville quantum gravity as a mating of trees", item 1.7.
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

/-- **Proposition 1.7.** In the setting of 1.6 the quotient of `R` by the relation is almost surely homeomorphic to the sphere `S²`, and the map
`φ` which sends `t` to the common class of `(t, X_t)` and `(t, C - Y_t)` is a continuous surjection of `[0,T]` onto the quotient.

*In Lean:* `Top.Mating` is the quotient with the quotient topology.
1. `Top.IsTopSphere`: it is homeomorphic to the unit sphere of `ℝ³`.
2. There is a continuous surjective `φ`; for every `t` both points lie in the rectangle and `φ t` is the class of each of them.

*Difference from the paper.* None; one null set serves all heights `C`. -/
theorem MoTAudit.item_1_7 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ} {X Y : ℝ → Ω → ℝ} (hT : 0 < T) (hX : Top.IsBrownianExcursion T X P) (hY : Top.IsBrownianExcursion T Y P) (hXY : Top.IndepOn T X Y P) :
    ∀ᵐ ω ∂P, ∀ C, (∀ t ∈ Icc 0 T, X t ω + Y t ω < C) →
      Top.IsTopSphere (Top.Mating T (X · ω) (Y · ω) C) ∧
      ∃ φ : Icc 0 T → Top.Mating T (X · ω) (Y · ω) C, Continuous φ ∧ Function.Injective φ ∧
        ∀ t : Icc 0 T, ∃ (h₁ : (t.1, X t ω) ∈ Top.Rect T C) (h₂ : (t.1, C - Y t ω) ∈ Top.Rect T C),
          φ t = Quotient.mk _ ⟨_, h₁⟩ ∧ φ t = Quotient.mk _ ⟨_, h₂⟩ := by
  sorry
