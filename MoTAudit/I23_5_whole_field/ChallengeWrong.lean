import MoTAudit.DefsN23

/-! # Mating of trees, statement 23.5, for the whole field (a WRONG copy: the comparator must refuse it)

The statement is that of `Challenge.lean` with one change, made on purpose: `0 < c` has become `1 < c`. The comments are
those of the true statement. It is the form for the whole field; the local sentence which is printed in the lemma is not part
of it. `MoTAudit/DefsN23.lean` imports Mathlib only and copies, under their own names, the declarations which the statement
uses. The comparator checks that each of them is identical to the one the proof is checked against.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23

/-- **Lemma 23.5.** There is a constant `c > 0`, depending only on `γ`, such that for the free field `g`, an independent chord
`A` and any continuous addition `φ` (which may depend on both), almost surely: for every content measure `m` of the chord, the
approximations of the chaos of `g + φ` over `m` converge vaguely in `ℍ` to a measure `M`, one measure `ν` is the quantum length
of the chord from both sides, and `M = c ν` on the interior times of the chord. -/
theorem _root_.MoTAudit.item_23_5_whole_field (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ c : ℝ≥0, 1 < c ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (g : Ω → PlaneField) (A : Ω → Curve) (φ : Ω → ℂ → ℝ),
      HasLawOn P g planeGFF → HasLawOn P A (adjLaw (γ ^ 2) 0 0) → IndepFun g A P → (∀ x, Continuous (φ x)) →
      ∀ᵐ x ∂P, ∀ m : Measure ℝ, IsContentMeasure (dim γ) (A x) m →
        ∃ (M : Measure ℂ) (ν : Measure ℝ),
          QuantumZipper.IsVagueLimitOn IGBlueprint.H
            (chaosSeq γ (g x + regular ⊤ (φ x)) (m.map (point (A x)))) M ∧
          Sfc.IsCommonLength γ (g x + regular ⊤ (φ x)) (A x) ν ∧
          M = (c : ℝ≥0∞) • (ν.restrict (Ioo 0 1)).map (point (A x)) := by
  sorry

end MoT.N23
