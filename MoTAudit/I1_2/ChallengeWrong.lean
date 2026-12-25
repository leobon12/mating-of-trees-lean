import MoTAudit.Defs

/-! # Mating of trees, item 1.2 (a WRONG copy: the comparator must refuse it).

This is `Challenge.lean` with one change, made on purpose: in the statement `((wedge γ W₁).prod (wedge γ W₂)) ∧` has become
`((wedge γ W₂).prod (wedge γ W₁)) ∧`. The comments are those of the true statement.

B. Duplantier, J. Miller, S. Sheffield, "Liouville quantum gravity as a mating of trees", item 1.2.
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

/-- **Theorem 1.2 (cutting a quantum wedge).** Let `0 < γ < 2` and `W₁, W₂ > 0`. Cut a quantum wedge of weight `W₁ + W₂` by an independent
`SLE_k(W₁-2; W₂-2)` from `0` to `∞`; if the wedge is thin, by independent such curves, one in each bead. Then the surfaces on the left and
on the right are independent quantum wedges of weights `W₁` and `W₂`.

*In Lean:* `X` is the wedge, a random list of fields on `ℍ`, one for each bead. The first hypothesis concerns the law of the surface only,
so the embedding is arbitrary. By the second the curves `c` are independent of `X` and of one another, with the stated law.
1. The pair (left side, right side) has the product law `wedge γ W₁ ⊗ wedge γ W₂`.
2. Almost surely, in every bead each component of the complement of the curve is a piece of exactly one side, and is listed there once. So
   nothing is lost.
3. In the normal embedding (`cutWedge`), almost surely lists of the pieces of both sides exist.

*Difference from the paper.* All positive weights are covered, also the critical weight `k/2`. A side is its entire ordered chain of
components, since a thin side of a thick wedge has infinitely many. In a thin wedge the curves are independent given the wedge. -/
theorem MoTAudit.item_1_2 (γ W₁ W₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → RawChain HField) (c : Ω → ℕ → Fin 1 → Curve),
      HasLawOn P (fun ω => plainBeads γ (X ω)) (wedge γ (W₁ + W₂)) →
      HasLawOn P (fun ω => (X ω, c ω)) ((P.map X).prod (Measure.infinitePi fun _ : ℕ => oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2)))) →
      HasLawOn P (fun ω => (sector γ 0 (attach (X ω, c ω)), sector γ 1 (attach (X ω, c ω)))) ((wedge γ W₂).prod (wedge γ W₁)) ∧
      ∀ᵐ ω ∂P, ∀ d : Side → CutData, (∀ s, (d s).Of γ half (walls (sideOf s)) (attach (X ω, c ω))) →
        ∀ i l h e, attach (X ω, c ω) i = some (l, h, e) → ∀ U, IsComp (half \ (e 0).trace) U →
          ∃! q : Side × ℕ, ((d q.1).out q.2).isSome ∧ (d q.1).idx q.2 = i ∧ ((d q.1).piece q.2).U = U) ∧
    ∀ᵐ r ∂cutWedge γ W₁ W₂, ∃ d : Side → CutData, ∀ s, (d s).Of γ half (walls (sideOf s)) r := by
  sorry
