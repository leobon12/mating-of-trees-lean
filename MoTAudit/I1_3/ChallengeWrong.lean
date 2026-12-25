import MoTAudit.Defs

/-! # Mating of trees, item 1.3 (a WRONG copy: the comparator must refuse it).

This is `Challenge.lean` with one change, made on purpose: in the statement `(Measure.pi fun i => wedge γ (w i))) ∧` has become
`(Measure.pi fun _ => wedge γ (w 0))) ∧`. The comments are those of the true statement.

B. Duplantier, J. Miller, S. Sheffield, "Liouville quantum gravity as a mating of trees", item 1.3.
The definitions are in `MoTAudit/Defs.lean`, which imports Mathlib only: copied there, under their own names, from the
files of the library. The comparator checks that each declaration which the statement uses is identical to the one the proof is
checked against. The theorems are at the end.
-/

set_option autoImplicit false

/-! ## The statement -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical
open MoT

/-- **Remark 1.3, first half (weights add).** Let `w₀, …, w_n > 0`. Cut a wedge of weight `w₀ + … + w_n` by `n` flow lines of one Gaussian free
field which is independent of the wedge (in a thin wedge: independent fields in the beads), with the angles which belong to the weights. The
`n + 1` sectors, from left to right, are independent quantum wedges of weights `w₀, …, w_n`.

*In Lean:* `fanLaw γ w` is the law of the `n` flow lines.
1. The product law, for every embedding `X` of the wedge.
2. In the normal embedding, almost surely: lists of the pieces of all sectors exist, and in every bead each component of the complement of
   all `n` curves together is a piece of exactly one sector, listed once.

*Difference from the paper.* The paper only mentions this extension in the remark. -/
theorem MoTAudit.item_1_3 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (n : ℕ) (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w i) :
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → RawChain HField) (c : Ω → ℕ → Fin n → Curve),
      HasLawOn P (fun ω => plainBeads γ (X ω)) (wedge γ (∑ i, w i)) →
      HasLawOn P (fun ω => (X ω, c ω)) ((P.map X).prod (Measure.infinitePi fun _ : ℕ => fanLaw γ w)) →
      HasLawOn P (fun ω i => sector γ i (attach (X ω, c ω))) (Measure.pi fun _ => wedge γ (w 0))) ∧
    ∀ᵐ r ∂rawDecorated γ (∑ i, w i) (fanLaw γ w), (∃ d : Fin (n + 1) → CutData, ∀ i, (d i).Of γ half (walls i) r) ∧
      ∀ d : Fin (n + 1) → CutData, (∀ i, (d i).Of γ half (walls i) r) →
        ∀ i l h c, r i = some (l, h, c) → ∀ U, IsComp (half \ ⋃ j, (c j).trace) U →
          ∃! q : Fin (n + 1) × ℕ, ((d q.1).out q.2).isSome ∧ (d q.1).idx q.2 = i ∧ ((d q.1).piece q.2).U = U := by
  sorry

/-- **Remark 1.3, second half (the exponents).** For `n` random walks which avoid one another, take `n` sectors of weight `W₀` (between the two
sides of one walk) and `n + 1` of weight `2` (between neighbouring walks, or a walk and the boundary). The total weight is
`W = n W₀ + 2(n+1)`, so `W - 2`, and with it the quantum exponent `Δ` in `W = 2 + γ² Δ`, is linear in `n`.

*In Lean:* `walkWeights W₀ n` lists the weights `2, W₀, 2, …, W₀, 2`.
1. The sum of the weights.
2. `Δ = (W - 2)/γ² = n (W₀ + 2)/γ²`.
3. The wedge of this total weight (normal embedding) is cut by the flow lines into independent wedges of just these weights.
4. The KPZ formula `x = k Δ²/4 + (1 - k/4) Δ` at `k = 8/3` takes `Δ = n` to `n(2n+1)/3`, the half-plane exponent of `n` mutually avoiding
   Brownian motions.

*Difference from the paper.* That random walks on random triangulations have this scaling limit is an expectation in the paper, not a claim.
It is neither stated nor assumed here. -/
theorem MoTAudit.item_1_3_exponent (γ W₀ : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W₀) (n : ℕ) :
    ∑ i, walkWeights W₀ n i = n * W₀ + 2 * (n + 1) ∧
    (n * W₀ + 2 * (n + 1) - 2) / γ ^ 2 = n * ((W₀ + 2) / γ ^ 2) ∧
    HasLawOn (rawDecorated γ (n * W₀ + 2 * (n + 1)) (fanLaw γ (walkWeights W₀ n))) (fun r i => sector γ i r)
      (Measure.pi fun i => wedge γ (walkWeights W₀ n i)) ∧
    kpz (8 / 3) n = n * (2 * n + 1) / 3 := by
  sorry
