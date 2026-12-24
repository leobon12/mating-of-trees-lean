import MoT.SfcCone

/-!
# 18.N18.6: mergers and order (statement on paper, no proof)

`docs/reading/sections-17-20.md`, node N18.6. The typical times are those of `lemma18_1`: the visits of a list `z` of
prescribed points, a list `T` of deterministic quantum times, and Lebesgue almost every finite tuple of further times.

`MergeGood` is the part of `GoodWalks` about mergers and order, each clause letter for letter (`single`, `frontier`,
`merge`, `between`, `tails`, `low`, `lowMerge`), and one further clause `through`: the walk from an intermediate time
passes through the point at which the walks from the two outer times merge. `tails` is stated for the almost sure event
only: its proof uses the lengths of 18.N18.4 and the null sets of 18.N18.5.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint

namespace MoT.Sfc

structure MergeGood (γ : ℝ) (h : PlaneField) (c : Contour) (S : Set ℝ) : Prop where
  single : ∀ t ∈ S, c.η ⁻¹' {c.η t} = {t}
  frontier : ∀ t ∈ S, cut c t = (walk (γ ^ 2) c t .left).finiteTrace ∪ (walk (γ ^ 2) c t .right).finiteTrace
  merge : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ i, let A := walk (γ ^ 2) c s i; let B := walk (γ ^ 2) c t i
    IsLeast (A.tailPairs B) (A.merger B)
  between : ∀ s ∈ S, ∀ t ∈ S, s < t → _root_.frontier (c.interval s t) ⊆
    ⋃ i, ((walk (γ ^ 2) c s i).joinPath (walk (γ ^ 2) c t i)).finiteTrace
  /-- the walk from an intermediate time passes through the merger of the two outer walks -/
  through : ∀ s ∈ S, ∀ u ∈ S, ∀ t ∈ S, s < u → u < t → ∀ i,
    let A := walk (γ ^ 2) c s i; let B := walk (γ ^ 2) c t i
    A.run (A.merger B).1 ∈ (walk (γ ^ 2) c u i).trace
  tails : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ i, let A := walk (γ ^ 2) c s i; let B := walk (γ ^ 2) c t i
    ∀ p ∈ A.tailPairs B, wallLen γ h A (Icc (A.merger B).1 p.1) = wallLen γ h B (Icc (A.merger B).2 p.2)
  low : γ ^ 2 ≤ 2 → ∀ s ∈ S, ∀ t ∈ S, ∀ i, let A := walk (γ ^ 2) c s i
    A.Simple ∧ Disjoint A.openTrace (walk (γ ^ 2) c t i.opp).openTrace
  lowMerge : γ ^ 2 ≤ 2 → ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ i, let A := walk (γ ^ 2) c s i; let B := walk (γ ^ 2) c t i
    Disjoint (A.run '' Ico 0 (A.merger B).1) (B.run '' Ico 0 (A.merger B).2)

/-- **18.N18.6.** -/
theorem n18_6 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, MergeGood γ (h x) (η x) (markTimes (η x) z ∪ range T ∪ range s) := by
  sorry

end MoT.Sfc
