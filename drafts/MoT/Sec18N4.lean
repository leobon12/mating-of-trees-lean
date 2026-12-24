/-
18.N18.4, the length of one frontier walk: STATEMENT ONLY. The proof is `sorry`.
Text: paper/proof.tex, Section 18; docs/reading/sections-17-20.md, node N18.4.

CONTENT. The clauses `ends`, `common`, `simple` of `MoT.Sfc.GoodWalks` (drafts/MoT/SfcCone.lean), copied clause by clause,
for the walk of one time and one colour: at every mark of a countable list, at every time of a countable list of
deterministic quantum times, and at Lebesgue almost every time, all on one event.
 * `GoodWalks` at the set `markTimes (η x) z ∪ range T ∪ range s`, the form of `lemma18_1`, takes these three fields from
   this theorem: `∀ᵐ t` gives `∀ᵐ s : Fin n → ℝ` at all entries.
 * Not here: `weyl` and the measurability of the walk with its length (18.N18.7), `other` and `same` (18.N18.5).

INPUTS NOT YET PROVED. 16.1 and 16.2 (`MoT.Anc.anc_16_1`, `anc_16_2`) are the source of the length at the time 0.
The proof on the branch will be a reduction to them, as in Pf/S24_N10b.
-/
import MoT.SfcCone

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Sfc

/-- `GoodWalks.ends`, `GoodWalks.common` and `GoodWalks.simple` for the walk of colour `i` at the time `t`. -/
def WalkLength (γ : ℝ) (h : PlaneField) (c : Contour) (t : ℝ) (i : Side) : Prop :=
  let A := walk (γ ^ 2) c t i
  let ν := wallLen γ h A
  (A.start = pt (c.η t) ∧ A.finish = pole ∧ A.times pole = {1}) ∧
  (IsCommonLength γ h A ν ∧ (∀ a, ν {a} = 0) ∧ (∀ a b, 0 ≤ a → a < b → b ≤ 1 → 0 < ν (Ioo a b)) ∧
    (∀ b < 1, ν (Iic b) < ⊤) ∧ ν univ = ⊤) ∧
  ν {a ∈ unitInterval | A.run a ∈ A.multiple} = 0

/-- **18.N18.4.** Each walk from a mark, from a deterministic time or from a typical time has one length common to both
banks, without atoms, with full support, finite on prefixes and infinite in total; repeated visits have no length. -/
theorem n18_4 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, (∀ t ∈ markTimes (η x) z ∪ range T, ∀ i, WalkLength γ (h x) (η x) t i) ∧
      ∀ᵐ t : ℝ, ∀ i, WalkLength γ (h x) (η x) t i := by
  sorry

end MoT.Sfc
