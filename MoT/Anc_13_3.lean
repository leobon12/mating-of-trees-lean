import MoT.Sk13Join

/-! # Statement 13.3 (text Theorem 13.3, `t:aux`, `paper/parts/18-cyclic.tex`) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- **Text 13.3 (auxiliary cutting law).** For all `a, b > 0`: cut the beads of a chain of law `P_{a+b}`, given
by any labelled representation `ρ`, by independent `SLE_k(a-2; b-2)` from the opening to the closing points.
1. The two parts, in order from left to right, have law `P_a ⊗ P_b`, and the cut matches.
2. If `a + b < k/2`, "the length on the concatenated chord has finite prefixes, is infinite in total, and the
   complement of the open length intervals of the ambient beads is the set of ambient pinches on that chord, of
   zero mass": the piece of the chord in each bead has positive finite length, the sums over the earlier beads
   are finite, the total is infinite, the open intervals of the beads are disjoint, and what they leave of the
   half-line of lengths is a null set. (A chain has no space between its beads: its pinches are the points of
   this complement.) -/
theorem anc_13_3 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ρ : Measure (RawChain HField)} (hρ : Represents γ (a + b) ρ) :
    HasLawOn (cutAux γ a b ρ) (fun r => (sector γ 0 r, sector γ 1 r)) ((auxLaw γ a).prod (auxLaw γ b)) ∧
    CutMatches γ (cutAux γ a b ρ) ∧
    (a + b < γ ^ 2 / 2 → ∀ᵐ r ∂cutAux γ a b ρ, ∀ d, IsCut γ r d →
      (∀ i, (r i).isSome → 0 < seamLen γ d i ∧ seamLen γ d i < ⊤ ∧ seamStart γ r d i < ⊤) ∧
      (∑' i, if (r i).isSome then seamLen γ d i else 0) = ⊤ ∧
      (∀ i j, (r i).isSome → (r j).isSome → i ≠ j →
        Disjoint (beadInterval γ r d i) (beadInterval γ r d j)) ∧
      volume (Ioi 0 \ ⋃ i ∈ {i | (r i).isSome}, beadInterval γ r d i) = 0) :=
  MoT.Sk13.text_13_3 hγ ha hb hρ

end MoT.Anc
