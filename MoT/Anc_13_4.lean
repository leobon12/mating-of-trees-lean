import MoT.Sk13Join

/-! # Statement 13.4 (text Corollary 13.4, `c:inverse`, `paper/parts/18-cyclic.tex`) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- **Text 13.4 (the inverse of the cut).** For all `a, b > 0`, in the setting of 13.3:
1. a measurable map of the two ordered output chains recovers the ambient chain with the curve in each bead
   ("The inverse recovers the whole ambient surface with the interfaces in its normalized charts": the
   elements of `Chain (DBead γ 1)` are such beads up to dilation); together with 13.3 this is a measurable
   inverse on the product law `P_a ⊗ P_b`;
2. it welds "the right bank of the left chain to the left bank of the right chain in their length
   coordinates": the ambient beads are the components of the open set `O_L ∪ O_R` of lengths, where `O_L`
   and `O_R` are the unions of the open length intervals of the output beads on their inner banks. The interval
   of the ambient bead `i` is `beadInterval γ r d i`. If `a + b ≥ k/2` there is one bead and one component,
   the whole half-line. -/
theorem anc_13_4 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ρ : Measure (RawChain HField)} (hρ : Represents γ (a + b) ρ) :
    Recovers (cutAux γ a b ρ) (fun r => (sector γ 0 r, sector γ 1 r)) (beads γ) ∧
    ∀ᵐ r ∂cutAux γ a b ρ, ∀ d, IsCut γ r d →
      (∀ i j, (r i).isSome → (r j).isSome → beadInterval γ r d i = beadInterval γ r d j → i = j) ∧
      {I | ∃ i, (r i).isSome ∧ I = beadInterval γ r d i} =
        componentsOf (openSeam γ (d .left).out .left ∪ openSeam γ (d .right).out .right) :=
  MoT.Sk13.text_13_4 hγ ha hb hρ

end MoT.Anc
