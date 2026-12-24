import MoT.Pf.S24_N8Good

/-!
# 24.N8: Lemma 24.4, the bead seen from a point of its lower bank

`JnH2.n8_bead` is part (c) for the bead. Parts (a), (b) and (c) for the rooted field are `n8_rooted_of` and `n8_rootedField_of`, which take
the splitting of the lifted measure into shifted bead paths (24.N7 (c)) as the hypothesis `hglue`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S24_N8

theorem n8_bead (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (a : ℝ) (ha : 0 < a) : ∀ᵐ h ∂beadMeasure γ a, Good γ h :=
  n8_bead_pf γ hγ a ha

end MoT.Pf.S24_N8
