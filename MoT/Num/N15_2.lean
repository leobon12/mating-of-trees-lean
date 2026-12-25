import MoT.Num.N15From14
import MoT.Num.N14_1
import MoT.Num.N14_3Mean
import MoT.Num.N14_4

/-!
# Lemma 15.2 (`l:armzoom`), text l.5914-5918

"For this chain with the field increased by `b`, for every fixed `L>0` the law of `B_L` tends in total variation as
`b→∞` to its law under `P_w`."

* "this chain": l.5882-5884, in the contact Palm experiment of Lemma `l:palmkernel`: `MoT.Num.N15.chainAt`, `palmProb`.
* "with the field increased by `b`": the number `b`, not random.
* "in total variation": the difference of the two probabilities tends to `0` uniformly over all measurable events.
* `P_w`: `MoT.Anc.auxLaw` (Theorem `t:aux`), read through the same `B_L`.
* `γ ∈ (0,2)`, `k = γ²`, and `0 < w < k/2`: l.5305.

The first half says that there is a measurable choice of `m_h` (`l:realcount`), so that the second half is not empty.

The proof is not the one of the text: no reversal of the path at the contact, no reset at the contact time `T_v` and no conditional law of the field at the contact (Palm kernel). Before `T_v` the excursions are,
by Corollary 8.2, the first entries of a Poisson family with labels, and `m_h` there is a constant times Lebesgue measure on the labels (`Block.rep`). So the chain at a contact is the family after a
label, with a constant `b + c` added to the field. After a fixed label the family has the law of the wedge, and the joint law of label and family is absolutely continuous with respect to a product; on a short
window after the label this change of law is not seen in the limit. The constant `c` depends on the sample; for a fixed height it is made
harmless by a smooth change of the field (`N15Bump`): a multiple of a function which is constant except on a small set which the path misses is added, and this changes the law only by a density.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num

open MoT.Anc MoT.Num.N15 MoT.N14

/-- **15.2** (`l:armzoom`). Under the contact Palm law, for the chain at the contact with the field increased by `b`, the law of the record `B_L` tends in total variation as `b → ∞` to its law under `P_w` (`auxLaw`). The first
half says that a measurable choice of the contact measure exists; the second holds for every choice. -/
theorem n15_2 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    (∃ M, IsContactKernel γ w M) ∧ ∀ M, IsContactKernel γ w M → ∀ L : ℝ, 0 < L → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ b : ℝ in atTop, ∀ A : Set (Chain (Bead γ)), MeasurableSet A →
        |(palmProb γ w M L b A).toReal - (auxLaw γ w {C | recordB γ L C ∈ A}).toReal| ≤ δ :=
  n15_2_of14 n14_1 n14_3_mean n14_4 hγ hw hw'

end MoT.Num
