import MoT.Num.N15From14
import MoT.Num.N14_1
import MoT.Num.N14_3Mean
import MoT.Num.N14_4

/-!
# Lemma 15.3 (`l:pointzoom`), text l.6005-6009

"In the same experiment with `b=b_N` uniform as in `eq:uniform`, the law of `B_L` tends in total variation to its law under
`W_w`."

* "the same experiment": that of Lemma 15.2, the contact Palm experiment: `MoT.Num.N15.palmProb`.
* `b_N`: uniform on `[N, 2N]`, independent of everything else (`eq:uniform`, l.3554-3560): `MoT.Anc.heightLaw N`; `N → ∞`.
* `W_w`: the wedge of weight `w`, thin here: `MoT.Anc.wedge`, read through the same `B_L`.
* `γ ∈ (0,2)`, `k = γ²`, and `0 < w < k/2`: l.5305.

The proof is not the one of the text: no reversal of the path at the contact, no reset at the contact time `T_v` and no conditional law of the field at the contact (Palm kernel). Before `T_v` the excursions are,
by Corollary 8.2, the first entries of a Poisson family with labels, and `m_h` there is a constant times Lebesgue measure on the labels (`Block.rep`). So the chain at a contact is the family after a
label, with a constant `b + c` added to the field. After a fixed label the family has the law of the wedge, and the joint law of label and family is absolutely continuous with respect to a product; on a short
window after the label this change of law is not seen in the limit. Here 15.3 comes from 15.2: the bound there is uniform in the event and
holds for all large heights at once, so also for their average, and the laws `P_w` and `W_w` of the wedge are equal (`MoT.Sk15.auxLaw_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num

open MoT.Anc MoT.Num.N15 MoT.N14

/-- **15.3** (`l:pointzoom`). The same as 15.2 with a height `b_N` uniform on `[N, 2N]`, independent of everything else, and `N → ∞`; the limit is the law of `B_L` under the wedge `W_w` (`wedge`). -/
theorem n15_3 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    (∃ M, IsContactKernel γ w M) ∧ ∀ M, IsContactKernel γ w M → ∀ L : ℝ, 0 < L → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ N : ℝ in atTop, ∀ A : Set (Chain (Bead γ)), MeasurableSet A →
        |(∫⁻ b, palmProb γ w M L b A ∂heightLaw N).toReal - (wedge γ w {C | recordB γ L C ∈ A}).toReal| ≤ δ :=
  n15_3_of14 n14_1 n14_3_mean n14_4 hγ hw hw'

end MoT.Num
