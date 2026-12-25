import MoT.Num.N14_EG

/-! # 14.1: every forward block has positive total, at arbitrarily small times too -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Sk15

theorem n14_1_pos_near_zero {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    (∀ᵐ p ∂(fwdLaw γ w).prod (modelH (w / γ)), ∀ T : ℝ, 0 < T →
        mLim γ w (Ioi 0) (contacts p.1) p.2 (Ioo 0 T) ≠ 0) ∧
    ∀ R : ℝ, 0 < R → ∀ᵐ p ∂(fwdLaw γ w).prod (fieldR R), ∀ T : ℝ, 0 < T →
      mLim γ w (Ioi 0) (contacts p.1) p.2 (Ioo 0 T) ≠ 0 :=
  ⟨(n14_modelH hγ hw hw').2, fun _ hR => (n14_fieldR hγ hw hw' hR).2⟩

end MoT.N14
