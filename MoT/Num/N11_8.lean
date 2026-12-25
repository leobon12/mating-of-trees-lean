import MoT.Sk13Join

/-! # Statement 11.8 (text Corollary `c:peel`): the first independent cut at the critical weight -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num

open MoT.Anc

/-- **Text 11.8.** "Proposition 11.6 holds also at `w = k/2`", with `k = γ²`. In a wedge of weight `k/2 + 2`
draw an independent `SLE_k(k/2 - 2; 0)` from `0` to `∞`. The parts on the left and on the right of the curve
are independent, with the laws of the wedges of weights `k/2` and `2`; their lengths on the seam agree, and on
the outer rays they are the ambient lengths (`CutMatches`). Second conjunct: the mirror version, which 11.6
also has, with `SLE_k(0; k/2 - 2)` and the weights `2` and `k/2`. -/
theorem n11_8 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    (HasLawOn (cutWedge γ (γ ^ 2 / 2) 2) (fun r => (sector γ 0 r, sector γ 1 r))
        ((wedge γ (γ ^ 2 / 2)).prod (wedge γ 2)) ∧ CutMatches γ (cutWedge γ (γ ^ 2 / 2) 2)) ∧
    HasLawOn (cutWedge γ 2 (γ ^ 2 / 2)) (fun r => (sector γ 0 r, sector γ 1 r))
        ((wedge γ 2).prod (wedge γ (γ ^ 2 / 2))) ∧ CutMatches γ (cutWedge γ 2 (γ ^ 2 / 2)) := by
  have h2 : γ ^ 2 / 2 ≤ 2 := by nlinarith [hγ.1, hγ.2]
  have hk : 0 < γ ^ 2 / 2 := by have := hγ.1; positivity
  have h := (MoT.Sk13.text_13_1 hγ).2.2.1 (γ ^ 2 / 2) hk
  rw [MoT.Sk13.aux_wedge hγ le_rfl, MoT.Sk13.aux_wedge hγ h2] at h
  exact ⟨h.2, h.1⟩

end MoT.Num
