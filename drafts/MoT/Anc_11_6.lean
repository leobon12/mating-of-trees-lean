import MoT.Anc11Def

/-! # Anchor 11.6 (text Proposition 11.6, `p:peelstrict`, `paper/parts/14-joining.tex`) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- **Text 11.6 (a first independent cut).** Let `w > k/2`. In a wedge of weight `w + 2` draw an independent
`SLE_k(w-2; 0)` from `0` to `∞`. The parts on the left and on the right of the curve are independent, with
the laws of the wedges of weights `w` and `2`; their lengths on the seam agree, and on the outer rays they are
the ambient lengths (`CutMatches`). The mirror version ("Reflection gives its mirror version"): with
`SLE_k(0; w-2)` the parts are wedges of weights `2` and `w`.

`cutWedge γ w 2` is the wedge of weight `w + 2` with `SLE_k(w-2; 2-2)`. All three wedges are thick here, so
each is a chain with one bead. `CutMatches` contains in addition the statements on null contacts and on areas
which the text gives in §12 (`docs/reading/sections-11-13.md`, 12-N) and uses from 13.1 on. -/
theorem anc_11_6 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) :
    (HasLawOn (cutWedge γ w 2) (fun r => (sector γ 0 r, sector γ 1 r))
        ((wedge γ w).prod (wedge γ 2)) ∧ CutMatches γ (cutWedge γ w 2)) ∧
    HasLawOn (cutWedge γ 2 w) (fun r => (sector γ 0 r, sector γ 1 r))
        ((wedge γ 2).prod (wedge γ w)) ∧ CutMatches γ (cutWedge γ 2 w) := by
  sorry

end MoT.Anc
