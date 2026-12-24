import MoT.Anc16Def

/-! # Anchor of Lemma 16.1 (label `l:seam`; `paper/parts/22-zip.tex`, lines 89 to 123) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- **Lemma 16.1 (the two lifted lengths and the inward wedge)**, for `0 < k < 4` and every `W > 0`.

"Let `P` denote the zero-drift outward one-force law with parameter `ρ = W - 2`. Let `J` reverse a curve and apply `z ↦ 1/z` and set
`P* = J_* P`. Cut the weight-`W` cone by an independent `P*` curve." Here `P = wpTrace k (W-2) 0` runs from `0` to `∞`, and so does
`P* = P.map invertedReverse`: it is the *inward* curve of 9.1 read backwards. The order of the beads is that of the curve, from `0` to `∞`,
"opposite to inward capacity" (repair P7 of `docs/reading/sections-14-16.md`: one direction is fixed). The statement is made for both laws, since 18.1 uses
the outward one (`docs/reading/sections-14-16.md` 2.6); they are equal by the reversal `n74_0`, `n76_6`.
1. "The cut with its ordered marks has law `W_W`." The label `s` of the text is the Poisson time in the definition of `wedge`
   ("intensity `ds n_W`"); only the order of the labels is part of the cut.
2. The list of pieces exists, and for every such list the shores match (`SlitMatches`): (i) the two shore lengths agree as measures on the
   time line of the curve and give no mass to multiply visited points; (ii) their common cumulative length is a homeomorphism of the open
   time line onto `(0,∞)`; the pinches of a bead sit at the clocks `(X_{s-}, Y_{s-})` and `(X_s, Y_s)`; and these pairs with their limits
   in the open clocks are exactly the contacts of adjacent lifts. For `W ≥ k/2` this says that there are no contacts (`no_contacts`). -/
theorem anc_16_1 (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (μ : Measure Curve)
    (hμ : μ = (wpTrace (γ ^ 2) (W - 2) 0).map invertedReverse ∨ μ = wpTrace (γ ^ 2) (W - 2) 0) :
    let P := (coneField γ W).prod (oneCurve μ)
    HasLawOn P (coneCut γ) (wedge γ W) ∧
    ∀ᵐ q ∂P, (∃ d, IsSlitCut γ q d) ∧ ∀ d, IsSlitCut γ q d → SlitMatches γ (q.2 0) d := by
  sorry

/-- The outward case, in the word `coneSlit` of the items. -/
theorem anc_16_1_outward (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    HasLawOn (coneSlit γ W) (coneCut γ) (wedge γ W) ∧
    ∀ᵐ q ∂coneSlit γ W, (∃ d, IsSlitCut γ q d) ∧ ∀ d, IsSlitCut γ q d → SlitMatches γ (q.2 0) d :=
  anc_16_1 γ W hγ hW _ (Or.inr rfl)

end MoT.Anc
