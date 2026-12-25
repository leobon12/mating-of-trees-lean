import MoT.Num.N14_RI
import MoT.Sk03JoinB

/-! # The rule for the boundary length holds almost surely in each pinned field (for `N14_R`) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Sk15

variable {γ r : ℝ}

theorem good_ae (hγ : γ ∈ Ioo 0 2) {R : ℝ} (hR : 0 < R) : ∀ᵐ h ∂fieldR R, Good γ r h := by
  obtain ⟨y, s, h1, h2, h3⟩ := (MoT.Sk03.text_fields hγ).2.1 _ (isPin_foldedCircle hR)
  have h4 := (MoT.Sk03.lem3_1 hγ).2.1 hWin {0}ᶜ _ (flatEdge_half isOpen_compl_singleton)
    ⟨y, s, h1, (subset_univ _).trans h2, h3⟩
  filter_upwards [h4] with h hh
  exact good_of_rule hh


/-- `n14_lam_indep` of `N14_R.lean`: both radii are compared with `r`. -/
theorem lam_indep {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw' : w < γ ^ 2 / 2) (E : Set ℝ) {r R R' : ℝ} (hr : 0 < r)
    (hR : r ≤ R) (hR' : r ≤ R') (hg : CountGood γ w (Ioo 0 r) E R) :
    CountGood γ w (Ioo 0 r) E R' ∧
      ∀ φ : ℝ → ℝ≥0∞, Measurable φ → lam γ w (Ioo 0 r) E R φ = lam γ w (Ioo 0 r) E R' φ := by
  have ha : 0 < aExp γ w := by
    have h2 : 0 < γ ^ 2 := by have := hγ.1; positivity
    unfold aExp; rw [sub_pos, div_lt_one h2]; linarith
  have good : ∀ Q : ℝ, 0 < Q → ∀ᵐ h ∂fieldR Q, Good γ r h := fun Q hQ => good_ae hγ hQ
  have h1 := lam_change (E := E) hγ ha hr le_rfl hR good
  have h2 := lam_change (E := E) hγ ha hr le_rfl hR' good
  have g0 : CountGood γ w (Ioo 0 r) E r := h1.1.2 hg
  exact ⟨h2.1.1 g0, fun φ hφ => (h1.2 g0 φ hφ).symm.trans (h2.2 g0 φ hφ)⟩

end MoT.N14
