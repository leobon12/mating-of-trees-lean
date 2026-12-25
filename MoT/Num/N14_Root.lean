import MoT.Num.N14_1
import MoT.Num.N14_R
import MoT.Num.N14_3Cov
import MoT.Num.N14_2
import MoT.Num.N14_Pos
import MoT.Num.N14_4
import MoT.Num.N14_3Mean
import MoT.Num.N14_3

/-!
The statements of Section 14: 14.1 (`n14_1`), `n14_good` and `n14_lam_indep`, 14.2 (`n14_2`), 14.3 (`n14_3`, `n14_3_cov`),
14.4 (`n14_4`), and 14.3 with 14.4 with one constant (`n14_3_4`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Sk15

/-- The density of 14.3 and the contact Palm law of 14.4 hold with the same constant `C`. -/
theorem n14_3_4 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∃ C : ℝ, 0 < C ∧
      (∀ R : ℝ, 0 < R → ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
        ∫⁻ a, lam γ w (Ioi 0) (contacts a) R ((Iio R).indicator φ) ∂fwdLaw γ w =
          ∫⁻ x in Ioo 0 R, φ x * ENNReal.ofReal (C * x ^ (-(qExp γ w)))) ∧
      (∀ F : Stage → HField → ℝ → ℝ≥0∞, Measurable (fun p : Stage × HField × ℝ => F p.1 p.2.1 p.2.2) →
        ∫⁻ a, ∫⁻ h, ∫⁻ x in Ioo 0 1, F a h x ∂mLim γ w (Ioi 0) (contacts a) h ∂modelH (w / γ) ∂fwdLaw γ w =
          ∫⁻ a, lam γ w (Ioi 0) (contacts a) 1 ((Ioo 0 1).indicator fun x =>
            ENNReal.ofReal (x ^ (-(cExp γ w * (w / γ)))) * ∫⁻ h, F a h x ∂insertLaw γ w x) ∂fwdLaw γ w) ∧
      ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
        ∫⁻ a, ∫⁻ h, ∫⁻ x in Ioo 0 1, φ x ∂mLim γ w (Ioi 0) (contacts a) h ∂modelH (w / γ) ∂fwdLaw γ w =
          ∫⁻ x in Ioo 0 1, φ x * ENNReal.ofReal (C * x ^ (aExp γ w - 1)) := by
  obtain ⟨C, hC, h1, -⟩ := n14_3 hγ hw hw'
  obtain ⟨h4, h5⟩ := n14_4 hγ hw hw' C hC (fun φ hφ => h1 1 one_pos φ hφ)
  exact ⟨C, hC, h1, h4, h5⟩

end MoT.N14
