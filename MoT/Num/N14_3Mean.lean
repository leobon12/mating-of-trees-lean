import MoT.Num.N14_3Cov
import MoT.Num.N14_3b
import MoT.Num.N14_R
import MoT.Num.N14_2
import MoT.Num.N14_Pos

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Sk15

/-- **14.3, mean.** `E Λ_E(dx) = C x^{-q} dx` with one constant `C > 0` for all radii. -/
theorem n14_3_mean {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∃ C : ℝ, 0 < C ∧
      (∀ R : ℝ, 0 < R → ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
        ∫⁻ a, lam γ w (Ioi 0) (contacts a) R ((Iio R).indicator φ) ∂fwdLaw γ w =
          ∫⁻ x in Ioo 0 R, φ x * ENNReal.ofReal (C * x ^ (-(qExp γ w)))) :=
  density hγ hw hw' (fun E _ _ _ hr hR hR' hg => n14_lam_indep hγ hw hw' E hr hR hR' hg)
    (n14_good hγ hw hw') (n14_3_cov hγ hw hw') (fun R hR => by
      have h := (n14_1 hγ hw hw').2.1 R hR
      exact ⟨h.1, h.2.mono fun _ hp => hp.1⟩)
    (fun R x y hx hxy hy => (n14_2 hγ hw hw' hx hxy hy).2)
    (((n14_1_pos_near_zero hγ hw hw').2 1 one_pos).mono fun _ h => h 1 one_pos)

end MoT.N14
