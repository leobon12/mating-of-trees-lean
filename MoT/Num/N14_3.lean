import MoT.Num.N14_3Cov
import MoT.Num.N14_3d
import MoT.Num.N14_R
import MoT.Num.N14_2
import MoT.Num.N14_Pos

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Sk15

/-- **14.3, density.** `E Λ_E(dx) = C x^{-q} dx`, and given the driver up to `T_v` the mean of `Λ_E` on `(x_v,∞)` is
`C (f_v'/f_v)^q dx`. -/
theorem n14_3 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∃ C : ℝ, 0 < C ∧
      (∀ R : ℝ, 0 < R → ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
        ∫⁻ a, lam γ w (Ioi 0) (contacts a) R ((Iio R).indicator φ) ∂fwdLaw γ w =
          ∫⁻ x in Ioo 0 R, φ x * ENNReal.ofReal (C * x ^ (-(qExp γ w)))) ∧
      ∀ ℓ, ContactClock γ w ℓ → ∀ (v : ℝ≥0) (G : ℝ≥0 × Stage → ℝ≥0∞) (φ : ℝ → ℝ≥0∞), Measurable G → Measurable φ →
        ∀ R : ℝ, 0 < R →
        ∫⁻ a, G (cT ℓ a v, stopStage a (cT ℓ a v)) *
            lam γ w (Ioi 0) (contacts a) R ((Ioo (cX ℓ a v) R).indicator φ) ∂fwdLaw γ w =
          ∫⁻ a, G (cT ℓ a v, stopStage a (cT ℓ a v)) * (∫⁻ x in Ioo (cX ℓ a v) R,
            φ x * ENNReal.ofReal (C * (deriv (contactChart ℓ a v) x / contactChart ℓ a v x) ^ qExp γ w)) ∂fwdLaw γ w := by
  exact n14_3_of hγ hw hw' (fun E _ _ _ hr hR hR' hg => n14_lam_indep hγ hw hw' E hr hR hR' hg)
    (n14_good hγ hw hw') (n14_3_cov hγ hw hw') (fun R hR => by
      have h := (n14_1 hγ hw hw').2.1 R hR
      exact ⟨h.1, h.2.mono fun _ hp => hp.1⟩)
    (fun R x y hx hxy hy => (n14_2 hγ hw hw' hx hxy hy).2)
    (((n14_1_pos_near_zero hγ hw hw').2 1 one_pos).mono fun _ h => h 1 one_pos)

end MoT.N14
