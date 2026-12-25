import MoTAudit.DefsN14

/-! # Mating of trees, statement 14.3, density (a WRONG copy: the comparator must refuse it)

The statement is that of `Challenge.lean` with one change, made on purpose: in the first density `x ^ (-(qExp γ w))` has
become `x ^ (qExp γ w)`. The comments are those of the true statement. `MoTAudit/DefsN14.lean` imports Mathlib only and
copies, under their own names, the declarations which the statement uses. The comparator checks that each of them is
identical to the one the proof is checked against.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Sk15

/-- **14.3, density.** `E Λ_E(dx) = C x^{-q} dx`, and given the driver up to `T_v` the mean of `Λ_E` on `(x_v,∞)` is
`C (f_v'/f_v)^q dx`. -/
theorem _root_.MoTAudit.item_14_3 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∃ C : ℝ, 0 < C ∧
      (∀ R : ℝ, 0 < R → ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
        ∫⁻ a, lam γ w (Ioi 0) (contacts a) R ((Iio R).indicator φ) ∂fwdLaw γ w =
          ∫⁻ x in Ioo 0 R, φ x * ENNReal.ofReal (C * x ^ (qExp γ w))) ∧
      ∀ ℓ, ContactClock γ w ℓ → ∀ (v : ℝ≥0) (G : ℝ≥0 × Stage → ℝ≥0∞) (φ : ℝ → ℝ≥0∞), Measurable G → Measurable φ →
        ∀ R : ℝ, 0 < R →
        ∫⁻ a, G (cT ℓ a v, stopStage a (cT ℓ a v)) *
            lam γ w (Ioi 0) (contacts a) R ((Ioo (cX ℓ a v) R).indicator φ) ∂fwdLaw γ w =
          ∫⁻ a, G (cT ℓ a v, stopStage a (cT ℓ a v)) * (∫⁻ x in Ioo (cX ℓ a v) R,
            φ x * ENNReal.ofReal (C * (deriv (contactChart ℓ a v) x / contactChart ℓ a v x) ^ qExp γ w)) ∂fwdLaw γ w := by
  sorry

end MoT.N14
