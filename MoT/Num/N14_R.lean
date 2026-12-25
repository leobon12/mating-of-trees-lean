import MoT.Num.N14_RK
import MoT.Num.N14_1

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Sk15

/-- **`Λ_E` does not depend on the pin.** If the local limit exists on `(0,r)` with its almost sure properties for the field pinned at
radius `R ≥ r`, it does for every other radius `R' ≥ r`, and both radii give the same `Λ_E` there. -/
theorem n14_lam_indep {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (E : Set ℝ) {r R R' : ℝ} (hr : 0 < r)
    (hR : r ≤ R) (hR' : r ≤ R') (hg : CountGood γ w (Ioo 0 r) E R) :
    CountGood γ w (Ioo 0 r) E R' ∧
      ∀ φ : ℝ → ℝ≥0∞, Measurable φ → lam γ w (Ioo 0 r) E R φ = lam γ w (Ioo 0 r) E R' φ := by
  exact lam_indep hγ hw' E hr hR hR' hg

/-- **The contact sets of the chord are good**, for all radii at once, and there the limit on `(0,∞)` of 14.3 and 14.4 gives the same
`Λ_E` as the limit on `(0,r)`. -/
theorem n14_good {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∀ᵐ a ∂fwdLaw γ w, ∀ r R : ℝ, 0 < r → r ≤ R →
      CountGood γ w (Ioo 0 r) (contacts a) R ∧
        ∀ φ : ℝ → ℝ≥0∞, Measurable φ → (∀ x ∉ Ioo 0 r, φ x = 0) →
          lam γ w (Ioi 0) (contacts a) R φ = lam γ w (Ioo 0 r) (contacts a) R φ :=
  n14_good_of hγ hw hw' (n14_1 hγ hw hw').2.1

end MoT.N14
