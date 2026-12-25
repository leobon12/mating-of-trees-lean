import MoT.Num.N14_EG

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Sk15

/-- **14.1.** The counting measure of the real contacts exists for `h = G_1 - β log|z|` and for `G_R`, is atomless, locally finite,
on `E`, nonzero, of finite mass down to zero for `h`; and it follows the Weyl rule. -/
theorem n14_1 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    (AEMeasurable (fun p : Stage × HField => mLim γ w (Ioi 0) (contacts p.1) p.2) ((fwdLaw γ w).prod (modelH (w / γ))) ∧
      ∀ᵐ p ∂(fwdLaw γ w).prod (modelH (w / γ)),
        let m := mLim γ w (Ioi 0) (contacts p.1) p.2
        IsCountLimit γ w (Ioi 0) (contacts p.1) p.2 m ∧ (∀ s, m {s} = 0) ∧ m (contacts p.1)ᶜ = 0 ∧ m ≠ 0 ∧
          ∀ T : ℝ, m (Ioc 0 T) < ⊤) ∧
    (∀ R : ℝ, 0 < R →
      AEMeasurable (fun p : Stage × HField => mLim γ w (Ioi 0) (contacts p.1) p.2) ((fwdLaw γ w).prod (fieldR R)) ∧
      ∀ᵐ p ∂(fwdLaw γ w).prod (fieldR R),
        let m := mLim γ w (Ioi 0) (contacts p.1) p.2
        IsCountLimit γ w (Ioi 0) (contacts p.1) p.2 m ∧ (∀ s, m {s} = 0) ∧ m (contacts p.1)ᶜ = 0 ∧ m ≠ 0) ∧
    ∀ (E : Set ℝ) (H H' : HField) (φ : ℝ → ℝ) (m : Measure ℝ), ContinuousOn φ (Ioi 0) →
      (qLen γ H').restrict (Ioi 0) =
        ((qLen γ H).restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (Real.exp (γ / 2 * φ x))) →
      IsCountLimit γ w (Ioi 0) E H m →
      IsCountLimit γ w (Ioi 0) E H' (m.withDensity (fun x => ENNReal.ofReal (Real.exp (cExp γ w * φ x)))) :=
  ⟨(n14_modelH hγ hw hw').1, fun _ hR => (n14_fieldR hγ hw hw' hR).1,
    fun E H H' φ m hφ hq hm => n14_weyl hγ hw' E H H' φ m hφ hq hm⟩

end MoT.N14
