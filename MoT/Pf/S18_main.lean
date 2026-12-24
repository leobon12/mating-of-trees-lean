import MoT.Pf.S18_N7
import MoT.Pf.S18_Joint

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory IGBlueprint
open scoped Real ENNReal NNReal Topology unitInterval

namespace MoT.Pf.S18_main

open MoT MoT.Sfc MoT.Anc

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### Lemma 18.1 -/

theorem lemma18_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    (∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, GoodWalks γ (h x) (η x) (markTimes (η x) z ∪ range T ∪ range s)) ∧
      (∀ t i, AEMeasurable (fun x => (walk (γ^2) (η x) t i, wallLen γ (h x) (walk (γ^2) (η x) t i))) P) ∧
      ∀ i, AEMeasurable (fun p : Ω × ℝ =>
        (walk (γ^2) (η p.1) p.2 i, wallLen γ (h p.1) (walk (γ^2) (η p.1) p.2 i))) (P.prod volume) := by
  intro η
  exact ⟨MoT.Pf.S18_N7.goodWalks γ hγ P h ξ hC z T n,
    MoT.Pf.S18_N7m.n18_7m_of γ hγ P h ξ hC (MoT.Pf.S18_Joint.walkCommonLength γ hγ P h ξ hC)⟩

end MoT.Pf.S18_main
