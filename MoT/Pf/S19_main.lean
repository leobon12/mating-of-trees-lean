import MoT.JNHJ

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory IGBlueprint
open scoped Real ENNReal NNReal Topology unitInterval

namespace MoT.Pf.S19_main

open MoT MoT.Sfc MoT.Anc MoT.S19

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### Theorem 17.1 -/

/-! ### Proposition 19.1 -/

theorem prop19_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (t : ℝ) :
    ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
      (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) t e (r e x)) ∧
      P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ) :=
  MoT.JNH.halvesMove γ hγ P h ξ hC t (thm17_1 γ hγ P h ξ hC t) (halvesZero γ hγ P h ξ hC)

end MoT.Pf.S19_main
