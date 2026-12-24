import IGBlueprint.Lib.N50_2FinYSim
import IGBlueprint.Lib.N72_2FinFrh
import IGBlueprint.S36Jordan
import IGBlueprint.S76WeldingData
import MoT.Pf.S19_N1

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory IGBlueprint
open scoped Real ENNReal NNReal Topology

namespace MoT.Pf.S19_main

open MoT MoT.Sfc MoT.Anc MoT.S19

variable {Ω : Type} [MeasurableSpace Ω]

theorem coneBeads (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    MoT.Pf.S19_N1.ConeBeads γ P fun x => rootWalls γ (h x) (quantumCurve γ (h x) (ξ x)) := by
  sorry

theorem halfFields (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (r : RawChain (Dec hWin 1)), IsHalf γ (h x) η 0 e r →
        plainBeads γ (forget r) = halfChain γ e (rootWalls γ (h x) η) := by
  sorry

theorem halvesMove (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (t : ℝ)
    (h171 : let η := fun x => quantumCurve γ (h x) (ξ x)
      let X := fun x => onSphere₁ γ (h x) (η x)
      let Y := fun x => onSphere₁ γ (rerootField γ (h x) (η x) t) (reroot (η x) t)
      AEMeasurable X P ∧ AEMeasurable Y P ∧ P.map X = P.map Y)
    (h0 : ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
      (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) 0 e (r e x)) ∧
      P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ)) :
    ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
      (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) t e (r e x)) ∧
      P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ) := by
  sorry

end MoT.Pf.S19_main
