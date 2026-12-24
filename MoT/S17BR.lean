import MoT.S17BRF
import MoT.S17BR1

/-!
# S17BR: other forms of 17.N17.6
-/

set_option autoImplicit false

namespace MoT.S17BR

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
theorem n17_6_check : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Set.Ioo 0 2) (P : MeasureTheory.Measure Ω) (h : Ω → IGBlueprint.PlaneField) (ξ : Ω → IGBlueprint.Contour) (hC : MoT.Sfc.Coupled γ P h ξ)
    (τ : Ω → ℝ) (hτ : AEMeasurable τ P) (hi : ProbabilityTheory.IndepFun τ (fun x => (h x, ξ x)) P),
    ∃ (h' : Ω → IGBlueprint.PlaneField) (ξ' : Ω → IGBlueprint.Contour) (s : Ω → ℝ), MoT.Sfc.Coupled γ P h' ξ' ∧ AEMeasurable s P ∧ (∀ x, 0 < s x) ∧
      ProbabilityTheory.IndepFun τ (fun x => (h' x, ξ' x)) P ∧
      ∀ᵐ x ∂P, let η := MoT.Sfc.quantumCurve γ (h x) (ξ x)
        (MoT.Sfc.rerootField γ (h x) η (τ x), MoT.Sfc.reroot η (τ x)) = MoT.Sfc.similar γ (s x : ℂ) (h' x, MoT.Sfc.quantumCurve γ (h' x) (ξ' x)) := @n17_6

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
theorem n17_6_meas_check : ∀ (γ : ℝ) (hγ : γ ∈ Set.Ioo 0 2),
    AEMeasurable (fun p : IGBlueprint.PlaneField × IGBlueprint.Contour => MoT.Sfc.quantumCurve γ p.1 p.2) ((coneField γ (4 - γ ^ 2)).prod (MoT.Sfc.curveLaw γ)) ∧
      AEMeasurable (fun p : IGBlueprint.PlaneField × IGBlueprint.Contour => MoT.Sfc.onSphere₁ γ p.1 (MoT.Sfc.quantumCurve γ p.1 p.2))
        ((coneField γ (4 - γ ^ 2)).prod (MoT.Sfc.curveLaw γ)) := @n17_6_meas

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
theorem n17_6_curve_check : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Set.Ioo 0 2) (P : MeasureTheory.Measure Ω) (h : Ω → IGBlueprint.PlaneField) (ξ : Ω → IGBlueprint.Contour) (hC : MoT.Sfc.Coupled γ P h ξ)
    (τ : Ω → ℝ) (hτ : AEMeasurable τ P) (hi : ProbabilityTheory.IndepFun τ (fun x => (h x, ξ x)) P)
    (N : IGBlueprint.Contour → Prop) (hN : ∀ᵐ c ∂MoT.Sfc.curveLaw γ, N c),
    ∀ᵐ x ∂P, N (MoT.Sfc.clocked MeasureTheory.volume (MoT.Sfc.reroot (MoT.Sfc.quantumCurve γ (h x) (ξ x)) (τ x))) := @n17_6_curve

end MoT.S17BR
