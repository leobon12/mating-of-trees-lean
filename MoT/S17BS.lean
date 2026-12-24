import MoT.S17BSB

/-!
# S17BS: our form of 17.N17.7

`MoT.S17BS.n17_7` (file `S17BSB`) has; this file checks it. In proofs import `S17BSB`, which does not
import `SkB`.
-/

set_option autoImplicit false

namespace MoT.S17BS

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
theorem n17_7_check : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Set.Ioo 0 2) (P : MeasureTheory.Measure Ω) (h : Ω → IGBlueprint.PlaneField) (ξ : Ω → IGBlueprint.Contour) (hC : MoT.Sfc.Coupled γ P h ξ)
    (b : Ω → ℝ) (hb : AEMeasurable b P) (hi : ProbabilityTheory.IndepFun b (fun x => (h x, ξ x)) P),
    ∃ (h' : Ω → IGBlueprint.PlaneField) (ξ' : Ω → IGBlueprint.Contour) (s : Ω → ℝ), MoT.Sfc.Coupled γ P h' ξ' ∧ AEMeasurable s P ∧ (∀ x, 0 < s x) ∧
      ProbabilityTheory.IndepFun b (fun x => (h' x, ξ' x)) P ∧
      ∀ᵐ x ∂P, MoT.Sfc.quantumCurve γ (IGBlueprint.shift (h x) (b x)) (ξ x) =
          MoT.Sfc.retime (MoT.Sfc.quantumCurve γ (h x) (ξ x)) (fun t => Real.exp (-(γ * b x)) * t) ∧
        (IGBlueprint.shift (h x) (b x), MoT.Sfc.quantumCurve γ (IGBlueprint.shift (h x) (b x)) (ξ x)) =
          MoT.Sfc.similar γ (s x : ℂ) (h' x, MoT.Sfc.quantumCurve γ (h' x) (ξ' x)) := @n17_7

end MoT.S17BS
