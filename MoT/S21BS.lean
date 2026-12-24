import MoT.S21BSA
import MoT.S21BSC

/-!
# S21BS: our forms of 21.F4 and 23.T8 from those of the files of Half 2

In proofs import `S21BSA`, `S21BSB`, `S21BSC`, which do not import the statement files `SkBa`, `SkBb`.
-/

set_option autoImplicit false

namespace MoT.S21BS

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
theorem n21_F4_check : ∀ (γ : ℝ) (hγ : γ ∈ Set.Ioo 0 2),
    ∃ M : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (h : Ω → IGBlueprint.PlaneField) (ξ : Ω → IGBlueprint.Contour), MoT.Sfc.Coupled γ P h ξ →
      ∀ᵐ x ∂P, let η := MoT.Sfc.quantumCurve γ (h x) (ξ x)
        (∀ z : C(ℝ, ℝ × ℝ), ⇑z = MoT.Sfc.lengthPair γ (h x) η → ∀ s t,
          (η.η s = η.η t ↔ (s, t) ∈ MoT.Pf.S21_H4.linkRel z Set.univ) ∧ (η.η s = η.η t ↔ (s, t) ∈ MoT.Pf.S21_H4.chain z Set.univ M)) ∧
        ∀ p, (η.η ⁻¹' {p}).encard ≤ M := @n21_F4

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
theorem n23_T8_at_check : ∀ (γ : ℝ) (hγ : γ ∈ Set.Ioo 0 2) (d : ℝ) (hd : 0 < d),
    ∃ Φ : C(ℝ, ℝ × ℝ) → (ℚ × ℚ × ℚ → OnePoint ℂ), Measurable Φ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (h : Ω → IGBlueprint.PlaneField) (ξ : Ω → IGBlueprint.Contour), MoT.Sfc.Coupled γ P h ξ →
        ∀ τ : Ω → ℝ, AEMeasurable τ P → ProbabilityTheory.IndepFun τ (fun x => (h x, ξ x)) P → ∀ᵐ x ∂P, let η := MoT.Sfc.quantumCurve γ (h x) (ξ x)
          ∀ z : C(ℝ, ℝ × ℝ), ⇑z = MoT.Sfc.lengthPair γ (h x) η → MoT.SkB.recAt (τ x) d η.η = Φ (MoT.SkB.incAt (τ x) d z) := @n23_T8_at

end MoT.S21BS
