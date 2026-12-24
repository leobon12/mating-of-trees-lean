import MoT.Pf.S23_main
import MoT.Pf.S23_T9

open MeasureTheory ProbabilityTheory Set
open IGBlueprint

namespace MoT.Pf.S23_3

open MoT.Sfc

open scoped Filter Topology NNReal ENNReal Real Classical in
/-- **Theorem 23.3.** -/
theorem thm23_3 : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ),
    let η := fun x => quantumCurve γ (h x) (ξ x)
    let Z := fun x => lengthPair γ (h x) (η x)
    (∃ G : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable G ∧
      ∀ᵐ x ∂P, ∃ θ : ℝ, (h x, η x) = similar γ (cis θ) (G (Z x))) ∧
    (∃ G : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable G ∧
      ∀ᵐ x ∂P, ∃ r, HasCap ((η x).interval (-1) 1) r ∧
        ∃ θ : ℝ, similar γ ((r⁻¹ : ℝ) : ℂ) (h x, η x) = similar γ (cis θ) (G (Z x))) ∧
    ∀ (a : ℝ) (e : Side), ∃ G : (ℝ → ℝ × ℝ) → Chain (DBead γ 1), Measurable G ∧
      ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (η x) a e r →
        beads γ r = G (fun u => if 0 ≤ u then Z x (a + e.sign * u) - Z x a else 0) := fun γ hγ P h ξ hC =>
  MoT.Pf.S23_main.thm23_3_of (fun γ hγ => MoT.Pf.S23_T9.t23_9 γ hγ) (fun γ hγ => MoT.Pf.S23_T9.t23_9_cap γ hγ)
    γ hγ P h ξ hC

end MoT.Pf.S23_3
