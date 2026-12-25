import MoT.Num.N23_4Root

/-! # Proposition 23.4 -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23

/-- **Proposition 23.4.** In Euclidean area time the two closed relations `E_L`, `E_R` are one Borel function `E` of the
filling alone and determine it up to rotation. The bounded pair `A`, a function of the filling, is continuous, has `E_i` as
the relation "both values are equal to the minimum in between", and recovers the filling up to rotation. -/
theorem n23_4 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ E : Side → Set (Contour × ℝ × ℝ), (∀ i, MeasurableSet (E i)) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour),
        Sfc.Coupled γ P h ξ → ∀ᵐ x ∂P,
          (StrictMono (quantumTime γ (h x) (ξ x)) ∧ Continuous (quantumTime γ (h x) (ξ x)) ∧
            Function.Surjective (quantumTime γ (h x) (ξ x)) ∧
            ∀ t, (Sfc.quantumCurve γ (h x) (ξ x)).η (quantumTime γ (h x) (ξ x) t) = (ξ x).η t) ∧
          ∀ i, IsClosed (areaRel γ i (h x) (ξ x)) ∧ areaRel γ i (h x) (ξ x) = {p | (ξ x, p) ∈ E i}) ∧
      (∃ S : Set Contour, (∀ᵐ c ∂Sfc.curveLaw γ, c ∈ S) ∧ ∀ c ∈ S, ∀ c' ∈ S,
        (∀ i p, (c, p) ∈ E i ↔ (c', p) ∈ E i) → ∃ θ : ℝ, c' = Sfc.rotate θ c) ∧
      (∀ᵐ c ∂Sfc.curveLaw γ, Continuous (pairA γ c) ∧
        ∀ i, Sfc.treeRel (fun t => Sfc.coord i (pairA γ c t)) = {p | (c, p) ∈ E i}) ∧
      ∃ G : (ℝ → ℝ × ℝ) → Contour, Measurable G ∧ ∀ᵐ c ∂Sfc.curveLaw γ, ∃ θ : ℝ, c = Sfc.rotate θ (G (pairA γ c)) :=
  n23_4_root γ hγ

end MoT.N23
