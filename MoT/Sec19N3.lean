import MoT.SfcCone

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S19

open MoT MoT.Sfc

variable {Ω : Type} [MeasurableSpace Ω]

/-- At a fixed quantum time, in both halves: every block is filled in one interval and the blocks one after the other, in
the order of their labels; the times in a block have length equal to its area; almost every time is in some block. -/
theorem n19_3_blocks (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (t : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ e : Side, let A := outward η t e; let W := onSphere (win (halfImage η t e))
        let I := fun U : Set Sph => {s : ℝ | 0 < s ∧ pt (η.η (t + e.sign * s)) ∈ U}
        (∀ U, IsComp W U → A.singleBlock U ∧
            (∀ s₁ ∈ I U, ∀ s₂ ∈ I U, ∀ s ∈ Icc s₁ s₂, pt (η.η (t + e.sign * s)) ∈ closure U) ∧
            volume (I U) = planeArea γ (h x) (pt ⁻¹' U)) ∧
          (∀ U U', IsComp W U → IsComp W U' → U ≠ U' →
            Disjoint (Ioo (A.firstIn U) (A.lastIn U)) (Ioo (A.firstIn U') (A.lastIn U'))) ∧
          (∀ U U', IsComp W U → IsComp W U' → A.firstIn U < A.firstIn U' → ∀ s ∈ I U, ∀ s' ∈ I U', s < s') ∧
          volume {s : ℝ | 0 < s ∧ ∀ U, IsComp W U → pt (η.η (t + e.sign * s)) ∉ U} = 0 := by
  sorry

end MoT.S19
