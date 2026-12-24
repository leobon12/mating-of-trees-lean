import MoT.Pf.S19_N19_3
import MoT.SkBJoinDef

/-!
# Join of 19.N19.3

The hypotheses of `Pf.S19_N19_3.n19_3_blocks` are filled by 19.N19.2 (`fillings`), 17.N17.3 (`Pf.S17_N17_3.quantum_clock`, `n17_3_area`) and Theorem 17.1.
-/

set_option autoImplicit false

namespace MoT.JNH

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
/-- **19.N19.3, the blocks of the two halves at a time.** -/
theorem n19_3_blocks : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Set.Ioo 0 2) (P : MeasureTheory.Measure Ω) (h : Ω → IGBlueprint.PlaneField) (ξ : Ω → IGBlueprint.Contour)
    (hC : MoT.Sfc.Coupled γ P h ξ) (t : ℝ),
    ∀ᵐ x ∂P, let η := MoT.Sfc.quantumCurve γ (h x) (ξ x)
      ∀ e : IGBlueprint.Side, let A := MoT.Sfc.outward η t e; let W := IGBlueprint.onSphere (IGBlueprint.win (MoT.Sfc.halfImage η t e))
        let I := fun U : Set IGBlueprint.Sph => {s : ℝ | 0 < s ∧ IGBlueprint.pt (η.η (t + e.sign * s)) ∈ U}
        (∀ U, IGBlueprint.IsComp W U → A.singleBlock U ∧
            (∀ s₁ ∈ I U, ∀ s₂ ∈ I U, ∀ s ∈ Set.Icc s₁ s₂, IGBlueprint.pt (η.η (t + e.sign * s)) ∈ closure U) ∧
            MeasureTheory.volume (I U) = planeArea γ (h x) (IGBlueprint.pt ⁻¹' U)) ∧
          (∀ U U', IGBlueprint.IsComp W U → IGBlueprint.IsComp W U' → U ≠ U' →
            Disjoint (Set.Ioo (A.firstIn U) (A.lastIn U)) (Set.Ioo (A.firstIn U') (A.lastIn U'))) ∧
          (∀ U U', IGBlueprint.IsComp W U → IGBlueprint.IsComp W U' → A.firstIn U < A.firstIn U' → ∀ s ∈ I U, ∀ s' ∈ I U', s < s') ∧
          MeasureTheory.volume {s : ℝ | 0 < s ∧ ∀ U, IGBlueprint.IsComp W U → IGBlueprint.pt (η.η (t + e.sign * s)) ∉ U} = 0 := by
  intro Ω _ γ hγ P h ξ hC t
  exact Pf.S19_N19_3.n19_3_blocks γ hγ P h ξ hC t (Pf.S19_N19_2.fillings γ hγ) (Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC)
    (Pf.S17_N17_3.n17_3_area γ hγ P h ξ hC) (MoT.SkB.thm17_1 γ hγ P h ξ hC t)

end MoT.JNH
