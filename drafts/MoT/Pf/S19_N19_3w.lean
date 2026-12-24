import MoT.Pf.S19_N19_3
import MoT.Pf.S17_N17_3
import MoT.Pf.S17_N17_6

/-!
# 19.N19.3, the blocks, without named hypotheses

`MoT.Pf.S19_N19_3.n19_3_blocks` has four named hypotheses: the fillings (19.N19.2), the two facts of 17.N17.3 about the
curve in quantum time, and Theorem 17.1 at the time `t`. All four have proofs (`fillings`, `quantum_clock`, `n17_3_area`,
`n17_6`), so the statement holds as it is typed in `MoT.Sec19N3`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N19_3w

open MoT MoT.Sfc

variable {Ω : Type} [MeasurableSpace Ω]

/-- **19.N19.3, the blocks**, the typed statement. -/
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
          volume {s : ℝ | 0 < s ∧ ∀ U, IsComp W U → pt (η.η (t + e.sign * s)) ∉ U} = 0 :=
  MoT.Pf.S19_N19_3.n19_3_blocks γ hγ P h ξ hC t (MoT.Pf.S19_N19_2.fillings γ hγ)
    (MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC) (MoT.Pf.S17_N17_3.n17_3_area γ hγ P h ξ hC)
    (MoT.Pf.S17_N17_6.n17_6 γ hγ P h ξ hC t)

end MoT.Pf.S19_N19_3w
