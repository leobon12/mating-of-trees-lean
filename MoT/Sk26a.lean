import MoT.Sk26Def

/-!
# Section 26, pieces 2, on the sample: existence of the timed disks, fibres, Tr1, Tr5, Tr6, Tr7

Text `39-transfer.tex` 1-92, 235-304. `γ ∈ (√2, 2)`; `Coupled`: the cone with its curve; `z = futPath`, the pair
of lengths after time zero; the gaps are those of `ancFree z`, the beads those of `simMin z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk26

open MoT.Sfc MoT.Lev
open MoT.S02C9 (Mk)

/-- **26.Tr7, the rooted disk is a function of the gap** (`39-transfer` 26, 270-304). One Borel map `Ψ` gives, almost surely for all gaps of
either colour, the timed disk: field and filling in the centred chart. For the mark with exchanged colours it gives the mirror image. -/
theorem n26_Tr7 (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) :
    ∃ Ψ : Mk → TDisk, Measurable Ψ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          let z := futPath γ (h x) η
          ∀ a b : ℝ≥0, IsGap (ancFree z) a b → IsTimedDisk γ (h x) η a b (Ψ (gapExc z a b)) ∧
            Ψ (Sk02x.swapMark (gapExc z a b)) = (Ψ (gapExc z a b)).flip := by
  sorry

end MoT.Sk26
