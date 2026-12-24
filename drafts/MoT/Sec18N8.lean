import MoT.SfcCone

/-!
# 18.N18.8: each walk is locally injective inside (0,1) (statement on paper, no proof)

`paper/proof.tex`, "locally simple rays" (proof of the theorem on the time fibres); the local arcs of 18.N18.1, read for the
walks `walk` of the curve. Used by 21.F1 and 21.F2.

The generality is that of `lemma18_1`: the visits of a list `z` of prescribed points, a list `T` of deterministic quantum
times, and Lebesgue almost every finite tuple of further times, all on one event. Only local injectivity is claimed: for
`8/3 < γ²` a walk from an interior point meets itself, at parameters which are not close. Near the parameters `0` and `1`
nothing is claimed. The parameter is that of the curve and carries no time or length.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Sfc

/-- **18.N18.8.** -/
theorem n18_8 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, ∀ t ∈ markTimes (η x) z ∪ range T ∪ range s, ∀ i,
      ∀ a ∈ Ioo (0 : ℝ) 1, ∃ d : ℝ, 0 < d ∧ InjOn (walk (γ ^ 2) (η x) t i).run (Icc (a - d) (a + d)) := by
  sorry

end MoT.Sfc
