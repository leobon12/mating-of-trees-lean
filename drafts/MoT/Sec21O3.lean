import MoT.SfcInverse

/-!
# 21.O3: finitely many vertices over each point, statement only

`docs/reading/sections-21-22.md`, node O3. A vertex of colour `i` over `p` is a class of the scalar relation of colour `i`
with at least two times, over `p`. There are at most `⌈k / (2(4 - k))⌉` of them, `k = γ²`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Sfc

/-- **21.O3.** Almost surely, for every colour and every point `p`, at most `⌈k / (2(4 - k))⌉` classes of the scalar
relation with at least two times lie over `p`. -/
theorem n21_O3 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ (i : Side) (p : ℂ),
      {C : Set ℝ | C.Nontrivial ∧
          (∃ u, C = {v | (u, v) ∈ treeRel (fun r => coord i (lengthPair γ (h x) (η x) r))}) ∧
          ∃ u ∈ C, (η x).η u = p}.encard ≤ (⌈γ ^ 2 / (2 * (4 - γ ^ 2))⌉₊ : ℕ∞) := by
  sorry

end MoT.Sfc
