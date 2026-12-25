import MoTAudit.DefsN23

/-! # Mating of trees, statement 1.12, the mesh sentences (challenge)

The statement is copied word for word from `MoT/Num/N1_12_area.lean`; only its name is changed. It stands in the namespace of
its source, so that every name in it is resolved as there. `MoTAudit/DefsN23.lean` imports Mathlib only and copies, under
their own names, the declarations which the statement uses. The comparator checks that each of them is identical to the one
the proof is checked against.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal
open IGBlueprint

namespace MoT.N23

/-- **The analogue of the mesh sentences of Remark 1.12.** It follows from the last sentence of the remark (`I1_12_last`).
For every pair `H` of Minkowski lengths and every bounded Borel function `f` of the
curve which does not change under rotations, there are Borel functions `g n` of the observations `(H(j/n))_{j ∈ ℤ}` whose mean
square distance to `f` tends to `0`: the mean conditional variance of `f` tends to `0`. -/
theorem _root_.MoTAudit.item_1_12_area (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (H : Contour → ℝ → ℝ × ℝ) (hH : IsContentPair γ H)
    (f : Contour → ℝ) (hf : Measurable f) (hb : ∃ M, ∀ c, |f c| ≤ M) (hr : ∀ (θ : ℝ) (c : Contour), f (Sfc.rotate θ c) = f c) :
    ∃ g : ℕ → (ℤ → ℝ × ℝ) → ℝ, (∀ n, Measurable (g n)) ∧
      Tendsto (fun n : ℕ => eLpNorm (fun c => f c - g n fun j => H c (j / n)) 2 (Sfc.curveLaw γ)) atTop (𝓝 0) := by
  sorry

end MoT.N23
