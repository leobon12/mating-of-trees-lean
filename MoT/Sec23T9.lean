import IGBlueprint.Lib.N73_1FinSym
import MoT.SfcInverseDef
import MoT.SfcConeDef

/-!
# 23.T9 (statements)

23.T9: the two-sided pair determines field and curve on the cone up to rotation, in the chart of
`coneField` (part (i)), and after the dilation which gives `η [-1, 1]` capacity one (part (ii)).

Text: Theorem 23.3, first part.

Already typed and not repeated: `item1_11` (`MoT/SfcItems.lean`) and the first two clauses of
`thm23_3` (`MoT/SfcInverse.lean`). There the function may depend on the probability space and the
angle of rotation is only said to exist. Here one Borel function serves every coupling, and the rotation is
the one of the node: `u = conj η(1) / |η(1)|`, which turns `η(1)` to the positive axis; so the turned pair
is itself determined by `Z`. The first test below gives back the first clause of `thm23_3`.

The words are `Coupled`, `quantumCurve`, `lengthPair`, `similar`, `HasCap` of `drafts/MoT`; no new word.
`similar γ u (h, η)` is `(h (u⁻¹ ·) + Q log |u⁻¹|, u η)`, and the logarithm is zero for `|u| = 1`. -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open IGBlueprint MoT MoT.Sfc

namespace MoT.Sec23

/-- Part (i): the pair turned so that `η(1) > 0` is one Borel function of the pair of lengths. -/
theorem t23_9 (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∃ Φ : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable Φ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        ∀ᵐ x ∂P, (η x).η 1 ≠ 0 ∧
          similar γ ((starRingEnd ℂ) ((η x).η 1) / (‖(η x).η 1‖ : ℂ)) (h x, η x) = Φ (Z x) := by
  sorry

end MoT.Sec23
