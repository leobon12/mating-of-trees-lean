import MoT.SfcInverse

/-!
# 23.T11 (statement, no proof)

23.T11: the values of the pair of lengths at the times `j/n` are enough in the limit. For a bounded Borel
`f` of the turned pair of 23.T9 there are Borel functions of these values whose mean square distance to `f`
tends to zero; that is, the mean conditional variance of `f` tends to zero.

Reading: `docs/reading/section-23.md`, T11. Text: after Theorem 23.3 (DMS 1.12).

Already typed and not repeated: `item1_12_mesh` (`drafts/MoT/SfcItems.lean`), the same for tests of the
decorated surface `onSphere₁`, which forgets the embedding. Here `f` reads field and curve in the chart of
`coneField`, turned by `u = conj η(1) / |η(1)|` as in 23.T9, so this is stronger. It follows from `t23_9`
(`MoT.Sec23T9`). The words are those of `drafts/MoT`; no new word. -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint MoT MoT.Sfc

namespace MoT.Sec23

theorem t23_11 (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (f : PlaneField × Contour → ℝ) (hf : Measurable f) (hb : ∃ M, ∀ y, |f y| ≤ M) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    let Z := fun x => lengthPair γ (h x) (η x)
    let u := fun x => (starRingEnd ℂ) ((η x).η 1) / (‖(η x).η 1‖ : ℂ)
    ∃ g : ℕ → (ℤ → ℝ × ℝ) → ℝ, (∀ n, Measurable (g n)) ∧
      Tendsto (fun n : ℕ => eLpNorm (fun x => f (similar γ (u x) (h x, η x)) - g n fun j => Z x (j / n)) 2 P)
        atTop (𝓝 0) := by
  sorry

end MoT.Sec23
