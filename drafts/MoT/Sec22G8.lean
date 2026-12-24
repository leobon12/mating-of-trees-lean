import MoT.Sec22G8Def

/-!
# 22.G8: one vertical test for all exterior charts (`31-comparison.tex` lines 44 to 119, `docs/reading/sections-21-22.md` G8)

`h_*` is the first-hit field of a thick wedge of weight `W ≥ γ²/2` (drift `d ≥ 0`), that is `thickField γ W` on `ℍ`. Used by 22.G9.
Both are proved by group L (24 December, three standard axioms); the proofs come with those of Half 1.

* `g8`: eq. `testpos`. The event is a Borel set `E` of fields, so that it can be intersected with an independent event.
  The scale is in `[a₀, a₁]`, `0 < a₀`; every compact `I ⊂ (0,∞)` lies in such an interval.
* `g8_neg`: "its pairing with `φ_T` would be negative if `T + 1 + log D₀ ≤ 0`, since every old average strictly to the left of zero is
  negative". In 22.G9 the field `chg γ farStrip (g ∘ exp) h_*` is `chg γ farStrip (D₀ · exp) h₀` (by `chg_comp`), and `SecPair.unique` gives
  `D₀ > e^{-T-1}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Sec22

/-- **22.G8**, text `eq:testpos`. For every sufficiently large `T` there is a Borel event `E` of probability at least `1/4` under the law of
`h_*`, on which the pairing `(G^* H_*, φ_T)` over the closed section exists and is positive for all exterior charts with scale in `[a₀, a₁]`. -/
theorem g8 {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 ≤ W) {ϕ : ℝ → ℝ} (hϕ : IsBump ϕ) {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T, T₀ ≤ T → ∃ E : Set HField, MeasurableSet E ∧ 1 / 4 ≤ thickField γ W E ∧
      ∀ h ∈ E, ∀ a ∈ Icc a₀ a₁, ∀ g, ExtChart a g →
        ∃ l, 0 < l ∧ SecPair ϕ T (chg γ farStrip (fun z => g (Complex.exp z)) h) l := by
  sorry

/-- **22.G8**, the other side: almost surely, for all tests, all `T ≥ 1` and all `D > 0` with `T + 1 + log D ≤ 0`, the pairing of the field
`H₀(· + log D)` with `φ_T` exists and is negative. -/
theorem g8_neg {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 ≤ W) :
    ∀ᵐ h ∂thickField γ W, ∀ ϕ, IsBump ϕ → ∀ T D : ℝ, 1 ≤ T → 0 < D → T + 1 + Real.log D ≤ 0 →
      ∃ l, l < 0 ∧ SecPair ϕ T (chg γ farStrip (fun z => (D : ℂ) * Complex.exp z) h) l := by
  sorry

end MoT.Sec22
