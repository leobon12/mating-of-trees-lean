import MoT.Pf.S02_B6
import MoT.Pf.S02_B7m

/-!
# Probabilistic words, part 2: regenerative sets, local time, gaps; Lemmas 2.1 and 2.2 of the text

A random closed unbounded set `F ⊆ [0,∞)` is coded by its next-point function `t ↦ min (F ∩ [t,∞))`; its law is the law of this
process. (`{F ∩ [s,t) ≠ ∅} = {next s < t}`: this is the usual σ-algebra on closed sets.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-! ## Lemma 2.1 -/

/-- **Lemma 2.1 (Regeneration with the observed process).** The case `β = 1` is the whole line, `F = [0,∞)`, `ℓ_t = t`. -/
theorem lemma_2_1 {P : Measure Ω} [IsProbabilityMeasure P] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E} (h : IsRegen 𝓕 F X P) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ ∃ ℓ : ℝ≥0 → Ω → ℝ≥0, IsLocalTime 𝓕 F X β ℓ P :=
  MoT.Pf.S02_B6.lemma_2_1 h

/-! ## Lemma 2.2: the marks -/

/-- **Lemma 2.2 (Marks).** For `β < 1` and continuous `X` the points `(ℓ_b, e, ζ)` of the gaps `(a,b)` form a Poisson process with
intensity `dv n(de, dζ)`, `n(ζ > t) = t^{-β}/Γ(1-β)`, `n(sup|e| > r) < ∞`. -/
theorem lemma_2_2 {P : Measure Ω} [IsProbabilityMeasure P] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E} (h : IsRegen 𝓕 F X P) (hX : ∀ᵐ ω ∂P, Continuous (path X ω))
    {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 F X β ℓ P) :
    ∃ n : Measure (C(ℝ≥0, E) × ℝ≥0), SigmaFinite n ∧ n {q | q.2 = 0} = 0 ∧
      (∀ t : ℝ, 0 < t → n {q | t < q.2} = ENNReal.ofReal (t ^ (-β) / Real.Gamma (1 - β))) ∧
      (∀ r : ℝ, 0 < r → n {q | ∃ u, r < ‖q.1 u‖} < ⊤) ∧
      IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path X ω))) (leb.prod n) P :=
  MoT.Pf.S02_B7m.lemma_2_2 h hX h0 h1 hℓ

end MoT.Lev
