import MoT.SfcCone
import MoT.Pf.S21_H4Def

/-!
# 21.F4: equal images are finite chains of links, and fibres are finite (statement on paper, no proofs)

paper/proof.tex, Theorem t:fibers, first two sentences; `docs/reading/sections-21-22.md`, node F4. `0 < γ < 2`, `k = γ²`.

Words: `linkRel z I` is "joined by a finite chain of `∼_L`, `∼_R` with all times in `I`" (`drafts/MoT/Pf/S21_H4Def.lean`);
it takes the pair as a continuous map, so the statement produces the continuous map which is `lengthPair`.

The bound is the one of the text, `6M` with `M = 2⌈k / (2(4 - k))⌉ - 1`. The reading has the sharper `6⌈k / (2(4 - k))⌉`;
whoever needs finiteness only takes either.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sec21F4

open MoT MoT.Sfc MoT.Pf.S21_H4

/-- **21.F4.** -/
theorem n21_F4 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∃ z : C(ℝ, ℝ × ℝ), ⇑z = lengthPair γ (h x) (η x) ∧
      (∀ s t : ℝ, (η x).η s = (η x).η t ↔ (s, t) ∈ linkRel z univ) ∧
      ∀ p : ℂ, ((η x).η ⁻¹' {p}).encard ≤ ((6 * (2 * ⌈γ ^ 2 / (2 * (4 - γ ^ 2))⌉₊ - 1) : ℕ) : ℕ∞) := by
  sorry

end MoT.Sec21F4
