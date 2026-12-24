import MoT.SkBDef
import MoT.Pf.S21_H4Def

/-!
# Border pieces of Section 21, and 23.T2: links, records and banks, topology of the intervals

The path is given as a continuous function: `z : C(ℝ, ℝ × ℝ)` with `⇑z = lengthPair γ (h x) η`; it exists almost surely and is unique
(`SkB.n21_path`). 21.H4 (`linkRel` and `chain` are Borel), 21.O1, 21.O2, 21.T1 are proved in `Pf`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc MoT.Pf.S21_H4

namespace MoT.SkB

variable {Ω : Type} [MeasurableSpace Ω]

/-! ## 21.H1, 21.H3: links and the points of the half -/

/-- **21.H3, Theorem 21.2 in a half.** For each `γ` one number `M`: at a fixed `a`, almost surely, for both sides and every timed list, two times of the
half have the same point of the intrinsic half exactly when they are joined by a chain of links with all times on that side of `a`; at most `M`
links are needed. Text: 28-fibers 164–261. -/
theorem n21_H3 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ M : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ (a : ℝ) (e : Side), ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ z : C(ℝ, ℝ × ℝ), ⇑z = lengthPair γ (h x) η → ∀ r V F b, HalfLift γ (h x) η a e r V F b → ∀ u ≥ 0, ∀ v ≥ 0,
          (SameHat η a e r V b u v ↔ (a + e.sign * u, a + e.sign * v) ∈ linkRel z (sideTimes a e)) ∧
            (SameHat η a e r V b u v → (a + e.sign * u, a + e.sign * v) ∈ chain z (sideTimes a e) M) := by
  sorry

/-! ## 21.F0, 21.O3, 21.F4: the plane -/

/-- **21.F4, Theorem 21.2 in the plane.** For each `γ` one number `M`: almost surely two times have the same image exactly when they are joined by a
finite chain of links, at most `M`; and no point has more than `M` visits. Text: 28-fibers 136–163. -/
theorem n21_F4 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ M : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        (∀ z : C(ℝ, ℝ × ℝ), ⇑z = lengthPair γ (h x) η → ∀ s t,
          (η.η s = η.η t ↔ (s, t) ∈ linkRel z univ) ∧ (η.η s = η.η t ↔ (s, t) ∈ chain z univ M)) ∧
        ∀ p, (η.η ⁻¹' {p}).encard ≤ M := by
  sorry

end MoT.SkB
