import MoT.SfcCone

/-!
# 23.T10: each intrinsic half is one Borel function of its own increments (statement; the proof is open)

Reading: `docs/reading/section-23.md`, T10. Used at 31.B1 (`sections-31-33-second.md`, step 1), which needs one function for
all times. Text: Theorem 23.3, the halves.

Already typed and not repeated: `thm23_3` (`drafts/MoT/SfcInverse.lean`), whose third clause lets the function depend on the
time `a` and on the probability space; here one function for each side serves every time and every coupling, and that clause
follows (test below). Existence of the half: `prop19_1` (`drafts/MoT/SfcCone.lean`).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open IGBlueprint

namespace MoT.Sfc

/-- **23.T10**: one Borel function for each side, for all times and all couplings. -/
theorem T10_half_decoder (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∃ G : Side → (ℝ → ℝ × ℝ) → Chain (DBead γ 1), (∀ e, Measurable (G e)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        ∀ (a : ℝ) (e : Side), ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (η x) a e r →
          beads γ r = G e (fun u => if 0 ≤ u then Z x (a + e.sign * u) - Z x a else 0) := by
  sorry

/-! ### Test -/

example (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    let Z := fun x => lengthPair γ (h x) (η x)
    ∀ (a : ℝ) (e : Side), ∃ G : (ℝ → ℝ × ℝ) → Chain (DBead γ 1), Measurable G ∧
      ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (η x) a e r →
        beads γ r = G (fun u => if 0 ≤ u then Z x (a + e.sign * u) - Z x a else 0) := by
  intro η Z a e
  obtain ⟨G, hG, H⟩ := T10_half_decoder γ hγ
  exact ⟨G e, hG e, H P h ξ hC a e⟩

end MoT.Sfc
