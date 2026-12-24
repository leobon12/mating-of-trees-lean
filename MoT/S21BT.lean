import MoT.S21BTA
import MoT.S19BRA
import MoT.Pf.S21_H3

/-!
# Bridge 21.H3: our form (`SkBa`) from other forms

Used: `Pf.S21_H3.h21_3` (chains and `EqvGen halfSame`), `Pf.S21_F4.n21_F4` (at most `M` visits of a
point, `M` depending only on `γ`), the clock `S21BR.curve_facts`, and the reading of the half `S19BRA.n19_3_read`, of which only the disjointness of
the closed traversal intervals and their position in `[0, ∞)` are needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc MoT.SkB MoT.Sec21H MoT.Pf.S21_H4

namespace MoT.S21BT

/-- **21.H3, Theorem 21.2 in a half**, our form. -/
theorem n21_H3 : ∀ (γ : ℝ) (hγ : γ ∈ Ioo 0 2),
    ∃ M : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ (a : ℝ) (e : Side), ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ z : C(ℝ, ℝ × ℝ), ⇑z = lengthPair γ (h x) η → ∀ r V F b, HalfLift γ (h x) η a e r V F b → ∀ u ≥ 0, ∀ v ≥ 0,
          (SameHat η a e r V b u v ↔ (a + e.sign * u, a + e.sign * v) ∈ linkRel z (sideTimes a e)) ∧
            (SameHat η a e r V b u v → (a + e.sign * u, a + e.sign * v) ∈ chain z (sideTimes a e) M) := by
  intro γ hγ
  refine ⟨6 * (2 * ⌈γ ^ 2 / (2 * (4 - γ ^ 2))⌉₊ - 1), ?_⟩
  intro Ω _ P h ξ hC a e
  filter_upwards [Pf.S21_H3.h21_3 γ hγ P h ξ hC fun _ => a, Pf.S21_F4.n21_F4 γ hγ P h ξ hC, S21BR.curve_facts hγ hC,
    S19BRA.n19_3_read γ hγ P h ξ hC a e] with x h3 h4 hc hR
  intro η z hz r V F b H u hu v hv
  obtain ⟨z₁, hz₁, h3⟩ := h3
  obtain rfl : z₁ = z := DFunLike.coe_injective (hz₁.trans hz.symm)
  obtain ⟨z₂, hz₂, h4, hfib⟩ := h4
  obtain rfl : z₂ = z₁ := DFunLike.coe_injective (hz₂.trans hz.symm)
  have key : SameHat η a e r V b u v ↔ (a + e.sign * u, a + e.sign * v) ∈ linkRel z₂ (sideTimes a e) := by
    rw [← eqvGen_halfSame_iff H (hR r V F b H) hc.1 hc.2.1 hc.2.2, ← image_eq_sideTimes a e]
    exact h3 a (Or.inl ⟨0, rfl⟩) e u v hu hv
  refine ⟨key, fun hS => chain_of_card (le_trans (encard_le_encard fun t ht => ?_) (hfib (η.η (a + e.sign * u)))) (key.1 hS)⟩
  exact ((h4 _ _).2 (linkRel_mono (subset_univ _) ht)).symm

end MoT.S21BT
