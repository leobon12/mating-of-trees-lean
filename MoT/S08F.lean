import MoT.S08FH
import MoT.S08FJ

/-!
# Piece 8f : what the driver determines

Text: `paper/parts/11-geometry.tex`, lines 60 to 66, 262 to 299 and 377 to 397. `chart_of_driver_chord` for the chord, `chart_of_driver_disk` for
the ray. For fixed paths they are `chart_chord` (`S08FJ`) and `chart_disk` (`S08FH`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S08F

open Anc6 Anc7 Anc8 Sk08

/-- **8f, chord.** There are Borel maps `G`, `J` such that almost surely, for each excursion `(v₀, v₁)` of the chord `SLE_k(0; w-2)`, each strip
chart `F` of its component and each `v₀ < v < v₁`: the chart of the component in the current half-plane, with the cut at zero, is `G` of the
marked driver after `v`, and the displacement of the cut from `v` to `v + r` is `J` of the driver after `v` and of `r`. Only the driver up to
the first closing time `v₁` is used: `p` is any continuous path which agrees with it so long. -/
theorem chart_of_driver_chord {k w : ℝ} (hk0 : 0 < k) (hk : k < 4) (hw : 0 < w) :
    ∃ (G : C(ℝ≥0, ℝ × ℝ) × ℂ → ℂ) (J : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 → ℝ), Measurable G ∧ Measurable J ∧
      ∀ᵐ a ∂stageLaw k (.one .right 0 (w - 2)), ∀ (T : ℝ≥0) (g : ArcGap a T) (F : ℂ → ℂ) (x y : ℝ → ℝ),
        ArcChart g F x y → ∀ v : ℝ≥0, v ∈ Ioo g.1.1 g.1.2 → ∀ p : C(ℝ≥0, ℝ × ℝ),
          (∀ s, v + s ≤ g.1.2 → p s = aheadH a v s) →
          (∀ z ∈ S, a.centered v (F (z + x v)) = G (p, z)) ∧
          ∀ r : ℝ≥0, v + r < g.1.2 → x v - x (v + r : ℝ≥0) = J (p, r) := by
  obtain ⟨G, J, hG, hJ, H⟩ := chart_chord
  refine ⟨G, J, hG, hJ, ?_⟩
  filter_upwards [S08A.ae_chord hk0 hk hw] with a h T g F x y hc v hv p hp
  exact H ⟨h, hc, hv⟩ p hp

/-- **8f, ray.** The same for the whole-plane ray `SLE_k(w-2)`: `F` is the chart in the current disk at the inward time `v`,
`Φ_{-v} ∘ F = exp ∘ Ψ`, as in 8e, and the cut is at the larger coordinate `cutCoord`. -/
theorem chart_of_driver_disk {k w : ℝ} (hk0 : 0 < k) (hk : k < 4) (hw : 0 < w) :
    ∃ (G : C(ℝ≥0, ℂ × ℝ) × ℂ → ℂ) (J : C(ℝ≥0, ℂ × ℝ) × ℝ≥0 → ℝ), Measurable G ∧ Measurable J ∧
      ∀ᵐ a ∂wpLaw k (w - 2) 0, ∀ l : ℝ → ℂ, Continuous l → Function.Injective l → (∀ t, Complex.exp (l t) = a.η t) →
        ∀ s₀ u₀ s₁ u₁, Consecutive l s₀ u₀ s₁ u₁ → ∀ Ψ x₁ x₂, LensChart l s₀ u₀ s₁ u₁ Ψ x₁ x₂ →
          ∀ v ∈ Ioo (max s₀ u₀) (max s₁ u₁), ∀ p : C(ℝ≥0, ℂ × ℝ),
            (∀ s : ℝ≥0, v + s ≤ max s₁ u₁ → p s = aheadD a v s) →
            (∀ F : ℂ → ℂ, (∀ z ∈ S, F z ∈ D ∧ rayChart a (-v) (F z) = Complex.exp (Ψ z)) →
              ∀ z ∈ S, F (z + cutCoord x₁ x₂ s₁ u₁ v) = G (p, z)) ∧
            ∀ r : ℝ≥0, v + r < max s₁ u₁ → cutCoord x₁ x₂ s₁ u₁ v - cutCoord x₁ x₂ s₁ u₁ (v + r) = J (p, r) := by
  obtain ⟨G, J, hG, hJ, H⟩ := chart_disk
  refine ⟨G, J, hG, hJ, ?_⟩
  have hae := S08C.ae_ln (p := ⟨k, w - 2, 0⟩) ⟨hk0, by show -2 < w - 2; linarith⟩ hk
  rw [show Seed.rayLaw ⟨k, w - 2, 0⟩ = wpLaw k (w - 2) 0 by simp [Seed.rayLaw, Seed.μ]] at hae
  filter_upwards [hae] with a h l hl _ he s₀ u₀ s₁ u₁ c Ψ x₁ x₂ ch v hv p hp
  exact H ⟨h, hl, he, c, ch, hv⟩ p hp

end MoT.S08F
