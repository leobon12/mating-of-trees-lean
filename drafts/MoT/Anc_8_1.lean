import MoT.Anc8Def

/-!
# Anchor 8.1: accesses and ends in the disk problem (text Lemma 8.1, `l:access`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

open Anc7 Anc8

/-- **Lemma 8.1** (`paper/parts/11-geometry.tex`, lines 164 to 178, with the preparation in lines 81 to 162
and the consequences in lines 262 to 312). Let `0 < w < k/2`, let `ξ` be a continuous injective lift of the
inward ray, and take two consecutive contacts `ξ(sᵢ) = ξ(uᵢ) + 2πi` with `vᵢ = max(sᵢ, uᵢ)`. The lifted
component between them has strip charts; let `Ψ`, `x₁`, `x₂` be any of them (`LensChart`) and
`C = exp(Ψ(S))` the physical component. At every cut `v` with `v₀ < v < v₁`, let `Φ = Φ_{-v}` be the current
physical chart and `F` the chart of `C` in the current disk, `Φ ∘ F = exp ∘ Ψ`. Then:

1. `C` is in the open target domain; `v₁` is the first collision after `v`; `F(S)` is a component of the disk
   minus the future arc through `v₁`, it does not contain zero, and it is still in the domain of zero at each
   earlier time: it is separated from zero at the first subsequent collision;
2. (`eq:ends`) a point of a side with ray time `≤ v` goes to the circle, a point with ray time `> v` goes to
   the future ray at this time, inside the disk, where the future ray is simple. So the part of the boundary
   on the circle ends at the coordinates `x₁(min(v,s₁))`, `x₂(min(v,u₁))`, with `-∞` for the closing point;
3. in the chart cut at the larger coordinate `m(v)` one has the geometry of Lemma 6.2 (`FreeEnd`): the end
   `+∞`, that is the opening access `p`, is the force `V` on a free circular arc, and the tip `U`, the force
   and zero are not inside;
4. the end `-∞`, that is `q`, is the point of the future ray at `v₁`;
5. `m` is continuous, strictly monotone and onto `ℝ` (it increases in the reverse time `t = -v`).

Readings and repairs (`docs/reading/sections-07-10.md`): G4, the marks. "The closing access incident to the final incoming
strand" is this: exactly one of `s₁`, `u₁` is equal to `v₁` (`S08C.contact_pairs`); by 2 the times of the
future ray just before `v₁` are attained at exactly one boundary point of the strip, on the side with this
last time, and its coordinate tends to `-∞`. G5: "no other component is lost at that collision" is only used
in the proof and is not stated. -/
theorem anc_8_1 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∀ᵐ a ∂wpLaw (γ ^ 2) (w - 2) 0, ∀ l : ℝ → ℂ, Continuous l → Function.Injective l →
      (∀ t, Complex.exp (l t) = a.η t) → ∀ s₀ u₀ s₁ u₁, Consecutive l s₀ u₀ s₁ u₁ →
      s₁ ≠ u₁ ∧ (∃ Ψ x₁ x₂, LensChart l s₀ u₀ s₁ u₁ Ψ x₁ x₂) ∧
      ∀ Ψ x₁ x₂, LensChart l s₀ u₀ s₁ u₁ Ψ x₁ x₂ →
        (∀ v ∈ Ioo (max s₀ u₀) (max s₁ u₁),
          let r := a.inward v
          let rest : ℝ → ℝ≥0 := fun s => (s - v).toNNReal
          ∃ F : ℂ → ℂ,
            (∀ z ∈ S, F z ∈ D ∧ rayChart a (-v) (F z) = Complex.exp (Ψ z)) ∧
            ((∀ s ∈ Ioo v (max s₁ u₁), s ∉ collisions a) ∧ max s₁ u₁ ∈ collisions a ∧
              IsComp (D \ r.tip '' Icc 0 (rest (max s₁ u₁))) (F '' S) ∧ (0 : ℂ) ∉ F '' S ∧
              ∀ s ∈ Ioo v (max s₁ u₁), F '' S ⊆ r.dom (rest s)) ∧
            ((∀ s ∈ Ioo s₀ s₁, (s ≤ v → ∃ ζ ∈ circle, Tendsto F (edge (x₁ s) 0) (𝓝 ζ)) ∧
                (v < s → Tendsto F (edge (x₁ s) 0) (𝓝 (r.tip (rest s))))) ∧
              (∀ u ∈ Ioo u₀ u₁, (u ≤ v → ∃ ζ ∈ circle, Tendsto F (edge (x₂ u) π) (𝓝 ζ)) ∧
                (v < u → Tendsto F (edge (x₂ u) π) (𝓝 (r.tip (rest u))))) ∧
              (∀ s ∈ Ioo v (max s₁ u₁), r.tip (rest s) ∈ D) ∧
              InjOn (fun s => r.tip (rest s)) (Ico v (max s₁ u₁))) ∧
            Anc6.FreeEnd .disk (fun z => F (z + cutCoord x₁ x₂ s₁ u₁ v))
              (rayTip a (-v)) (rayForce a (-v)) ∧
            Tendsto F endNeg (𝓝 (r.tip (rest (max s₁ u₁))))) ∧
        Runs (cutCoord x₁ x₂ s₁ u₁) (max s₀ u₀) (max s₁ u₁) := by
  sorry

end MoT.Anc
