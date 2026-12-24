import MoT.S08CC

/-!
# Piece 8c (report docs/reading/sections-07-10.md): contact pairs

Text: `paper/parts/11-geometry.tex`, subsection "Two translates in the disk problem", from "Repeats are exactly collisions" to
"These observations include contacts of more than two strands".

Difference from the report: the report assumes `w < k/2`. This is not needed (for `w ≥ k/2` the statement is also true), so it is left out.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory IGBlueprint
open scoped Real

namespace MoT.S08C

/-- **8c, contact pairs.** Let `a` be the whole-plane ray `SLE_k(w-2)` from `0` to `∞`, `0 < k < 4`, `w > 0`. Almost surely there is
a continuous injective lift `l` of the ray, `exp ∘ l = a.η`, and for each continuous injective lift `l`:
1. the two times of a contact pair are different;
2. the contact pairs are ordered in the same way in both coordinates;
3. `(s, u) ↦ max s u` is a strictly increasing homeomorphism from the contact pairs onto the repeat times;
4. for a contact pair, `min s u` is the last visit to `a.η v` before `v = max s u`;
5. the repeat times are exactly the collision times, at which the angular gap `a.X` is `0` or `2π`. -/
theorem contact_pairs {k w : ℝ} (hk0 : 0 < k) (hk : k < 4) (hw : 0 < w) :
    ∀ᵐ a ∂wpLaw k (w - 2) 0,
      (∃ l : ℝ → ℂ, Continuous l ∧ Function.Injective l ∧ ∀ t, Complex.exp (l t) = a.η t) ∧
      ∀ l : ℝ → ℂ, Continuous l → Function.Injective l → (∀ t, Complex.exp (l t) = a.η t) →
        (∀ x ∈ contactPairs l, x.1 ≠ x.2) ∧
        (∀ x ∈ contactPairs l, ∀ y ∈ contactPairs l, x.1 < y.1 ↔ x.2 < y.2) ∧
        (∃ h : contactPairs l ≃ₜ repeatTimes a.η,
          (∀ x, (h x : ℝ) = max x.1.1 x.1.2) ∧ ∀ x y, x.1.1 < y.1.1 ↔ h x < h y) ∧
        (∀ x ∈ contactPairs l, IsGreatest {r | r < max x.1 x.2 ∧ a.η r = a.η (max x.1 x.2)} (min x.1 x.2)) ∧
        repeatTimes a.η = {v | a.X v = 0 ∨ a.X v = 2 * π} := by
  have hp : (⟨k, w - 2, 0⟩ : Seed).good := ⟨hk0, by show -2 < w - 2; linarith⟩
  have hae := ae_ln hp hk
  rw [show (⟨k, w - 2, 0⟩ : Seed).rayLaw = wpLaw k (w - 2) 0 by simp [Seed.rayLaw, Seed.μ]] at hae
  filter_upwards [hae] with a h
  refine ⟨⟨a.tipLog, h.fine.cont, h.fine.line.inj, h.fine.exp⟩, fun l hl _ he => ⟨fun x hx => pair_ne h hl he hx,
    fun x hx y hy => pair_order h hl he hx hy, exists_homeo h hl he, fun x hx => pair_last h hl he hx, repeatTimes_eq h⟩⟩

end MoT.S08C
