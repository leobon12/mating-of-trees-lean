import MoT.S08AC

/-!
# Piece 8a (report docs/reading/sections-07-10.md): contacts and components of the stopped chord

Text: `paper/parts/11-geometry.tex`, lines 9 to 43.

Differences from the report: the report assumes `w < k/2` and takes `T` a contact time. Neither is needed, so
both are left out: the statement is for all `w > 0` and all times `T`, with the excursions completed by `T`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory IGBlueprint
open scoped NNReal

namespace MoT.S08A

open Anc8

/-- **8a, contacts and components of the stopped chord.** Let `a` be the chord `SLE_k(0; w-2)` in `ℍ` from `0` to
`∞` with the force point at `0⁺`, `0 < k < 4`, `w > 0`. Almost surely:
1. for all times at once, the chord is on the real line exactly at the zeros of the gap `V - W`;
2. the chord is strictly increasing on these times;
3. for all times `T` at once: the closed curve `η[v₀, v₁] ∪ [η(v₀), η(v₁)]` of each excursion `(v₀, v₁)` of the
   chord completed by the time `T` is a Jordan curve, and its inside is a bounded component of `ℍ ∖ η[0, T]`;
4. each bounded component of `ℍ ∖ η[0, T]` is the inside of exactly one of these curves. -/
theorem contacts_components {k w : ℝ} (hk0 : 0 < k) (hk : k < 4) (hw : 0 < w) :
    ∀ᵐ a ∂stageLaw k (.one .right 0 (w - 2)),
      zeros a = {t | (a.η t).im = 0} ∧
      StrictMonoOn (fun t => (a.η t).re) (zeros a) ∧
      ∀ T : ℝ≥0,
        (∀ g : ArcGap a T, LQGMetric.JordanMap.IsJordanCurve g.loop ∧
          IsComp (H \ a.track T) g.inside ∧ Bornology.IsBounded g.inside) ∧
        ∀ A : Set ℂ, IsComp (H \ a.track T) A → Bornology.IsBounded A → ∃! g : ArcGap a T, A = g.inside := by
  filter_upwards [ae_chord hk0 hk hw] with a h
  refine ⟨h.zeros_eq, fun s hs t ht hst => h.re_lt hst ((mem_zeros h).1 hs) ((mem_zeros h).1 ht), fun T =>
    ⟨fun g => ⟨jordan_loop h g, isComp_inside h g, bounded_inside h g⟩, fun A hA hb => ?_⟩⟩
  obtain ⟨g, rfl⟩ := exists_gap h hA hb
  exact ⟨g, rfl, fun g' e => (inside_inj h e).symm⟩

end MoT.S08A
