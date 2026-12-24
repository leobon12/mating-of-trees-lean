import Mathlib

/-!
# Piece 29.N1, part A: two dense sets of times with one order

`exists_iso`: an order preserving bijection between two dense sets of positive times extends to an increasing homeomorphism of `[0,∞)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace MoT.S29N1

/-- A relation between times which is increasing in both directions, with dense domain and dense range, extends to an increasing
homeomorphism of `[0,∞)`. -/
theorem exists_iso {R : ℝ≥0 → ℝ≥0 → Prop} (hR : ∀ a b a' b', R a b → R a' b' → (a < a' ↔ b < b'))
    (h1 : ∀ v w : ℝ≥0, v < w → ∃ a ∈ Ioo v w, ∃ b, R a b) (h2 : ∀ v w : ℝ≥0, v < w → ∃ b ∈ Ioo v w, ∃ a, R a b) :
    ∃ t : ℝ≥0 ≃o ℝ≥0, ∀ a b, R a b → t a = b := by
  -- one direction, for a general relation
  have key : ∀ {R : ℝ≥0 → ℝ≥0 → Prop}, (∀ a b a' b', R a b → R a' b' → (a < a' ↔ b < b')) →
      (∀ v w : ℝ≥0, v < w → ∃ a ∈ Ioo v w, ∃ b, R a b) → (∀ v w : ℝ≥0, v < w → ∃ b ∈ Ioo v w, ∃ a, R a b) →
      ∃ f : ℝ≥0 → ℝ≥0, StrictMono f ∧ ∀ a b, R a b → f a = b := by
    intro R hR h1 h2
    let S : ℝ≥0 → Set ℝ≥0 := fun v => insert 0 {b | ∃ a < v, R a b}
    have hb : ∀ v, BddAbove (S v) := fun v => by
      obtain ⟨a, ha, b, hab⟩ := h1 v (v + 1) (lt_add_one v)
      refine ⟨b, ?_⟩
      rintro _ (rfl | ⟨a', ha', h⟩)
      · exact zero_le
      · exact ((hR _ _ _ _ h hab).1 (ha'.trans ha.1)).le
    have hn : ∀ v, (S v).Nonempty := fun v => ⟨0, mem_insert _ _⟩
    have hle : ∀ {a b v}, R a b → a < v → b ≤ sSup (S v) := fun h h' => le_csSup (hb _) (.inr ⟨_, h', h⟩)
    have hge : ∀ {a b v}, R a b → v ≤ a → sSup (S v) ≤ b := fun {a b v} h h' => csSup_le (hn _) (by
      rintro _ (rfl | ⟨a', ha', h3⟩)
      · exact zero_le
      · exact ((hR _ _ _ _ h3 h).1 (ha'.trans_le h')).le)
    refine ⟨fun v => sSup (S v), fun v w hvw => ?_, fun a b h => le_antisymm (hge h le_rfl) ?_⟩
    · obtain ⟨a, ha, b, hab⟩ := h1 v w hvw
      obtain ⟨a', ha', b', hab'⟩ := h1 a w ha.2
      exact ((hge hab ha.1.le).trans_lt ((hR _ _ _ _ hab hab').1 ha'.1)).trans_le (hle hab' ha'.2)
    · refine le_of_forall_lt fun q hq => ?_
      obtain ⟨b', hb', a', h'⟩ := h2 q b hq
      exact hb'.1.trans_le (hle h' ((hR _ _ _ _ h' h).2 hb'.2))
  obtain ⟨f, f1, f2⟩ := key hR h1 h2
  obtain ⟨g, g1, g2⟩ := key (R := fun a b => R b a) (fun a b a' b' h h' => (hR _ _ _ _ h h').symm) h2 h1
  have hgf : ∀ v, f (g v) = v := fun v => by
    rcases lt_trichotomy (f (g v)) v with h | h | h
    · obtain ⟨b, hb, a, hab⟩ := h2 _ _ h
      have h3 : a < g v := by rw [← g2 _ _ hab]; exact g1 hb.2
      have h4 := f1 h3
      rw [f2 _ _ hab] at h4
      exact absurd h4 (lt_asymm hb.1)
    · exact h
    · obtain ⟨b, hb, a, hab⟩ := h2 _ _ h
      have h3 : g v < a := by rw [← g2 _ _ hab]; exact g1 hb.1
      have h4 := f1 h3
      rw [f2 _ _ hab] at h4
      exact absurd h4 (lt_asymm hb.2)
  exact ⟨f1.orderIsoOfSurjective f fun v => ⟨g v, hgf v⟩, fun a b h => f2 a b h⟩

end MoT.S29N1
