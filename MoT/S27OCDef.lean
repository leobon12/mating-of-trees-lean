import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.S53Dual
import MoT.S27OCI
import MoT.S27OCJ

/-! # Definitions and lemmas for `S27OC` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27OC

open MoT.For MoT.Lev MoT.S27F6

variable {γ : ℝ} {s : Side}

theorem beads_bare (γ : ℝ) : plainBeads γ bare = default := rfl

/-- The chain and the forests are determined by the surface, on good samples. -/
theorem record_of_same {x x' : Chain (Bead γ)} {F F' : Forests γ}
    (hx : ∀ s G, F s = some G → ∃ r, plainBeads γ r = x ∧ Good γ r ∧ Rooted γ r s G) (hF : ∃ s G, F s = some G)
    (hx' : ∀ s G, F' s = some G → ∃ r, plainBeads γ r = x' ∧ Good γ r ∧ Rooted γ r s G) (hF' : ∃ s G, F' s = some G)
    (h : SameRec γ (x, F) (x', F')) :
    x = x' ∧ ∀ s (G G' : Forest γ s), F s = some G → F' s = some G' → SameRec γ (default, only s G) (default, only s G') := by
  obtain ⟨r, r', hr, hr', h⟩ := h
  have hr : plainBeads γ r = x := hr
  have hr' : plainBeads γ r' = x' := hr'
  have key : ∀ {x : Chain (Bead γ)} {F : Forests γ} {r : RawChain HField}, (∀ s G, F s = some G → ∃ r, plainBeads γ r = x ∧ Good γ r ∧ Rooted γ r s G) →
      plainBeads γ r = x → ∀ s G, F s = some G → Good γ r ∧ Rooted γ r s G := fun hx hr s G hG => by
    obtain ⟨r₁, h1, h2, h3⟩ := hx s G hG
    exact ⟨h2.same (h1.trans hr.symm), h3.same h2 (h1.trans hr.symm)⟩
  obtain ⟨t, T, hT⟩ := hF
  obtain ⟨t', T', hT'⟩ := hF'
  obtain ⟨h1, h2⟩ := same_of_glued (key hx hr t T hT).1 (key hx' hr' t' T' hT').1 (fun s G hG => (key hx hr s G hG).2)
    (fun s G hG => (key hx' hr' s G hG).2) h
  exact ⟨hr.symm.trans (h1.trans hr'), fun s G G' hG hG' => ⟨bare, bare, beads_bare γ, beads_bare γ, h2 s G G' hG hG'⟩⟩

theorem of_only {p : (t : Side) → Forest γ t → Prop} {G : Forest γ s} (h : p s G) : ∀ t G', only s G t = some G' → p t G' := by
  intro t G' hG'
  by_cases ht : t = s
  · subst ht
    rw [only_self] at hG'
    obtain rfl := Option.some.inj hG'
    exact h
  · simp [only, noForest, Function.update_of_ne ht] at hG'

end MoT.S27OC
