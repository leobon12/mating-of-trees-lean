import MoT.S27ISC

/-!
# S27IS, part E: a realization between two forested wedges keeps everything (deterministic)

`Mt.onto`: exactly the points of the closed chain go to points of the closed chain. `wedge_keeps`: records, background and forests.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27IS

open MoT.For MoT.Lev MoT.S27F6 MoT.S27OC

variable {γ : ℝ} {r r' : RawChain HField} {F F' : Forests γ} {Φ : Gl γ r F ≃ₜ Gl γ r' F'} {e : Ix γ r F ≃ Ix γ r' F'}

theorem Mt.onto (H : Good γ r) (H' : Good γ r') (hFF : F = F')
    (hK : ∀ s (G : Forest γ s), F s = some G → ∀ p ∈ filled G, Goes Φ (att γ r s p) (att γ r' s p)) (x : Gl γ r F) :
    x.1.2.2 = flat ↔ (Φ x).1.2.2 = flat := by
  constructor
  · intro hx
    rcases (mem_pts H').1 (Φ x).2 with ⟨c, -, hc⟩ | ⟨s, G, hG, p, hp, hc⟩
    · rw [hc]; rfl
    · obtain ⟨m, hm⟩ := hK s G (hFF ▸ hG) p hp
      have h1 : x = ⟨_, m⟩ := Φ.injective (Subtype.ext (hc.trans hm.symm))
      have h2 : p.2.2 = flat := (congrArg (fun y : Gl γ r F => y.1.2.2) h1).symm.trans hx
      exact (congrArg (fun y : Pos => y.2.2) hc).trans h2
  · intro hx
    rcases (mem_pts H).1 x.2 with ⟨c, -, hc⟩ | ⟨s, G, hG, p, hp, hc⟩
    · rw [hc]; rfl
    · obtain ⟨m, hm⟩ := hK s G hG p hp
      have h1 : x = ⟨_, m⟩ := Subtype.ext hc
      have h2 : p.2.2 = flat := (congrArg (fun y : Pos => y.2.2) ((congrArg (fun y => (Φ y).1) h1).trans hm)).symm.trans hx
      exact (congrArg (fun y : Pos => y.2.2) hc).trans h2

theorem Mt.all (hM : Mt Φ e) (H : Good γ r) (H' : Good γ r')
    (hR : ∀ s G, F s = some G → Rooted γ r s G) (hR' : ∀ s G, F' s = some G → Rooted γ r' s G) (hT : ∀ s G, F s = some G → Typical G)
    (hT' : ∀ s G, F' s = some G → Typical G) :
    F = F' ∧ KeepsBackground Φ e ∧ ∀ s G G', F s = some G → F' s = some G' → KeepsForest Φ e G G' := by
  have hF : Regs F := fun s G hG => (hR s G hG).reg
  have hF' : Regs F' := fun s G hG => (hR' s G hG).reg
  have hK := fun s G G' hG hG' => Mt.keeps (s := s) hM H H' hF hF' hR hR' (G := G) hG (G' := G') hG' (hT s G hG) (hT' s G' hG')
  have hFF : F = F' := by
    funext s
    cases h1 : F s with
    | some G =>
      obtain ⟨G', h2⟩ := Mt.sides hM H H' hF hF' hR h1
      rw [h2, (hK s G G' h1 h2).1.record]
    | none =>
      cases h2 : F' s with
      | none => rfl
      | some G' =>
        obtain ⟨G, h3⟩ := Mt.sides hM.symm H' H hF' hF hR' h2
        rw [h1] at h3; cases h3
  have hO := Mt.onto (Φ := Φ) H H' hFF fun s G hG p hp => (hK s G G hG (hFF ▸ hG)).2 p hp
  refine ⟨hFF, ⟨fun x => (back_iff H x.2).trans ((hO x).trans (back_iff H' (Φ x).2).symm), Mt.beads hM H H' hF hF', fun i j i' j' hi hj => ?_,
    fun t y hy => Mt.bank hM H H' hF hF' t hy⟩, fun s G G' hG hG' => (hK s G G' hG hG').1⟩
  exact ⟨hM.order_le H H' hF hF' hi hj, hM.symm.order_le H' H hF' hF (e.symm_apply_eq.2 hi.symm) (e.symm_apply_eq.2 hj.symm)⟩

/-- **A realization between two forested wedges**, one or both banks forested, keeps everything. -/
theorem wedge_keeps {Φ : pts γ r F ≃ₜ pts γ r' F'} {e : Name γ r F ≃ Name γ r' F'} (H : Good γ r) (H' : Good γ r')
    (hR : ∀ s G, F s = some G → Rooted γ r s G) (hR' : ∀ s G, F' s = some G → Rooted γ r' s G) (hT : ∀ s G, F s = some G → Typical G)
    (hT' : ∀ s G, F' s = some G → Typical G) (h : Realizes γ (glued γ r F) (glued γ r' F') Φ e) :
    plainBeads γ r = plainBeads γ r' ∧ F = F' ∧ KeepsBackground Φ e ∧ ∀ s G G', F s = some G → F' s = some G' → KeepsForest Φ e G G' := by
  have hM : Mt (F := F) (F' := F') Φ e := ⟨h.mark, h.chart⟩
  exact ⟨hM.chain H H' (fun s G hG => (hR s G hG).reg) fun s G hG => (hR' s G hG).reg, Mt.all hM H H' hR hR' hT hT'⟩

end MoT.S27IS
