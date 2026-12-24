import MoT.S27ISA
import MoT.S27OBB
import MoT.S27OCI

/-!
# S27IS, part B: realizations between forested wedges (deterministic)

`keeps_of`: from the points of the filled forest to the list of the text. `Mt.forest_rel`: the restriction of a realization to one forest, with its relation
to the realization (the argument of `S27OC.Mt.forest`). `Mt.keeps`: a forest on a bank. `Mt.sides`: which banks are forested.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27IS

open MoT.For MoT.Lev MoT.S27F6 MoT.S27OC

variable {γ : ℝ} {s : Side} {r r' : RawChain HField} {F F' : Forests γ}

theorem mem_clos {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure (pt '' {z : ℂ | 0 < z.im}) := by
  rw [closure_half]; exact Or.inr ⟨z, hz, rfl⟩

theorem keeps_of {Φ : pts γ r F ≃ₜ pts γ r' F'} {e : Name γ r F ≃ Name γ r' F'} {G : Forest γ s} (H : Reg G) {a a' : Pos → Pos}
    (hc : ∀ t, contourPt γ r G t = a (contourPt γ bare G t)) (hd : ∀ v w, diskPt γ r G v w = a (diskPt γ bare G v w))
    (hc' : ∀ t, contourPt γ r' G t = a' (contourPt γ bare G t)) (hd' : ∀ v w, diskPt γ r' G v w = a' (diskPt γ bare G v w))
    (h : ∀ p ∈ filled G, Goes Φ (a p) (a' p)) (hn : ∀ v ∈ jumps G.path, ∃ h h', e (.inr ⟨(s, v), h⟩) = .inr ⟨(s, v), h'⟩) :
    KeepsForest Φ e G G := by
  have h1 : ∀ t, Goes Φ (contourPt γ r G t) (contourPt γ r' G t) := fun t => by
    rw [hc, hc']; exact h _ (S27OA.contour_sub H t)
  have h2 : ∀ v ∈ jumps G.path, ∀ w ∈ closure (pt '' {z : ℂ | 0 < z.im}), Goes Φ (diskPt γ r G v w) (diskPt γ r' G v w) := fun v hv w hw => by
    rw [hd, hd']; exact h _ (S27OA.disk_sub H hv (mem_image_of_mem _ hw))
  refine ⟨rfl, fun y _ => h1 _, hn, fun v hv z hz => h2 v hv _ (mem_clos hz), fun v hv => h2 v hv _ S27OB.pole_mem, fun v hv u hu => h2 v hv _ ?_, h1⟩
  refine line_mem_closure ?_
  rw [← (H.disk v hv).bp_image, bdryPt_eq]
  exact mem_image_of_mem _ hu

/-- A realization between two typical forested lines keeps everything. -/
theorem line_keeps {G G' : Forest γ s} (T : Typical G) (T' : Typical G') {Φ : pts γ bare (only s G) ≃ₜ pts γ bare (only s G')}
    {e : Name γ bare (only s G) ≃ Name γ bare (only s G')} (h : Realizes γ (glued γ bare (only s G)) (glued γ bare (only s G')) Φ e) :
    KeepsForest Φ e G G' := by
  obtain ⟨rfl, h1, h2⟩ := rigid T T' h
  exact keeps_of (a := id) (a' := id) T.reg (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun p hp => ⟨hp, h1 ⟨p, hp⟩⟩) h2

section Match

variable {Φ : Gl γ r F ≃ₜ Gl γ r' F'} {e : Ix γ r F ≃ Ix γ r' F'}

/-- The isomorphism, restricted to one forest. -/
theorem Mt.forest_rel (h : Mt Φ e) (H : Good γ r) (H' : Good γ r') (hF : Regs F) (hF' : Regs F') (hR : ∀ s G, F s = some G → Rooted γ r s G)
    (hR' : ∀ s G, F' s = some G → Rooted γ r' s G) {G : Forest γ s} (hG : F s = some G) {G' : Forest γ s} (hG' : F' s = some G') :
    ∃ (Ψ : Gl γ bare (only s G) ≃ₜ Gl γ bare (only s G')) (E : Ix γ bare (only s G) ≃ Ix γ bare (only s G')),
      Realizes γ (glued γ bare (only s G)) (glued γ bare (only s G')) Ψ E ∧ (∀ x, emb H' hG' (Ψ x) = Φ (emb H hG x)) ∧
      ∀ k, nm hG' (E k) = e (nm hG k) := by
  have i1 : IsEmbedding (emb H hG) := inj_embedding H hG (hR s G hG)
  have i2 : IsEmbedding (emb H' hG') := inj_embedding H' hG' (hR' s G' hG')
  have k1 : ∀ x, x ∈ range (emb H hG) ↔ Φ x ∈ range (emb H' hG') := fun x => ⟨h.emb_to H H' hF hF' hR hR' hG hG', fun hx => by
    have := h.symm.emb_to H' H hF' hF hR' hR hG' hG hx
    rwa [Φ.symm_apply_apply] at this⟩
  have k2 : ∀ k, k ∈ range (nm hG) ↔ e k ∈ range (nm hG') := fun k => ⟨h.nm_to H H' hF hF' hR hG hG', fun hk => by
    have := h.symm.nm_to H' H hF' hF hR' hG' hG hk
    rwa [e.symm_apply_apply] at this⟩
  let Ψ : Gl γ bare (only s G) ≃ₜ Gl γ bare (only s G') := i1.toHomeomorph.trans ((Φ.subtype k1).trans i2.toHomeomorph.symm)
  let E : Ix γ bare (only s G) ≃ Ix γ bare (only s G') :=
    (Equiv.ofInjective _ (nm_inj (r := r) hG)).trans ((e.subtypeEquiv k2).trans (Equiv.ofInjective _ (nm_inj (r := r') hG')).symm)
  have hΨ : ∀ x, emb H' hG' (Ψ x) = Φ (emb H hG x) := fun x =>
    congrArg Subtype.val (i2.toHomeomorph.apply_symm_apply ((Φ.subtype k1) (i1.toHomeomorph x)))
  have hE : ∀ k, nm hG' (E k) = e (nm hG k) := fun k =>
    congrArg Subtype.val ((Equiv.ofInjective _ (nm_inj (r := r') hG')).apply_symm_apply ((e.subtypeEquiv k2) (Equiv.ofInjective _ (nm_inj (r := r) hG) k)))
  have hO : ∀ {r : RawChain HField} {F : Forests γ} (H : Good γ r) {G : Forest γ s} (hG : F s = some G), emb H hG (org γ bare (only s G)) = org γ r F :=
    fun {r F} H {G} hG => Subtype.ext (by
      show ((0 : ℝ), bankVec γ r s.opp 0, flat) = origin
      rw [vec_start]; rfl)
  refine ⟨Ψ, E, ⟨i2.injective ?_, fun (k : Ix γ bare (only s G)) => ?_⟩, hΨ, hE⟩
  · exact (hΨ _).trans ((congrArg Φ (hO H hG)).trans (h.mark.trans (hO H' hG').symm))
  · obtain ⟨ψ, h1, h2, h3⟩ := h.chart (nm hG k)
    refine ⟨ψ, h1, ?_, fun z hz => i2.injective ?_⟩
    · show fld γ bare (only s G) k = chg γ hWin ψ (fld γ bare (only s G') (E k))
      rw [nm_fld (r := r) hG, nm_fld (r := r') hG', hE]; exact h2
    · show emb H' hG' (Ψ (cht γ bare (only s G) k z)) = emb H' hG' (cht γ bare (only s G') (E k) (ψ z))
      rw [hΨ, nm_cht H hG k hz, nm_cht H' hG' _ (h1.2.mapsTo hz), hE]; exact h3 z hz

/-- **A forest on a bank.** -/
theorem Mt.keeps (h : Mt Φ e) (H : Good γ r) (H' : Good γ r') (hF : Regs F) (hF' : Regs F') (hR : ∀ s G, F s = some G → Rooted γ r s G)
    (hR' : ∀ s G, F' s = some G → Rooted γ r' s G) {G : Forest γ s} (hG : F s = some G) {G' : Forest γ s} (hG' : F' s = some G')
    (T : Typical G) (T' : Typical G') : KeepsForest Φ e G G' ∧ ∀ p ∈ filled G, Goes Φ (att γ r s p) (att γ r' s p) := by
  obtain ⟨Ψ, E, h1, h2, h3⟩ := Mt.forest_rel h H H' hF hF' hR hR' hG hG'
  obtain ⟨rfl, k1, k2⟩ := rigid T T' h1
  have k3 : ∀ p ∈ filled G, Goes Φ (att γ r s p) (att γ r' s p) := fun p hp => by
    refine ⟨(emb H hG ⟨p, hp⟩).2, ?_⟩
    refine (congrArg Subtype.val (h2 ⟨p, hp⟩)).symm.trans ?_
    show att γ r' s (Ψ ⟨p, hp⟩).1 = _
    exact congrArg (att γ r' s) (k1 ⟨p, hp⟩)
  refine ⟨keeps_of T.reg (att_contour H G) (att_disk H G) (att_contour H' G) (att_disk H' G) k3 fun v hv => ?_, k3⟩
  obtain ⟨a, a', b⟩ := k2 v hv
  have b1 := h3 (.inr ⟨(s, v), a⟩)
  have b2 := (congrArg (nm (r := r') hG') b).symm.trans b1
  exact ⟨_, _, b2.symm⟩

/-- **The same banks are forested.** -/
theorem Mt.sides (h : Mt Φ e) (H : Good γ r) (H' : Good γ r') (hF : Regs F) (hF' : Regs F') (hR : ∀ s G, F s = some G → Rooted γ r s G)
    {G : Forest γ s} (hG : F s = some G) : ∃ G', F' s = some G' := by
  obtain ⟨v, hv, -⟩ := (hR s G hG).dense 0 1 one_pos
  obtain ⟨q', hq'⟩ := h.disk_ix H H' hF hF' ⟨(s, v), by rw [hG]; exact hv⟩
  have h1 := h.side H H' hF hF' hR hq'
  obtain ⟨G', hG', -⟩ := jump_of q'
  obtain ⟨⟨s', v'⟩, hv'⟩ := q'
  obtain rfl : s' = s := h1
  exact ⟨G', hG'⟩

end Match

end MoT.S27IS
