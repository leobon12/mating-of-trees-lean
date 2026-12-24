import MoT.S27OCH

/-!
# Piece 27.O2, part I: the deterministic theorem

`Mt.forest`: the isomorphism, restricted to the filled forest of side `s`, is an isomorphism of the bare forests. `same_of_glued`: two chains with forests
with the same glued surface have the same chain of beads, and on each side the same bare forested line as a surface.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27OC

open MoT.For MoT.Lev MoT.S27F6 MoT.S29N3B

variable {γ : ℝ} {s t : Side} {r r' : RawChain HField} {F F' : Forests γ}

theorem only_self (s : Side) (G : Forest γ s) : only s G s = some G := by simp [only]

theorem only_ix {G : Forest γ s} (q : {q : Side × ℝ≥0 // q.2 ∈ (only s G q.1).elim ∅ fun G => jumps G.path}) : q.1.1 = s ∧ q.1.2 ∈ jumps G.path := by
  obtain ⟨⟨s', v⟩, hq⟩ := q
  by_cases h : s' = s
  · subst h; rw [only_self] at hq; exact ⟨rfl, hq⟩
  · simp [only, noForest, Function.update_of_ne h] at hq

/-- The names of the disks of one forest. -/
def nm {G : Forest γ s} (hG : F s = some G) : Ix γ bare (only s G) → Ix γ r F
  | .inl i => absurd i.2 (by simp [bare])
  | .inr q => .inr ⟨q.1, by
      obtain ⟨h1, h2⟩ := only_ix q
      obtain ⟨⟨s', v⟩, hq⟩ := q
      obtain rfl : s' = s := h1
      show v ∈ (F s').elim ∅ _
      rw [hG]; exact h2⟩

theorem nm_inj {G : Forest γ s} (hG : F s = some G) : Function.Injective (nm (r := r) hG) := by
  rintro (i | q) (j | q') h
  · exact absurd i.2 (by simp [bare])
  · exact absurd i.2 (by simp [bare])
  · exact absurd j.2 (by simp [bare])
  · have h1 := congrArg Subtype.val (Sum.inr.inj h)
    exact congrArg Sum.inr (Subtype.ext h1)

theorem nm_range {G : Forest γ s} (hG : F s = some G) (k : Ix γ r F) : k ∈ range (nm hG) ↔ ∃ q, k = .inr q ∧ q.1.1 = s := by
  constructor
  · rintro ⟨i | q, rfl⟩
    · exact absurd i.2 (by simp [bare])
    · exact ⟨_, rfl, (only_ix q).1⟩
  · rintro ⟨⟨⟨s', v⟩, hq⟩, rfl, hs⟩
    obtain rfl : s' = s := hs
    refine ⟨.inr ⟨(s', v), ?_⟩, rfl⟩
    show v ∈ (only s' G s').elim ∅ _
    rw [only_self]
    have : v ∈ (F s').elim ∅ fun G => jumps G.path := hq
    rw [hG] at this; exact this

theorem nm_fld {G : Forest γ s} (hG : F s = some G) (k : Ix γ bare (only s G)) : fld γ bare (only s G) k = fld γ r F (nm hG k) := by
  rcases k with i | ⟨⟨s', v⟩, hq⟩
  · exact absurd i.2 (by simp [bare])
  obtain rfl : s' = s := (only_ix (G := G) ⟨(s', v), hq⟩).1
  show (only s' G s').elim 0 _ = (F s').elim 0 _
  rw [only_self, hG]

/-- The filled forest in the glued space. -/
def emb (H : Good γ r) {G : Forest γ s} (hG : F s = some G) : Gl γ bare (only s G) → Gl γ r F := inj H hG

theorem nm_cht (H : Good γ r) {G : Forest γ s} (hG : F s = some G) (k : Ix γ bare (only s G)) {z : ℂ} (hz : z ∈ points hWin) :
    emb H hG (cht γ bare (only s G) k z) = cht γ r F (nm hG k) z := by
  rcases k with i | ⟨⟨s', v⟩, hq⟩
  · exact absurd i.2 (by simp [bare])
  obtain rfl : s' = s := (only_ix (G := G) ⟨(s', v), hq⟩).1
  refine Subtype.ext ?_
  have h1 := chart_disk (r := bare) (F := only s' G) ⟨(s', v), hq⟩ (only_self s' G) hz
  have h2 := (nm (r := r) hG (.inr ⟨(s', v), hq⟩))
  refine (congrArg (att γ r s') h1).trans ((att_disk H G v _).symm.trans ?_)
  exact (chart_disk (r := r) (F := F) ⟨(s', v), _⟩ hG hz).symm

section Match

variable {Φ : Gl γ r F ≃ₜ Gl γ r' F'} {e : Ix γ r F ≃ Ix γ r' F'}

theorem Mt.nm_to (h : Mt Φ e) (H : Good γ r) (H' : Good γ r') (hF : Regs F) (hF' : Regs F') (hR : ∀ s G, F s = some G → Rooted γ r s G)
    {G : Forest γ s} (hG : F s = some G) {G' : Forest γ s} (hG' : F' s = some G') {k : Ix γ r F} (hk : k ∈ range (nm hG)) : e k ∈ range (nm hG') := by
  obtain ⟨q, rfl, hq⟩ := (nm_range hG k).1 hk
  obtain ⟨q', hq'⟩ := h.disk_ix H H' hF hF' q
  exact (nm_range hG' _).2 ⟨q', hq', (h.side H H' hF hF' hR hq').trans hq⟩

theorem Mt.open_to (h : Mt Φ e) (H : Good γ r) (H' : Good γ r') (hF : Regs F) (hF' : Regs F') (hR : ∀ s G, F s = some G → Rooted γ r s G)
    {G : Forest γ s} (hG : F s = some G) {G' : Forest γ s} (hG' : F' s = some G') {x : Gl γ r F} (hx : x ∈ open_ γ r F G) : Φ x ∈ open_ γ r' F' G' := by
  obtain ⟨v, hv, z, hz, hx⟩ := hx
  have hq : v ∈ (F s).elim ∅ fun G => jumps G.path := by rw [hG]; exact hv
  obtain ⟨⟨⟨s', v'⟩, hv'⟩, hq'⟩ := h.disk_ix H H' hF hF' ⟨(s, v), hq⟩
  obtain rfl : s' = s := h.side H H' hF hF' hR hq'
  obtain ⟨ψ, h1, -, h3⟩ := h.chart (.inr ⟨(s', v), hq⟩)
  have h4 : x = cht γ r F (.inr ⟨(s', v), hq⟩) z := Subtype.ext (hx.trans ((att_disk H G v _).symm.trans (chart_disk (F := F) ⟨(s', v), hq⟩ hG hz).symm))
  have h5 : v' ∈ jumps G'.path := by
    have h6 : v' ∈ (F' s').elim ∅ fun G => jumps G.path := hv'
    rw [hG'] at h6; exact h6
  refine ⟨v', h5, ψ z, h1.2.mapsTo hz, ?_⟩
  rw [h4, h3 z hz, hq']
  exact (chart_disk (F := F') ⟨(s', v'), hv'⟩ hG' (h1.2.mapsTo hz)).trans (att_disk H' G' v' _)

theorem Mt.emb_to (h : Mt Φ e) (H : Good γ r) (H' : Good γ r') (hF : Regs F) (hF' : Regs F') (hR : ∀ s G, F s = some G → Rooted γ r s G)
    (hR' : ∀ s G, F' s = some G → Rooted γ r' s G)
    {G : Forest γ s} (hG : F s = some G) {G' : Forest γ s} (hG' : F' s = some G') {x : Gl γ r F} (hx : x ∈ range (emb H hG)) : Φ x ∈ range (emb H' hG') := by
  have h1 : x ∈ closure (open_ γ r F G) := (inj_range H hG (hR s G hG)).subset hx
  exact (inj_range H' hG' (hR' s G' hG')).superset (map_mem_closure Φ.continuous h1 fun y hy => h.open_to H H' hF hF' hR hG hG' hy)

/-- **The isomorphism, restricted to one forest.** -/
theorem Mt.forest (h : Mt Φ e) (H : Good γ r) (H' : Good γ r') (hF : Regs F) (hF' : Regs F') (hR : ∀ s G, F s = some G → Rooted γ r s G)
    (hR' : ∀ s G, F' s = some G → Rooted γ r' s G) {G : Forest γ s} (hG : F s = some G) {G' : Forest γ s} (hG' : F' s = some G') :
    SameBeaded γ (glued γ bare (only s G)) (glued γ bare (only s G')) := by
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
  refine ⟨Ψ, E, i2.injective ?_, fun (k : Ix γ bare (only s G)) => ?_⟩
  · exact (hΨ _).trans ((congrArg Φ (hO H hG)).trans (h.mark.trans (hO H' hG').symm))
  · obtain ⟨ψ, h1, h2, h3⟩ := h.chart (nm hG k)
    refine ⟨ψ, h1, ?_, fun z hz => i2.injective ?_⟩
    · show fld γ bare (only s G) k = chg γ hWin ψ (fld γ bare (only s G') (E k))
      rw [nm_fld (r := r) hG, nm_fld (r := r') hG', hE]; exact h2
    · show emb H' hG' (Ψ (cht γ bare (only s G) k z)) = emb H' hG' (cht γ bare (only s G') (E k) (ψ z))
      rw [hΨ, nm_cht H hG k hz, nm_cht H' hG' _ (h1.2.mapsTo hz), hE]; exact h3 z hz

end Match

/-- **The deterministic theorem.** -/
theorem same_of_glued (H : Good γ r) (H' : Good γ r') (hR : ∀ s G, F s = some G → Rooted γ r s G) (hR' : ∀ s G, F' s = some G → Rooted γ r' s G)
    (h : SameBeaded γ (glued γ r F) (glued γ r' F')) :
    plainBeads γ r = plainBeads γ r' ∧ ∀ s (G G' : Forest γ s), F s = some G → F' s = some G' →
      SameBeaded γ (glued γ bare (only s G)) (glued γ bare (only s G')) := by
  obtain ⟨Φ, e, hm, hc⟩ := h
  have hM : Mt (F := F) (F' := F') Φ e := ⟨hm, hc⟩
  have hF : Regs F := fun s G hG => (hR s G hG).reg
  have hF' : Regs F' := fun s G hG => (hR' s G hG).reg
  exact ⟨hM.chain H H' hF hF', fun s G G' hG hG' => hM.forest H H' hF hF' hR hR' hG hG'⟩

end MoT.S27OC
