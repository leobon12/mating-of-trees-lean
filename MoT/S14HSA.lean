import MoT.S14HSDef
import MoT.S27OCD

/-!
# The glued space as a quotient, part A: the background, the forests and the banks are properly embedded (deterministic)

`Base γ r F`: what is used of the background; `base_good` (a proper chain of beads) and `base_bare` (the bare line, with a forest).
`forest_proper`, `ray_proper`, `back_closed`: the pieces and the banks are properly mapped.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S14HS

open MoT.For MoT.S27OC MoT.S27F6

variable {γ : ℝ} {r : RawChain HField} {F F' : Forests γ} {s t : Side} {x : Pos}

/-- A point of a forest after the gluing. -/
def att (γ : ℝ) (r : RawChain HField) (s : Side) (p : Pos) : Pos := ((onBank γ r s.opp p.1).1, (onBank γ r s.opp p.1).2, p.2.2)

structure Base (γ : ℝ) (r : RawChain HField) (F : Forests γ) : Prop where
  cont : ∀ t, Continuous (onBank γ r t)
  inj : ∀ t, InjOn (onBank γ r t) (Ici 0)
  bound : ∀ x ∈ pts γ r F, ∀ t, ∃ U ∈ 𝓝 ((x.1, x.2.1) : ℝ × (ℕ → Sph)), ∃ Y : ℝ, ∀ y, onBank γ r t y ∈ U → y ≤ Y
  cover : ∀ x, x ∈ pts γ r F ↔ x ∈ backSpace γ r ∨ ∃ s G, F s = some G ∧ ∃ p ∈ filled G, x = att γ r s p

theorem pts_mono (h : ∀ s G, F s = some G → F' s = some G) : pts γ r F ⊆ pts γ r F' := by
  rintro x (rfl | ((h1 | h1) | ⟨s, G, t, hG, rfl⟩) | ⟨s, G, v, z, hG, hv, hz, rfl⟩)
  · exact .inl rfl
  · exact .inr (.inl (.inl (.inl h1)))
  · exact .inr (.inl (.inl (.inr h1)))
  · exact .inr (.inl (.inr ⟨s, G, t, h s G hG, rfl⟩))
  · exact .inr (.inr ⟨s, G, v, z, h s G hG, hv, hz, rfl⟩)

theorem no_sub : pts γ r (noForest γ) ⊆ pts γ r F := pts_mono fun s G h => by simp [noForest] at h

theorem back_iff (H : Good γ r) : x ∈ backSpace γ r ↔ ∃ c ∈ Ch r, x = back c := by
  constructor
  · rintro (h | ⟨t, y, -, rfl⟩)
    · rcases (mem_pts H).1 h with h | ⟨s, G, h, -⟩
      · exact h
      · simp [noForest] at h
    · exact ⟨_, vec_mem H t y, by unfold bankPt; rw [onBank_eq H]; rfl⟩
  · intro h
    exact .inl ((mem_pts H).2 (.inl h))

theorem base_good (H : Good γ r) : Base γ r F where
  cont t := by
    rw [show onBank γ r t = fun y => (0, bankVec γ r t y) from funext (onBank_eq H t)]
    exact continuous_const.prodMk (vec_continuous H t)
  inj t y hy y' hy' h := by
    rw [onBank_eq H, onBank_eq H] at h
    exact vec_inj H t hy hy' (congrArg Prod.snd h)
  bound x hx t := by
    obtain ⟨i, hi, hne⟩ := (pts_vec H hx).2.2.2
    obtain ⟨V, W, hV, hW, hxV, hW0, hd⟩ := t2_separation hne
    obtain ⟨Y, hY⟩ := eventually_atTop.1 ((vec_end H hi t).eventually (hW.mem_nhds hW0))
    have hc : Continuous fun q : ℝ × (ℕ → Sph) => q.2 i := (continuous_apply i).comp continuous_snd
    refine ⟨_, (hV.preimage hc).mem_nhds hxV, Y, fun y hy => ?_⟩
    rw [onBank_eq H] at hy
    by_contra h
    exact disjoint_left.1 hd hy (hY y (not_le.1 h).le)
  cover x := by
    rw [back_iff H, mem_pts H]
    have e : ∀ s p, att γ r s p = S27OC.att γ r s p := fun s p => by unfold att; rw [onBank_eq H]; rfl
    simp only [e]

theorem att_bare {G : Forest γ s} (hG : Reg G) {p : Pos} (hp : p ∈ filled G) : att γ bare s p = p := by
  obtain ⟨-, h, -⟩ := filled_coord hG hp
  unfold att; rw [bank_bare]
  exact Prod.ext rfl (Prod.ext h.symm rfl)

theorem filled_sub {G : Forest γ s} (hG : F s = some G) : filled G ⊆ pts γ bare F := pts_mono fun e G' h => by
  by_cases he : e = s
  · subst he
    have : G = G' := by simpa [only] using h
    exact this ▸ hG
  · simp [only, noForest, Function.update_of_ne he] at h

theorem base_bare (hF : Regs F) (hne : ∃ s G, F s = some G) : Base γ bare F where
  cont t := by
    rw [show onBank γ bare t = fun y => (y, fun _ => pt 0) from funext fun y => bank_bare y t]
    exact continuous_id.prodMk continuous_const
  inj t y _ y' _ h := by
    rw [bank_bare, bank_bare] at h
    exact congrArg Prod.fst h
  bound x _ t := by
    refine ⟨_, (isOpen_Iio.preimage continuous_fst).mem_nhds (show x.1 < x.1 + 1 from lt_add_one _), x.1 + 1, fun y hy => ?_⟩
    rw [bank_bare] at hy
    exact le_of_lt hy
  cover x := by
    constructor
    · rintro (rfl | ((⟨i, z, hi, -⟩ | ⟨S, hS, -⟩) | ⟨s, G, t, hG, rfl⟩) | ⟨s, G, v, z, hG, hv, hz, rfl⟩)
      · exact .inl (.inl (.inl rfl))
      · exact absurd hi (by simp [bare])
      · obtain ⟨i, hi, -⟩ := hS.2
        exact absurd hi (by simp [bare])
      · exact .inr ⟨s, G, hG, _, S31B4.contour_filled G t, (att_bare (hF s G hG) (S31B4.contour_filled G t)).symm⟩
      · exact .inr ⟨s, G, hG, _, open_mem hv hz, (att_bare (hF s G hG) (open_mem hv hz)).symm⟩
    · rintro ((h | ⟨t, y, hy, rfl⟩) | ⟨s, G, hG, p, hp, rfl⟩)
      · exact no_sub h
      · obtain ⟨s, G, hG⟩ := hne
        have h := filled_sub hG (line_mem (hF s G hG) hy)
        unfold bankPt; rw [bank_bare]; exact h
      · rw [att_bare (hF s G hG) hp]; exact filled_sub hG hp

theorem back_flat (h : x ∈ backSpace γ r) : x.2.2 = flat := by
  rcases h with (rfl | ((⟨i, z, hi, -, rfl⟩ | ⟨S, hS, rfl⟩) | ⟨s, G, t, hG, -⟩) | ⟨s, G, v, z, hG, -⟩) | ⟨t, y, -, rfl⟩
  · rfl
  · rfl
  · rfl
  · simp [noForest] at hG
  · simp [noForest] at hG
  · rfl

theorem forest_eq {G : Forest γ s} (hG : F s = some G) : forestSpace (F s) = filled G := by rw [hG]; rfl

theorem forest_mem {p : Pos} (h : p ∈ forestSpace (F s)) : ∃ G, F s = some G ∧ p ∈ filled G := by
  cases hG : F s with
  | none => rw [hG] at h; exact absurd h (notMem_empty p)
  | some G => rw [hG] at h; exact ⟨G, rfl, h⟩

/-- A point of a line is glued to the point of the bank at the same length. -/
theorem att_flat {p : Pos} (h : p.2.2 = flat) : att γ r s p = bankPt γ r s.opp p.1 := Prod.ext rfl (Prod.ext rfl h)

/-- A point of a forest without projections to disks is on its line. -/
theorem flat_line {G : Forest γ s} (hG : Reg G) {p : Pos} (hp : p ∈ filled G) (h : p.2.2 = flat) : p = linePos γ bare G p.1 := by
  obtain ⟨h1, h2, -⟩ := filled_coord hG hp
  rw [line_flat hG h1]; exact Prod.ext rfl (Prod.ext h2 h)

section Maps
variable (B : Base γ r F) (hF : Regs F)
include B

theorem back_sub : backSpace γ r ⊆ pts γ r F := fun x hx => (B.cover x).2 (.inl hx)

theorem att_mem {p : Pos} (hp : p ∈ forestSpace (F s)) : att γ r s p ∈ pts γ r F := by
  obtain ⟨G, hG, hp⟩ := forest_mem hp
  exact (B.cover _).2 (.inr ⟨s, G, hG, p, hp, rfl⟩)

theorem att_cont (s : Side) : Continuous (att γ r s) :=
  (continuous_fst.comp ((B.cont s.opp).comp continuous_fst)).prodMk
    ((continuous_snd.comp ((B.cont s.opp).comp continuous_fst)).prodMk (continuous_snd.comp continuous_snd))

theorem bank_cont (t : Side) : Continuous (bankPt γ r t) :=
  (continuous_fst.comp (B.cont t)).prodMk ((continuous_snd.comp (B.cont t)).prodMk continuous_const)

include hF

theorem att_inj : InjOn (att γ r s) (forestSpace (F s)) := fun p hp q hq h => by
  obtain ⟨G, hG, hp⟩ := forest_mem hp
  rw [forest_eq hG] at hq
  obtain ⟨p1, p2, -⟩ := filled_coord (hF s G hG) hp
  obtain ⟨q1, q2, -⟩ := filled_coord (hF s G hG) hq
  have h1 : onBank γ r s.opp p.1 = onBank γ r s.opp q.1 := Prod.ext (congrArg (fun x : Pos => x.1) h) (congrArg (fun x : Pos => x.2.1) h)
  have h2 : (att γ r s p).2.2 = (att γ r s q).2.2 := by rw [h]
  exact Prod.ext (B.inj _ p1 q1 h1) (Prod.ext (p2.trans q2.symm) h2)

/-- The closed forest is properly mapped into the glued space. -/
theorem forest_proper (s : Side) : IsProperMap fun p : ↥(forestSpace (F s)) => (⟨att γ r s p.1, att_mem B p.2⟩ : ↥(pts γ r F)) := by
  have hc : Continuous fun p : ↥(forestSpace (F s)) => (⟨att γ r s p.1, att_mem B p.2⟩ : ↥(pts γ r F)) :=
    ((att_cont B s).comp continuous_subtype_val).subtype_mk _
  refine isProperMap_iff_ultrafilter.2 ⟨hc, fun 𝒰 x h => ?_⟩
  obtain ⟨p₀⟩ : Nonempty ↥(forestSpace (F s)) := 𝒰.neBot.nonempty
  obtain ⟨G, hG, -⟩ := forest_mem p₀.2
  obtain ⟨U, hU, Y, hY⟩ := B.bound x.1 x.2 s.opp
  have hk : Continuous fun x : ↥(pts γ r F) => ((x.1.1, x.1.2.1) : ℝ × (ℕ → Sph)) :=
    (continuous_fst.comp continuous_subtype_val).prodMk (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  have h1 : ∀ᶠ p : ↥(forestSpace (F s)) in 𝒰, p.1.1 ≤ Y := (((hk.tendsto x).comp h).eventually hU).mono fun p hp => hY _ hp
  obtain ⟨p, hp, hp'⟩ := (filled_stage (hF s G hG) Y).ultrafilter_le_nhds (𝒰.map Subtype.val) (le_principal_iff.2 (by
    show ∀ᶠ p : ↥(forestSpace (F s)) in 𝒰, p.1 ∈ _
    filter_upwards [h1] with p a using ⟨forest_eq hG ▸ p.2, a⟩))
  have hp1 : p ∈ forestSpace (F s) := by rw [forest_eq hG]; exact hp.1
  have h2 : (𝒰 : Filter _) ≤ 𝓝 (⟨p, hp1⟩ : ↥(forestSpace (F s))) := by
    rw [nhds_subtype_eq_comap]; exact map_le_iff_le_comap.1 hp'
  exact ⟨⟨p, hp1⟩, tendsto_nhds_unique ((hc.tendsto _).mono_left h2) h, h2⟩

omit hF in
/-- The bank is a closed ray of the background. -/
theorem ray_closed (t : Side) : IsClosedEmbedding fun y : ↥(Ici (0 : ℝ)) => (⟨bankPt γ r t y, .inr ⟨t, y, y.2, rfl⟩⟩ : ↥(backSpace γ r)) := by
  have hc : Continuous fun y : ↥(Ici (0 : ℝ)) => (⟨bankPt γ r t y, .inr ⟨t, y, y.2, rfl⟩⟩ : ↥(backSpace γ r)) :=
    ((bank_cont B t).comp continuous_subtype_val).subtype_mk _
  refine .of_continuous_injective_isClosedMap hc (fun y y' h => ?_) (IsProperMap.isClosedMap (isProperMap_iff_ultrafilter.2 ⟨hc, fun 𝒰 x h => ?_⟩))
  · have h := congrArg Subtype.val h
    exact Subtype.ext (B.inj t y.2 y'.2 (Prod.ext (congrArg (fun x : Pos => x.1) h) (congrArg (fun x : Pos => x.2.1) h)))
  · obtain ⟨U, hU, Y, hY⟩ := B.bound x.1 (back_sub B x.2) t
    have hk : Continuous fun x : ↥(backSpace γ r) => ((x.1.1, x.1.2.1) : ℝ × (ℕ → Sph)) :=
      (continuous_fst.comp continuous_subtype_val).prodMk (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
    have h1 : ∀ᶠ y : ↥(Ici (0 : ℝ)) in 𝒰, y.1 ≤ Y := (((hk.tendsto x).comp h).eventually hU).mono fun y hy => hY _ hy
    obtain ⟨y, hy, hy'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Y)).ultrafilter_le_nhds (𝒰.map Subtype.val) (le_principal_iff.2 (by
      show ∀ᶠ y : ↥(Ici (0 : ℝ)) in 𝒰, y.1 ∈ _
      filter_upwards [h1] with y a using ⟨y.2, a⟩))
    have h0 : y ∈ Ici (0 : ℝ) := mem_Ici.2 (mem_Icc.1 hy).1
    have h2 : (𝒰 : Filter _) ≤ 𝓝 (⟨y, h0⟩ : ↥(Ici (0 : ℝ))) := by
      rw [nhds_subtype_eq_comap]; exact map_le_iff_le_comap.1 hy'
    exact ⟨⟨y, h0⟩, tendsto_nhds_unique ((hc.tendsto _).mono_left h2) h, h2⟩

/-- A point of the glued space without projections to disks is a point of the background. -/
theorem flat_back (hx : x ∈ pts γ r F) (h : x.2.2 = flat) : x ∈ backSpace γ r := by
  rcases (B.cover x).1 hx with h1 | ⟨s, G, hG, p, hp, rfl⟩
  · exact h1
  · rw [att_flat (show p.2.2 = flat from h)]; exact .inr ⟨_, _, (filled_coord (hF s G hG) hp).1, rfl⟩

/-- The background is closed in the glued space. -/
theorem back_closed : IsClosedEmbedding fun q : ↥(backSpace γ r) => (⟨q.1, back_sub B q.2⟩ : ↥(pts γ r F)) := by
  refine ⟨.inclusion (back_sub B), ?_⟩
  have e : range (fun q : ↥(backSpace γ r) => (⟨q.1, back_sub B q.2⟩ : ↥(pts γ r F))) = {x | x.1.2.2 = flat} := by
    ext x
    exact ⟨by rintro ⟨q, rfl⟩; exact back_flat q.2, fun h => ⟨⟨x.1, flat_back B hF x.2 h⟩, rfl⟩⟩
  rw [e]
  exact isClosed_singleton.preimage (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))

end Maps

end MoT.S14HS
