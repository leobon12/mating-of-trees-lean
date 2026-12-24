import MoT.S27OCA

/-!
# Piece 27.O2, part C: the filled forest and its line (deterministic)

`filled_local`: the line coordinate is locally constant on the filled forest off the line. `disk_line`: closed disks do not meet the line.
`closed_sub`: the open disk is dense in the closed disk. `att`: the filled forest glued to a bank; `att_limit` : it is a closed embedding into the glued space.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27OC

open MoT.For MoT.Lev MoT.S27F6

variable {γ : ℝ} {s : Side} {G : Forest γ s} {r : RawChain HField} {p : Pos} {v : ℝ≥0}

/-- No projection to a disk: the coordinates of the line. -/
abbrev flat : Side → ℝ≥0 → Sph := fun _ _ => pole

theorem line_flat (H : Reg G) {y : ℝ} (hy : 0 ≤ y) : linePos γ bare G y = (y, fun _ => pt 0, flat) := by
  rw [S31B4.line_pos H.path hy]
  have h : (fun r => G.onCircle r 0) = fun _ => pole := funext fun r => by
    unfold Forest.onCircle
    split_ifs with hr
    · rw [bdryPt_eq]
      cases s
      · show bp _ (jump G.path r - 0) = pole
        rw [sub_zero]; exact (H.disk r hr).bp_end
      · exact bp_zero
    · rfl
  rw [h]
  congr 2
  funext e
  by_cases h : e = s
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem line_mem (H : Reg G) {y : ℝ} (hy : 0 ≤ y) : ((y, fun _ => pt 0, flat) : Pos) ∈ filled G := by
  rw [← line_flat H hy]; exact S31B4.contour_filled G _

/-- The coordinates of a point of the filled forest. -/
theorem filled_coord (H : Reg G) (hp : p ∈ filled G) : 0 ≤ p.1 ∧ (p.2.1 = fun _ => pt 0) ∧ ∀ e, e ≠ s → p.2.2 e = fun _ => pole := by
  rw [filled_eq H] at hp
  rcases hp with ⟨t, rfl⟩ | hp
  · rw [contourPt_eq]
    refine ⟨S27F6.lineCoord_nonneg H.path t, rfl, fun e he => ?_⟩
    simp only [Function.update_of_ne he]
  · obtain ⟨v, -, w, -, rfl⟩ := mem_iUnion₂.1 hp
    rw [diskPt_eq]
    refine ⟨S27F6.lineCoord_nonneg H.path v, rfl, fun e he => ?_⟩
    simp only [Function.update_of_ne he]

/-- A contour point which is off the line in the filled forest is off the line in the looptree. -/
theorem off_line (H : Reg G) {t : ℝ≥0} (h : (contourPt γ bare G t).2.2 ≠ flat) (y : ℝ) (hy : 0 ≤ y) : contour G.path t ≠ linePt G.path y := fun he => by
  have h1 : contourPt γ bare G t = linePos γ bare G y := (contourPt_inj H).2 he
  rw [h1, line_flat H hy] at h
  exact h rfl

theorem contour_local (H : Reg G) {t : ℝ≥0} (h : (contourPt γ bare G t).2.2 ≠ flat) {ι : Type*} {𝓕 : Filter ι} {f : ι → ℝ≥0}
    (hf : Tendsto (fun k => contourPt γ bare G (f k)) 𝓕 (𝓝 (contourPt γ bare G t))) : ∀ᶠ k in 𝓕, lineCoord G.path (f k) = lineCoord G.path t := by
  obtain ⟨e, he, he'⟩ := embeds H
  have h1 : Tendsto (fun k => contour G.path (f k)) 𝓕 (𝓝 (contour G.path t)) := by
    rw [he.isInducing.tendsto_nhds_iff, he']
    exact hf.congr fun k => (he' _).symm
  exact (h1.eventually (local_line H.path t (off_line H h))).mono fun k hk => hk _ rfl

/-- **The line coordinate is locally constant off the line.** -/
theorem filled_local (H : Reg G) (hp : p ∈ filled G) (h : p.2.2 ≠ flat) : ∀ᶠ q in 𝓝[filled G] p, q.1 = p.1 := by
  by_contra hne
  obtain ⟨𝒰, h𝒰, hU⟩ : ∃ 𝒰 : Ultrafilter Pos, (𝒰 : Filter Pos) ≤ 𝓝[filled G] p ∧ ∀ᶠ q in (𝒰 : Filter Pos), ¬ q.1 = p.1 := by
    have h1 : (𝓝[filled G] p ⊓ 𝓟 {q | ¬ q.1 = p.1}).NeBot := (frequently_iff_neBot).1 (not_eventually.1 hne)
    exact ⟨Ultrafilter.of _, (Ultrafilter.of_le _).trans inf_le_left, le_principal_iff.1 ((Ultrafilter.of_le _).trans inf_le_right)⟩
  have hp' : (𝒰 : Filter Pos) ≤ 𝓝 p := h𝒰.trans nhdsWithin_le_nhds
  have h1 : ∀ᶠ q : Pos in 𝒰, q ∈ filled G := h𝒰 self_mem_nhdsWithin
  have h2 : ∀ᶠ q : Pos in 𝒰, q.1 ≤ p.1 + 1 := ((continuous_fst.tendsto p).mono_left hp').eventually (ge_mem_nhds (lt_add_one p.1))
  suffices h3 : ∀ᶠ q in (𝒰 : Filter Pos), q.1 = p.1 by
    obtain ⟨q, a, b⟩ := (hU.and h3).exists; exact a b
  rcases three_cases H _ 𝒰 h1 h2 with h3 | ⟨v, -, -, h3⟩ | ⟨v, hv, -, y, hy, hyv, h3⟩
  · have h4 : range (contourPt γ bare G) ∈ 𝒰 := Filter.mem_of_superset h3 (image_subset_range _ _)
    obtain ⟨t, rfl⟩ := isClosed_iff_ultrafilter.1 (range_closed H) p 𝒰 hp' h4
    let f : Pos → ℝ≥0 := fun q => if hq : ∃ t, contourPt γ bare G t = q then hq.choose else 0
    have hf : ∀ᶠ q in (𝒰 : Filter Pos), contourPt γ bare G (f q) = q := by
      filter_upwards [h4] with q hq
      have hq : ∃ t, contourPt γ bare G t = q := hq
      have e : f q = hq.choose := dite_eq_left hq
      rw [e]; exact hq.choose_spec
    have h5 : Tendsto (fun q => contourPt γ bare G (f q)) 𝒰 (𝓝 (contourPt γ bare G t)) := Tendsto.congr' (hf.mono fun q hq => hq.symm) hp'
    filter_upwards [contour_local H h h5, hf] with q a b
    rw [← b, contourPt_fst, contourPt_fst, a]
  · have h4 := isClosed_iff_ultrafilter.1 (closedDisk_compact G v).isClosed p 𝒰 hp' h3
    filter_upwards [h3] with q hq
    rw [disk_fst hq, disk_fst h4]
  · obtain rfl : p = y := tendsto_nhds_unique (f := id) (l := (𝒰 : Filter Pos)) hp' h3
    obtain ⟨t, -, rfl⟩ := hy
    filter_upwards [contour_local H h hyv, hv] with q a b
    rw [disk_fst b.2.2, a, contourPt_fst]

/-- **Closed disks do not meet the line.** -/
theorem disk_line (H : Reg G) (hv : v ∈ jumps G.path) (hp : p ∈ closedDisk G v) : p.2.2 ≠ flat := fun h => by
  have h0 : p ∈ filled G := by rw [filled_eq H]; exact Or.inr (mem_iUnion₂.2 ⟨v, hv, hp⟩)
  obtain ⟨h1, h2, -⟩ := filled_coord H h0
  have h3 : p = linePos γ bare G p.1 := by
    rw [line_flat H h1]; exact Prod.ext rfl (Prod.ext h2 h)
  have h4 : p ∈ closedDisk G v ∩ range (contourPt γ bare G) := ⟨hp, by rw [h3]; exact mem_range_self _⟩
  rw [disk_circle H hv] at h4
  obtain ⟨u, hu, h5⟩ := h4
  exact (S27F6.disjoint H.path hv hu).2 _ h1 ((contourPt_inj H).1 (h5.trans h3))

/-! ## The open disks are dense -/

theorem open_mem (hv : v ∈ jumps G.path) {z : ℂ} (hz : 0 < z.im) : diskPt γ bare G v (pt z) ∈ filled G :=
  Or.inr (Or.inr ⟨s, G, v, z, by simp [only], hv, hz, rfl⟩)

/-! ## The forest on a bank -/

/-- The point of the filled forest, glued with its line to the bank. -/
def att (γ : ℝ) (r : RawChain HField) (s : Side) (p : Pos) : Pos := (0, bankVec γ r s.opp p.1, p.2.2)

theorem att_continuous (H : Good γ r) (s : Side) : Continuous (att γ r s) :=
  continuous_const.prodMk (((vec_continuous H s.opp).comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))

theorem att_inj (H : Good γ r) (hG : Reg G) : InjOn (att γ r s) (filled G) := fun p hp q hq h => by
  obtain ⟨p1, p2, -⟩ := filled_coord hG hp
  obtain ⟨q1, q2, -⟩ := filled_coord hG hq
  have h1 : bankVec γ r s.opp p.1 = bankVec γ r s.opp q.1 := congrArg (fun x : Pos => x.2.1) h
  have h2 : (att γ r s p).2.2 = (att γ r s q).2.2 := by rw [h]
  exact Prod.ext (vec_inj H s.opp p1 q1 h1) (Prod.ext (p2.trans q2.symm) h2)

/-- **The glued forest has no new limits** at a point which is not behind all beads. -/
theorem att_limit (H : Good γ r) (hG : Reg G) {x : Pos} {𝒰 : Ultrafilter Pos} (h1 : ∀ᶠ p in (𝒰 : Filter Pos), p ∈ filled G)
    (h2 : Tendsto (att γ r s) 𝒰 (𝓝 x)) (hx : ∃ i, (r i).isSome ∧ x.2.1 i ≠ pole) : ∃ p ∈ filled G, (𝒰 : Filter Pos) ≤ 𝓝 p ∧ att γ r s p = x := by
  obtain ⟨i, hi, hne⟩ := hx
  obtain ⟨V, W, hV, hW, hxV, hW0, hd⟩ := t2_separation hne
  obtain ⟨Y, hY⟩ := eventually_atTop.1 ((vec_end H hi s.opp).eventually (hW.mem_nhds hW0))
  have hc : Continuous fun x : Pos => x.2.1 i := (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have h3 : ∀ᶠ p in (𝒰 : Filter Pos), p.1 ≤ Y := by
    filter_upwards [((hc.tendsto x).comp h2).eventually (hV.mem_nhds hxV)] with p hp
    by_contra h
    exact disjoint_left.1 hd hp (hY _ (not_le.1 h).le)
  obtain ⟨p, hp, hp'⟩ := (filled_stage hG Y).ultrafilter_le_nhds 𝒰 (le_principal_iff.2 (by filter_upwards [h1, h3] with p a b using ⟨a, b⟩))
  exact ⟨p, hp.1, hp', tendsto_nhds_unique (((att_continuous H s).tendsto p).mono_left hp') h2⟩

end MoT.S27OC
