import MoT.S27OCG
import MoT.S27F6E

/-!
# Piece 27.O2, part H: the forests under an isomorphism of glued spaces (deterministic)

`Rooted`: the jumps of a forest are dense, and every disk hangs off an inner boundary point of a bead. `Mt.side`: a disk of side `s` goes to a disk of
side `s`. `Mt.forest`: the isomorphism carries the filled forest of side `s` to the filled forest of side `s`, so the bare forests have the same surface.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27OC

open MoT.For MoT.Lev MoT.S27F6 MoT.S29N3B

variable {γ : ℝ} {s t : Side} {r r' : RawChain HField} {F F' : Forests γ} {i j : ℕ} {w : Sph}

/-- A regular forest with dense jumps, all of them at inner points of the bank of a bead. -/
structure Rooted (γ : ℝ) (r : RawChain HField) (s : Side) (G : Forest γ s) : Prop where
  reg : Reg G
  dense : ∀ u w : ℝ≥0, u < w → ∃ v ∈ jumps G.path, u ≤ v ∧ v < w
  root : ∀ v ∈ jumps G.path, ∃ i, Inside γ r s.opp i (lineCoord G.path v)

theorem sign_side {t t' : Side} {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : t.sign * x = t'.sign * y) : t' = t := by
  cases t <;> cases t' <;> simp only [Side.sign] at h <;> first | rfl | (exfalso; linarith)

theorem opp_inj {t t' : Side} (h : t.opp = t'.opp) : t = t' := by
  cases t <;> cases t' <;> first | rfl | exact absurd h (by simp [Side.opp])

section Match

variable {Φ : Gl γ r F ≃ₜ Gl γ r' F'} {e : Ix γ r F ≃ Ix γ r' F'}

/-- The point `p` of the filled forest `G` in the glued space. -/
def inj (H : Good γ r) {G : Forest γ s} (hG : F s = some G) (p : filled G) : Gl γ r F :=
  ⟨att γ r s p.1, (mem_pts H).2 (.inr ⟨s, G, hG, p.1, p.2, rfl⟩)⟩

theorem inj_continuous (H : Good γ r) {G : Forest γ s} (hG : F s = some G) : Continuous (inj H hG) :=
  ((att_continuous H s).comp continuous_subtype_val).subtype_mk _

theorem Mt.disk_ix (h : Mt Φ e) (H : Good γ r) (H' : Good γ r') (hF : Regs F) (hF' : Regs F')
    (q : {q : Side × ℝ≥0 // q.2 ∈ (F q.1).elim ∅ fun G => jumps G.path}) : ∃ q', e (.inr q) = .inr q' := by
  rcases he : e (.inr q) with i' | q'
  · obtain ⟨i, hi⟩ := h.symm.bead_ix H' H hF' hF i'
    rw [← he, e.symm_apply_apply] at hi
    exact absurd hi (by simp)
  · exact ⟨q', rfl⟩

/-- Closed disks go to closed disks. -/
theorem Mt.disk (h : Mt Φ e) (H : Good γ r) (H' : Good γ r') {q : {q : Side × ℝ≥0 // q.2 ∈ (F q.1).elim ∅ fun G => jumps G.path}}
    {q' : {q : Side × ℝ≥0 // q.2 ∈ (F' q.1).elim ∅ fun G => jumps G.path}} (he : e (.inr q) = .inr q') {G : Forest γ q.1.1} (hG : F q.1.1 = some G)
    {G' : Forest γ q'.1.1} (hG' : F' q'.1.1 = some G') {p : Pos} (hp : p ∈ closedDisk G q.1.2) {x : Gl γ r F} (hx : x.1 = att γ r q.1.1 p) :
    ∃ p' ∈ closedDisk G' q'.1.2, (Φ x).1 = att γ r' q'.1.1 p' := by
  obtain ⟨ψ, h1, -, h3⟩ := h.chart (.inr q)
  rw [he] at h3
  obtain ⟨w, hw, rfl⟩ := hp
  obtain ⟨l, hl, hl1, hl2⟩ := inner hw
  have k1 : Tendsto (fun z => cht γ r F (.inr q) z) l (𝓝 x) := by
    rw [tendsto_subtype_rng, hx]
    refine Tendsto.congr' (hl1.mono fun z hz => (?_ : att γ r _ (diskPt γ bare G q.1.2 (pt z)) = _)) ((((att_continuous H _).comp (diskPt_cont G _)).tendsto _).comp hl2)
    rw [← att_disk H]; exact (chart_disk q hG hz).symm
  have k2 : Tendsto (fun z => (Φ (cht γ r F (.inr q) z)).1) l (𝓝 (Φ x).1) :=
    (continuous_subtype_val.tendsto _).comp ((Φ.continuous.tendsto _).comp k1)
  have k3 : IsCompact (att γ r' q'.1.1 '' closedDisk G' q'.1.2) := (closedDisk_compact G' _).image (att_continuous H' _)
  obtain ⟨p', a, b⟩ := k3.isClosed.mem_of_tendsto k2 (hl1.mono fun z hz => by
    rw [h3 z hz, chart_disk q' hG' (h1.2.mapsTo hz), att_disk H']
    exact mem_image_of_mem _ ⟨_, subset_closure ⟨_, h1.2.mapsTo hz, rfl⟩, rfl⟩)
  exact ⟨p', a, b.symm⟩

/-- **Disks keep their side.** -/
theorem Mt.side (h : Mt Φ e) (H : Good γ r) (H' : Good γ r') (hF : Regs F) (hF' : Regs F') (hR : ∀ s G, F s = some G → Rooted γ r s G)
    {q : {q : Side × ℝ≥0 // q.2 ∈ (F q.1).elim ∅ fun G => jumps G.path}}
    {q' : {q : Side × ℝ≥0 // q.2 ∈ (F' q.1).elim ∅ fun G => jumps G.path}} (he : e (.inr q) = .inr q') : q'.1.1 = q.1.1 := by
  obtain ⟨G, hG, hv⟩ := jump_of q
  obtain ⟨G', hG', hv'⟩ := jump_of q'
  have hr := hR _ G hG
  obtain ⟨i, hin⟩ := hr.root _ hv
  have hi := hin.1
  obtain ⟨i', hi'⟩ := h.bead_ix H H' hF hF' ⟨i, hi⟩
  obtain ⟨a, ha, -, h1⟩ := h.dil H H' hF hF' hi'
  obtain ⟨a', ha', -, h1'⟩ := h.symm.dil H' H hF' hF (e.symm_apply_eq.2 hi'.symm)
  obtain ⟨c, hc, hvec, -⟩ := vec_mid H hi hin
  -- the continuum from the root to the bank
  obtain ⟨E, hE, hE'⟩ := embeds hr.reg
  obtain ⟨C, hC, hC1, hC2, hC3⟩ := S27F6.join_line hr.reg.path q.1.2
  have hfil : ∀ z, E z ∈ filled G := fun z => by
    obtain ⟨t, rfl⟩ := contour_surj z; rw [hE']; exact S31B4.contour_filled G t
  let f : Looptree G.path → Gl γ r F := fun z => inj H hG ⟨E z, hfil z⟩
  have hf : Continuous f := (inj_continuous H hG).comp (hE.continuous.subtype_mk _)
  have hy : 0 ≤ lineCoord G.path q.1.2 := S27F6.lineCoord_nonneg hr.reg.path _
  have hline : ∀ y : ℝ, 0 ≤ y → (E (linePt G.path y)) = (y, fun _ => pt 0, flat) := fun y hy => by
    rw [← line_flat hr.reg hy]; exact hE' _
  -- the bank point under the disk
  have hq0 : (f (linePt G.path (lineCoord G.path q.1.2))).1 = beadPt r i (realPt (q.1.1.opp.sign * c)) := by
    show att γ r _ (E _) = _
    rw [hline _ hy, bead_back]
    show back (bankVec γ r _ (lineCoord G.path q.1.2)) = _
    rw [bv_mid H (vec_mem H _ _) hi (by rw [hvec]; exact real_ne_zero hc _) (by rw [hvec]; exact real_ne_pole _), hvec]
  have hqC : linePt G.path (lineCoord G.path q.1.2) ∈ C := (hC3.symm.subset (mem_singleton _)).1
  -- the only point of the continuum on the bead
  have hone : ∀ x ∈ f '' C, ∀ w, x.1 = beadPt r i w → w = realPt (q.1.1.opp.sign * c) := by
    rintro _ ⟨z, hz, rfl⟩ w hw
    have e1 : (E z).2.2 = flat := congrArg (fun x : Pos => x.2.2) hw
    obtain ⟨g1, g2, -⟩ := filled_coord hr.reg (hfil z)
    have e2 : E z = E (linePt G.path (E z).1) := by
      rw [hline _ g1]; exact Prod.ext rfl (Prod.ext g2 e1)
    have e3 : z = linePt G.path (E z).1 := hE.injective e2
    have e4 : z ∈ C ∩ linePt G.path '' Ici 0 := ⟨hz, _, g1, e3.symm⟩
    rw [hC3] at e4
    rw [mem_singleton_iff.1 e4, hq0] at hw
    have : bv r i w i = bv r i (realPt (q.1.1.opp.sign * c)) i := congrArg (fun x : Pos => x.2.1 i) hw.symm
    rwa [bv_self, bv_self] at this
  -- the images
  have k1 := h1 _ _ hq0
  obtain ⟨p', hp', k2⟩ := h.disk H H' he hG hG' (root_mem hr.reg hv) (x := f (contour G.path q.1.2)) (by
    show att γ r _ (E _) = _
    rw [hE'])
  have hA : IsPreconnected (Φ '' (f '' C)) := (hC1.isPreconnected.image _ hf.continuousOn).image _ Φ.continuous.continuousOn
  have hP : Φ (f (contour G.path q.1.2)) ∈ Φ '' (f '' C) := mem_image_of_mem _ (mem_image_of_mem _ hC2)
  have hQ : Φ (f (linePt G.path (lineCoord G.path q.1.2))) ∈ Φ '' (f '' C) := mem_image_of_mem _ (mem_image_of_mem _ hqC)
  have k3 : (Φ (f (contour G.path q.1.2))).1.2.1 i' = bankVec γ r' q'.1.1.opp p'.1 i' := by rw [k2]; rfl
  have k4 : ((Φ (f (linePt G.path (lineCoord G.path q.1.2)))).1.2.1 i') = realPt (a * (q.1.1.opp.sign * c)) := by
    rw [k1]; exact bv_self
  have hsame : realPt (a * (q.1.1.opp.sign * c)) = bankVec γ r' q'.1.1.opp p'.1 i' := by
    by_cases hno : ∀ y ∈ Φ '' (f '' C), y.1 ≠ beadPt r' i' ((Φ (f (contour G.path q.1.2))).1.2.1 i')
    · rw [← k4, conn_key H' hF' i'.2 hA hP hno _ hQ, k3]
    · push Not at hno
      obtain ⟨_, ⟨x, hx, rfl⟩, hxe⟩ := hno
      rw [k3] at hxe
      -- `x` is on the bead `i`, so it is the bank point
      have hw : bankVec γ r' q'.1.1.opp p'.1 i' ∈ Hc := (vec_mem H' _ _).2.1 _
      obtain ⟨ψ', S', -, -, -, hS'⟩ := h.symm.bead (e.symm_apply_eq.2 hi'.symm)
      have k5 := hS' _ hw _ hxe
      rw [Φ.symm_apply_apply] at k5
      have k6 := hone x hx _ k5
      rw [k6, ← hq0] at k5
      rw [Subtype.ext k5, k1] at hxe
      have : bv r' i' (realPt (a * (q.1.1.opp.sign * c))) i' = bv r' i' (bankVec γ r' q'.1.1.opp p'.1 i') i' := congrArg (fun x : Pos => x.2.1 i') hxe
      rwa [bv_self, bv_self] at this
  have hac : 0 < a * c := mul_pos ha hc
  have hopp : q'.1.1.opp = q.1.1.opp := by
    rw [show a * (q.1.1.opp.sign * c) = q.1.1.opp.sign * (a * c) by ring] at hsame
    rcases vec_cases H' i'.2 q'.1.1.opp p'.1 with ⟨-, h8⟩ | ⟨-, h8⟩ | ⟨-, b, hb, h8, -⟩
    · exact absurd (hsame.trans h8) (real_ne_zero hac _)
    · exact absurd (hsame.trans h8) (real_ne_pole _)
    · have h9 := real_inj (hsame.trans h8)
      exact sign_side hac hb h9
  exact opp_inj hopp

/-! ## The filled forest of one side -/

/-- The open disks of side `s`. -/
def open_ (γ : ℝ) (r : RawChain HField) (F : Forests γ) (G : Forest γ s) : Set (Gl γ r F) :=
  {x | ∃ v ∈ jumps G.path, ∃ z : ℂ, 0 < z.im ∧ x.1 = att γ r s (diskPt γ bare G v (pt z))}

theorem inj_closed (H : Good γ r) {G : Forest γ s} (hG : F s = some G) (hr : Rooted γ r s G) : IsClosed (range (inj H hG)) := by
  refine isClosed_iff_ultrafilter.2 fun x 𝒰 h𝒰 hA => ?_
  let f : Gl γ r F → Pos := fun y => if hy : ∃ p, inj H hG p = y then hy.choose.1 else origin
  have hf : ∀ᶠ y in (𝒰 : Filter (Gl γ r F)), f y ∈ filled G ∧ att γ r s (f y) = y.1 := by
    filter_upwards [hA] with y hy
    have hy : ∃ p, inj H hG p = y := hy
    have e : f y = hy.choose.1 := dite_eq_left hy
    rw [e]; exact ⟨hy.choose.2, congrArg Subtype.val hy.choose_spec⟩
  have h3 : Tendsto (att γ r s) (𝒰.map f) (𝓝 x.1) := by
    show Tendsto (att γ r s) (Filter.map f 𝒰) _
    rw [tendsto_map'_iff]
    exact Tendsto.congr' (hf.mono fun q hq => hq.2.symm) ((continuous_subtype_val.tendsto x).mono_left h𝒰)
  obtain ⟨p, hp, -, hp'⟩ := att_limit H hr.reg (𝒰 := 𝒰.map f) (hf.mono fun q hq => hq.1) h3 (pts_vec H x.2).2.2.2
  exact ⟨⟨p, hp⟩, Subtype.ext hp'⟩

theorem disk_in (H : Good γ r) {G : Forest γ s} (hG : F s = some G) {v : ℝ≥0} (hv : v ∈ jumps G.path) (p : filled G) (h : p.1 ∈ closedDisk G v) :
    inj H hG p ∈ closure (open_ γ r F G) := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨l, hl, hl1, hl2⟩ := inner hw
  have hq : v ∈ (F s).elim ∅ fun G => jumps G.path := by rw [hG]; exact hv
  have k0 : ∀ z ∈ points hWin, (cht γ r F (.inr ⟨(s, v), hq⟩) z).1 = att γ r s (diskPt γ bare G v (pt z)) := fun z hz =>
    (chart_disk (F := F) ⟨(s, v), hq⟩ hG hz).trans (att_disk H G v _)
  have k1 : Tendsto (fun z => cht γ r F (.inr ⟨(s, v), hq⟩) z) l (𝓝 (inj H hG ⟨_, hp⟩)) := by
    rw [tendsto_subtype_rng]
    exact Tendsto.congr' (hl1.mono fun z hz => (k0 z hz).symm) ((((att_continuous H _).comp (diskPt_cont G _)).tendsto _).comp hl2)
  exact mem_closure_of_tendsto k1 (hl1.mono fun z hz => ⟨v, hv, z, hz, k0 z hz⟩)

theorem jump_closure {G : Forest γ s} (hr : Rooted γ r s G) (t : ℝ≥0) : t ∈ closure (jumps G.path) := by
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨u, hu, hu'⟩ := exists_Ico_subset_of_mem_nhds hU ⟨t + 1, lt_add_one t⟩
  obtain ⟨v, hv, h1, h2⟩ := hr.dense t u hu
  exact ⟨v, hu' ⟨h1, h2⟩, hv⟩

theorem contour_in (H : Good γ r) {G : Forest γ s} (hG : F s = some G) (hr : Rooted γ r s G) (t : ℝ≥0) :
    inj H hG ⟨_, S31B4.contour_filled G t⟩ ∈ closure (open_ γ r F G) := by
  let f : ℝ≥0 → Gl γ r F := fun t => inj H hG ⟨_, S31B4.contour_filled G t⟩
  have k1 : Continuous f := (inj_continuous H hG).comp ((contourPt_cont hr.reg).subtype_mk _)
  have k2 : IsClosed (f ⁻¹' closure (open_ γ r F G)) := isClosed_closure.preimage k1
  have k3 : jumps G.path ⊆ f ⁻¹' closure (open_ γ r F G) := fun v hv => disk_in H hG hv _ (root_mem hr.reg hv)
  exact closure_minimal k3 k2 (jump_closure hr t)

theorem inj_range (H : Good γ r) {G : Forest γ s} (hG : F s = some G) (hr : Rooted γ r s G) : range (inj H hG) = closure (open_ γ r F G) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨p, hp⟩, rfl⟩
    have hp1 := hp
    rw [filled_eq hr.reg] at hp1
    rcases hp1 with ⟨t, rfl⟩ | hp1
    · exact contour_in H hG hr t
    · obtain ⟨v, hv, hp1⟩ := mem_iUnion₂.1 hp1
      exact disk_in H hG hv ⟨p, hp⟩ hp1
  · refine closure_minimal ?_ (inj_closed H hG hr)
    rintro x ⟨v, hv, z, hz, hx⟩
    exact ⟨⟨_, open_mem hv hz⟩, Subtype.ext hx.symm⟩

/-- The gluing is an embedding. -/
theorem inj_embedding (H : Good γ r) {G : Forest γ s} (hG : F s = some G) (hr : Rooted γ r s G) : IsEmbedding (inj H hG) := by
  have hi : Function.Injective (inj H hG) := fun p q h => Subtype.ext (att_inj H hr.reg p.2 q.2 (congrArg Subtype.val h))
  refine ⟨isInducing_iff_nhds.2 fun p => le_antisymm (tendsto_iff_comap.1 (inj_continuous H hG).continuousAt) ?_, hi⟩
  refine le_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_
  have h1 : Tendsto (inj H hG) 𝒰 (𝓝 (inj H hG p)) := tendsto_iff_comap.2 h𝒰
  have h2 : Tendsto (att γ r s) (𝒰.map (Subtype.val : filled G → Pos)) (𝓝 (inj H hG p).1) := by
    show Tendsto (att γ r s) (Filter.map (Subtype.val : filled G → Pos) 𝒰) _
    rw [tendsto_map'_iff]
    exact (continuous_subtype_val.tendsto _).comp h1
  obtain ⟨p', hp', h3, h4⟩ := att_limit H hr.reg (𝒰 := 𝒰.map (Subtype.val : filled G → Pos))
    (show ∀ᶠ q : filled G in 𝒰, q.1 ∈ filled G from Filter.Eventually.of_forall fun q => q.2) h2 (pts_vec H (inj H hG p).2).2.2.2
  obtain rfl := att_inj H hr.reg hp' p.2 h4
  rw [nhds_subtype_eq_comap]
  exact map_le_iff_le_comap.1 h3

end Match

end MoT.S27OC
