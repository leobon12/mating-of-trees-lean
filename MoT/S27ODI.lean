import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.S53Dual
import MoT.S27OBDef
import MoT.S27OAE
import MoT.S27OCI
import MoT.S27OCJ

/-!
# Piece 27.O2b, the corrected form, part I: well-formed records (deterministic)

`Wf R`: the forests which are present are regular with dense jumps, the background is empty or a good chain. Almost every record of the text is one.
`bare_good`: no good chain with forests has the surface of forests without background. `root_to`: a disk which hangs off an inner point of the bank of a
bead goes to a disk which does. `transfer`: a well-formed record with the surface of a typical one is typical, with the same shape and chain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27OD

open MoT.For MoT.Lev MoT.S27F6 MoT.S29N3B MoT.S27OC

variable {γ : ℝ} {s t : Side} {r r' : RawChain HField} {F F' : Forests γ} {i j : ℕ} {w : Sph}

/-- A regular forest with dense jumps. -/
structure Fine (G : Forest γ s) : Prop where
  reg : Reg G
  dense : ∀ u w : ℝ≥0, u < w → ∃ v ∈ jumps G.path, u ≤ v ∧ v < w

/-- **Well-formed records.** -/
structure Wf (R : Rec γ) : Prop where
  forest : ∀ s G, R.2 s = some G → Fine G
  chain : R.1 = default ∨ ∃ r, plainBeads γ r = R.1 ∧ Good γ r

/-- **Typical records** with background: every disk hangs off an inner point of the bank of a bead. -/
def Typ (R : Rec γ) : Prop := ∃ r, plainBeads γ r = R.1 ∧ Good γ r ∧ ∀ s G, R.2 s = some G → ∀ v ∈ jumps G.path, ∃ i, Inside γ r s.opp i (lineCoord G.path v)

theorem Wf.labels {R : Rec γ} (h : Wf R) : S27OB.WF R := ⟨fun s G hG => (h.forest s G hG).reg, fun r hr => by
  rcases h.chain with h1 | ⟨r₁, h1, h2⟩
  · intro i j hi
    rw [S27OA.bare_of (hr.trans h1)] at hi
    exact absurd hi (by simp [bare])
  · exact (h2.same (h1.trans hr.symm)).labels⟩

/-! ## The line without background is a ray -/

theorem filled_pts {G : Forest γ s} (hG : F s = some G) : filled G ⊆ pts γ bare F := by
  have h : ∀ {t} {G' : Forest γ t}, only s G t = some G' → F t = some G' := fun {t G'} h => by
    by_cases ht : t = s
    · subst ht; rw [only_self] at h; rw [hG, h]
    · simp [only, noForest, Function.update_of_ne ht] at h
  rintro x (h0 | ((h1 | h1) | ⟨t, G', v, h1, h2⟩) | ⟨t, G', v, z, h1, h2⟩)
  · exact .inl h0
  · exact .inr (.inl (.inl (.inl h1)))
  · exact .inr (.inl (.inl (.inr h1)))
  · exact .inr (.inl (.inr ⟨t, G', v, h h1, h2⟩))
  · exact .inr (.inr ⟨t, G', v, z, h h1, h2⟩)

theorem line_ray {G : Forest γ s} (hG : F s = some G) (hR : Reg G) :
    Ray (org γ bare F) {x : Gl γ bare F | 0 ≤ x.1.1 ∧ x.1.2 = (fun _ => pt 0, flat)} := by
  let g : ℝ → Gl γ bare F := fun y => ⟨(max y 0, fun _ => pt 0, flat), filled_pts hG (line_mem hR (le_max_right _ _))⟩
  have hg : Continuous g := ((continuous_id.max continuous_const).prodMk continuous_const).subtype_mk _
  have hc : Continuous fun x : Gl γ bare F => x.1.1 := continuous_fst.comp continuous_subtype_val
  have e : {x : Gl γ bare F | 0 ≤ x.1.1 ∧ x.1.2 = (fun _ => pt 0, flat)} = range g := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨x.1.1, Subtype.ext (Prod.ext (max_eq_left h1) h2.symm)⟩
    · rintro ⟨y, rfl⟩; exact ⟨le_max_right _ _, rfl⟩
  refine ⟨?_, ?_, fun h => ?_, le_rfl, rfl⟩
  · exact (isClosed_Ici.preimage hc).inter ((isClosed_singleton (x := ((fun _ => pt 0, flat) : (ℕ → Sph) × (Side → ℝ≥0 → Sph)))).preimage
      (continuous_snd.comp continuous_subtype_val))
  · rw [e]; exact isPreconnected_range hg
  · rw [e] at h
    obtain ⟨M, hM⟩ := (h.image hc).bddAbove
    have := hM ⟨_, ⟨max M 0 + 1, rfl⟩, rfl⟩
    have h2 : max M 0 + 1 ≤ max (max M 0 + 1) 0 := le_max_left _ _
    have h3 : max (max M 0 + 1) 0 ≤ M := this
    linarith [le_max_left M 0]

section Match

/-- **A good chain with forests is not a pair of forests alone.** -/
theorem bare_good {Φ : Gl γ r F ≃ₜ Gl γ bare F'} {e : Ix γ r F ≃ Ix γ bare F'} (h : Mt Φ e) (H : Good γ r) (hF : Regs F) (hF' : Regs F') : False := by
  obtain ⟨i, hi, -⟩ := H.top .left 0
  rcases he : e (.inl ⟨i, hi⟩) with j | q
  · exact absurd j.2 (by simp [bare])
  obtain ⟨G, hG, hv⟩ := jump_of q
  obtain ⟨_, ⟨a, ⟨-, ha⟩, rfl⟩, hx⟩ := (h.symm.ray (line_ray hG (hF' _ G hG))).opening H hF hi
  obtain ⟨ψ, h1, -, h3⟩ := h.chart (.inl ⟨i, hi⟩)
  rw [he] at h3
  obtain ⟨l, hl, hl1, hl2⟩ := inner (w := pt 0) (mem_Hc.2 (.inr ⟨0, by simp, rfl⟩))
  have k1 : Tendsto (fun z => cht γ r F (.inl ⟨i, hi⟩) z) l (𝓝 (Φ.symm a)) := by
    rw [tendsto_subtype_rng, hx]
    exact Tendsto.congr' (hl1.mono fun z hz => (chart_bead (F := F) ⟨i, hi⟩ hz).symm) (((beadPt_continuous r i).tendsto _).comp hl2)
  have k2 : Tendsto (fun z => (Φ (cht γ r F (.inl ⟨i, hi⟩) z)).1) l (𝓝 a.1) := by
    have := (continuous_subtype_val.tendsto _).comp ((Φ.continuous.tendsto _).comp k1)
    rwa [Φ.apply_symm_apply] at this
  have k3 : a.1 ∈ closedDisk G q.1.2 := (closedDisk_compact G _).isClosed.mem_of_tendsto k2 (hl1.mono fun z hz => by
    rw [h3 z hz, chart_disk q hG (h1.2.mapsTo hz)]
    exact ⟨_, subset_closure ⟨_, h1.2.mapsTo hz, rfl⟩, rfl⟩)
  exact disk_line (hF' _ G hG) hv k3 (congrArg Prod.snd ha)

variable {Φ : Gl γ r F ≃ₜ Gl γ r' F'} {e : Ix γ r F ≃ Ix γ r' F'}

/-- **A disk which hangs off an inner point of the bank of a bead goes to one which does** (as `S27OC.Mt.side`). -/
theorem root_to (h : Mt Φ e) (H : Good γ r) (H' : Good γ r') (hF : Regs F) (hF' : Regs F') (hR : ∀ s G, F s = some G → Rooted γ r s G)
    {q : {q : Side × ℝ≥0 // q.2 ∈ (F q.1).elim ∅ fun G => jumps G.path}}
    {q' : {q : Side × ℝ≥0 // q.2 ∈ (F' q.1).elim ∅ fun G => jumps G.path}} (he : e (.inr q) = .inr q') {G' : Forest γ q'.1.1} (hG' : F' q'.1.1 = some G') :
    ∃ i', Inside γ r' q'.1.1.opp i' (lineCoord G'.path q'.1.2) := by
  obtain ⟨G, hG, hv⟩ := jump_of q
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
  have hp1 : p'.1 = lineCoord G'.path q'.1.2 := by
    obtain ⟨w', -, rfl⟩ := hp'
    rw [diskPt_eq]
  rw [show a * (q.1.1.opp.sign * c) = q.1.1.opp.sign * (a * c) by ring] at hsame
  rcases vec_cases H' i'.2 q'.1.1.opp p'.1 with ⟨-, h8⟩ | ⟨-, h8⟩ | ⟨h7, -⟩
  · exact absurd (hsame.trans h8) (real_ne_zero hac _)
  · exact absurd (hsame.trans h8) (real_ne_pole _)
  · exact ⟨i', hp1 ▸ h7⟩

/-- Every disk of one side goes to a disk of the same side, so the other record has a forest on this side. -/
theorem shape_to (h : Mt Φ e) (H : Good γ r) (H' : Good γ r') (hF : Regs F) (hF' : Regs F') (hR : ∀ s G, F s = some G → Rooted γ r s G)
    {G : Forest γ s} (hG : F s = some G) : (F' s).isSome := by
  obtain ⟨v, hv, -⟩ := (hR s G hG).dense 0 1 zero_lt_one
  have hq : v ∈ (F s).elim ∅ fun G => jumps G.path := by rw [hG]; exact hv
  obtain ⟨q', hq'⟩ := h.disk_ix H H' hF hF' ⟨(s, v), hq⟩
  have h1 : q'.1.1 = s := h.side H H' hF hF' hR hq'
  obtain ⟨G', hG', -⟩ := jump_of q'
  rw [← h1, hG']; rfl

end Match

/-- **A well-formed record with the surface of a typical one is typical**, with the same chain, the same sides and the same forested lines. -/
theorem transfer {R R' : Rec γ} (h : SameRec γ R R') (W : Wf R) (W' : Wf R') (P : Typ R) : Typ R' ∧ R.1 = R'.1 ∧ (∀ s, (R.2 s).isSome ↔ (R'.2 s).isSome) ∧
    ∀ s (G G' : Forest γ s), R.2 s = some G → R'.2 s = some G' → SameRec γ (default, only s G) (default, only s G') := by
  obtain ⟨r, r', hr, hr', hs⟩ := h
  obtain ⟨r₀, a1, a2, a3⟩ := P
  have H : Good γ r := a2.same (a1.trans hr.symm)
  have hR : ∀ s G, R.2 s = some G → Rooted γ r s G := fun s G hG =>
    Rooted.same a2 (a1.trans hr.symm) ⟨(W.forest s G hG).reg, (W.forest s G hG).dense, a3 s G hG⟩
  have hF : Regs R.2 := fun s G hG => (W.forest s G hG).reg
  have hF' : Regs R'.2 := fun s G hG => (W'.forest s G hG).reg
  obtain ⟨Φ, e, hm, hc⟩ := id hs
  have M : Mt (F := R.2) (F' := R'.2) Φ e := ⟨hm, hc⟩
  rcases W'.chain with h1 | ⟨r₁, b1, b2⟩
  · have hb : r' = bare := S27OA.bare_of (hr'.trans h1)
    subst hb
    exact (bare_good M H hF hF').elim
  have H' : Good γ r' := b2.same (b1.trans hr'.symm)
  have key : ∀ s G', R'.2 s = some G' → ∀ v ∈ jumps G'.path, (∃ i, Inside γ r' s.opp i (lineCoord G'.path v)) ∧ (R.2 s).isSome := by
    intro s G' hG' v hv
    have hq : v ∈ (R'.2 s).elim ∅ fun G => jumps G.path := by rw [hG']; exact hv
    obtain ⟨q, hq'⟩ := M.symm.disk_ix H' H hF' hF ⟨(s, v), hq⟩
    have he : e (.inr q) = .inr ⟨(s, v), hq⟩ := (e.symm_apply_eq.1 hq').symm
    refine ⟨root_to M H H' hF hF' hR he hG', ?_⟩
    have h2 : s = q.1.1 := M.side H H' hF hF' hR he
    obtain ⟨G, hG, -⟩ := jump_of q
    rw [h2, hG]; rfl
  have hR' : ∀ s G, R'.2 s = some G → Rooted γ r' s G := fun s G hG =>
    ⟨(W'.forest s G hG).reg, (W'.forest s G hG).dense, fun v hv => (key s G hG v hv).1⟩
  obtain ⟨c1, c2⟩ := same_of_glued H H' hR hR' hs
  refine ⟨⟨r', hr', H', fun s G hG => (hR' s G hG).root⟩, hr.symm.trans (c1.trans hr'), fun s => ⟨fun h2 => ?_, fun h2 => ?_⟩, fun s G G' hG hG' =>
    ⟨bare, bare, rfl, rfl, c2 s G G' hG hG'⟩⟩
  · obtain ⟨G, hG⟩ := Option.isSome_iff_exists.1 h2
    exact shape_to M H H' hF hF' hR hG
  · obtain ⟨G, hG⟩ := Option.isSome_iff_exists.1 h2
    exact shape_to M.symm H' H hF' hF hR' hG

end MoT.S27OD
