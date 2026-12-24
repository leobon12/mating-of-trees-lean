import MoT.S31B1M
import MoT.S31B1K

/-!
# Piece 31.B1, part N: the bead of the restarted chain is the bead of the later halves (deterministic)

`Can.laid`: the beads of the chain of a good path are laid along the gaps of its records. `levels`: a rational number of the left bank finds the bead.
`Restart.bead_class`: every bead of the chain at `T` is, as a decorated surface, the block of its absolute interval of times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B1

open MoT.Sfc (coord)
open MoT.For MoT.Lev MoT.Sk28 MoT.Pf.S02_B6b

variable {γ β : ℝ} {κ : ℝ≥0} {B : FSurf γ × FSurf γ → Chain (DBead γ 1)} {R : Pth → Chain (DBead γ 1)} {w : Pth} {m : RawChain (Dec hWin 1)}
  {φ : Side → Pos → Pos} {k : ℕ} {g d : ℝ≥0}

/-! ## Neat chains -/

theorem ob_of {X : Type} {r : RawChain X} {n : ℝ} {x : X} (h : (r k).isSome) (hk : r k = some (n, x)) : S05M5.ob r ⟨k, h⟩ = x :=
  (Prod.ext_iff.1 (Option.some.inj ((S05M5.eq_some r ⟨k, h⟩).symm.trans hk))).2

theorem fine_of_neat {n : ℝ} {p : Dec hWin 1} (h : beads γ m ∈ S05M5.Neat γ 1) (hk : m k = some (n, p)) : DBead.mk γ p ∈ S05M5.Fine γ := by
  have h1 : (∀ i : S05M5.Occ (m.map (DBead.mk γ)), S05M5.ob (m.map (DBead.mk γ)) i ∈ S05M5.Fine γ) ∧ S05M5.Tidy (S05M5.ell γ) (m.map (DBead.mk γ)) := h
  have h2 : (m.map (DBead.mk γ)) k = some (n, DBead.mk γ p) := by simp [RawChain.map, hk]
  have h3 := h1.1 ⟨k, by rw [h2]; rfl⟩
  rwa [ob_of _ h2] at h3

theorem long_of_neat (h : beads γ m ∈ S05M5.Neat γ 1) (hL : S16RB.Lens γ m) (hk : (m k).isSome) : 0 < bankTotal γ (fieldAt (forget m) k) .left := by
  obtain ⟨⟨n, p⟩, hp⟩ := Option.isSome_iff_exists.1 hk
  have h1 : (∀ i : S05M5.Occ (m.map (DBead.mk γ)), S05M5.ob (m.map (DBead.mk γ)) i ∈ S05M5.Fine γ) ∧ S05M5.Tidy (S05M5.ell γ) (m.map (DBead.mk γ)) := h
  have h2 : (m.map (DBead.mk γ)) k = some (n, DBead.mk γ p) := by simp [RawChain.map, hp]
  have h3 := h1.2.pos ⟨k, by rw [h2]; rfl⟩
  rw [ob_of _ h2] at h3
  obtain ⟨x, hx⟩ := S05M5.mk_eq_act (S05M5.mk_nf (fine_of_neat h hp)).symm
  unfold S05M5.ell at h3
  rw [hx] at h3
  rw [S16RB.field_forget hp]
  have h5 := (hL k n p hp).total (a := Real.exp x) (Real.exp_pos x) .left
  rw [← h5]; exact h3

theorem labs_of_neat (h : beads γ m ∈ S05M5.Neat γ 1) {i j : ℕ} (hi : (m i).isSome) (hj : (m j).isSome) (e : lab m i = lab m j) : i = j := by
  have h1 : (∀ i : S05M5.Occ (m.map (DBead.mk γ)), S05M5.ob (m.map (DBead.mk γ)) i ∈ S05M5.Fine γ) ∧ S05M5.Tidy (S05M5.ell γ) (m.map (DBead.mk γ)) := h
  have hs : ∀ n, (m n).isSome → ((m.map (DBead.mk γ)) n).isSome := fun n hn => by simpa [RawChain.map] using hn
  have hl : ∀ n, lab (m.map (DBead.mk γ)) n = lab m n := fun n => by simp [lab, RawChain.map, Function.comp_def]
  exact congrArg Subtype.val (h1.2.inj ⟨i, hs i hi⟩ ⟨j, hs j hj⟩ (by rw [hl, hl, e]))

/-- The beads of the chain of a good path are laid along the gaps of the records. -/
theorem Can.laid (H : Can γ β κ B R w) : ∃ ℓ, IsClock (ancFree w) ℓ ∧ GapClock β (ancFree w) ℓ ∧ ∀ m, beads γ m = R w →
    (∀ s v, (forestsOf γ m s).path v = coord s (w (invR ℓ (κ * v)))) ∧
    ∃ φ, Laid γ κ w ℓ m φ ∧ ∀ g d, IsGap (simMin w) g d → ∃ k, (m k).isSome ∧ BeadOf γ w (fun v => invR ℓ (κ * v)) m φ k g d := by
  obtain ⟨ℓ, h1, h2, h3⟩ := H.clock
  refine ⟨ℓ, h1, h2, fun m hm => ?_⟩
  obtain ⟨h4, φ, W, h5, h6⟩ := h3 m hm
  have M := H.mid m hm
  have hN : beads γ m ∈ S05M5.Neat γ 1 := hm ▸ H.neat
  refine ⟨h4, φ, ⟨h1, M.fair, W, M.ends, h5, fun k hk => ?_, fun j k hj hk e => labs_of_neat hN hj hk e⟩, h6⟩
  obtain ⟨g, d, b⟩ := h5 k hk
  have : Anc.prefixLen γ (forget m) .left k < ⊤ := by rw [b.start]; exact ENNReal.ofReal_lt_top
  exact ENNReal.lt_add_right this.ne (long_of_neat hN M.lens hk).ne'

/-! ## A bead is found by a number of the left bank -/

/-- The level of the left bank at a time. -/
def lev (w : ℝ≥0 → ℝ × ℝ) (t : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (-coord .left (w t))

theorem lev_mono {w : ℝ≥0 → ℝ × ℝ} {a b : ℝ≥0} (hb : b ∈ simMin w) (h : a ≤ b) : lev w a ≤ lev w b :=
  ENNReal.ofReal_le_ofReal (neg_le_neg (simMin_anti hb h .left))

theorem gap_eq {w : ℝ≥0 → ℝ × ℝ} {g d g' d' : ℝ≥0} (h : IsGap (simMin w) g d) (h' : IsGap (simMin w) g' d') (x : ℝ≥0∞)
    (hx : lev w g ≤ x ∧ x < lev w d) (hx' : lev w g' ≤ x ∧ x < lev w d') : g = g' ∧ d = d' := by
  rcases gap_order h h' with e | e | e
  · exact e
  · exact absurd (hx.2.trans_le ((lev_mono h'.left e).trans hx'.1)) (lt_irrefl _)
  · exact absurd (hx'.2.trans_le ((lev_mono h.left e).trans hx.1)) (lt_irrefl _)

theorem hold_iff {n : ℕ} {T : ℝ≥0 → ℝ≥0} (h : ((S05M5.Psi γ (R w)) k).isSome) (b : BeadOf γ w T (S05M5.Psi γ (R w)) φ k g d) :
    Hold γ R n w k ↔ lev w g < ENNReal.ofReal (Anc.ratSeq n) ∧ ENNReal.ofReal (Anc.ratSeq n) < lev w d := by
  unfold Hold; rw [b.start, b.stop]; exact ⟨fun h => h.2, fun h' => ⟨h, h'⟩⟩

theorem Can.look_eq (H : Can γ β κ B R w) {n : ℕ} (hk : Hold γ R n w k) {l : ℝ} {p : Dec hWin 1} (hp : S05M5.Psi γ (R w) k = some (l, p)) :
    look γ R n w = S05M5.nf γ (DBead.mk γ p) := by
  obtain ⟨ℓ, -, -, h3⟩ := H.laid
  obtain ⟨-, φ, L, -⟩ := h3 _ (S05M5.psi_spec H.neat).1
  have hu : ∀ j, Hold γ R n w j → j = k := fun j hj => by
    obtain ⟨g, d, b⟩ := L.bead j hj.1
    obtain ⟨g', d', b'⟩ := L.bead k hk.1
    have h1 := (hold_iff hj.1 b).1 hj
    have h2 := (hold_iff hk.1 b').1 hk
    obtain ⟨rfl, rfl⟩ := gap_eq b.gap b'.gap _ ⟨h1.1.le, h1.2⟩ ⟨h2.1.le, h2.2⟩
    exact L.inj hj.1 hk.1 b' b
  have he : ∃ j, Hold γ R n w j := ⟨k, hk⟩
  unfold look
  rw [dite_eq_left he, hu _ (Nat.find_spec he)]
  unfold obj; rw [hp]; rfl

/-- The bead of another presentation of the same chain which has the same gap. -/
theorem same_bead {m' : RawChain (Dec hWin 1)} {l : ℝ≥0 → ℝ≥0} {φ' : Side → Pos → Pos} (L : Laid γ κ w l m φ) (L' : Laid γ κ w l m' φ')
    (hL : S16RB.Lens γ m) (e : beads γ m' = beads γ m) {n : ℝ} {p : Dec hWin 1} (hp : m k = some (n, p))
    (b : BeadOf γ w (fun v => invR l (κ * v)) m φ k g d) : ∃ k' n' p', m' k' = some (n', p') ∧ DBead.mk γ p' = DBead.mk γ p ∧
      BeadOf γ w (fun v => invR l (κ * v)) m' φ' k' g d := by
  obtain ⟨K⟩ := S16RB.exists_link e
  have hk : (m k).isSome := by rw [hp]; rfl
  obtain ⟨n', h1⟩ := K.obj ⟨k, hk⟩ n p hp
  have hk' := (K.e ⟨k, hk⟩).2
  have h2 := K.bankPos_eq hL .left ⟨k, hk⟩ 0
  rw [mul_zero, S35S4A.pos_zero, S35S4A.pos_zero] at h2
  obtain ⟨g', d', b'⟩ := L'.bead _ hk'
  have h3 := L.long k hk
  have h4 := L'.long _ hk'
  rw [b.start, b.stop] at h3
  rw [b'.start, b'.stop] at h4
  rw [b.start, b'.start] at h2
  obtain ⟨rfl, rfl⟩ := gap_eq b.gap b'.gap (lev w g) ⟨le_rfl, h3⟩ ⟨h2.le, h2.symm.le.trans_lt h4⟩
  exact ⟨_, n', _, h1, ((DBead.mk_eq_iff γ _ _).2 ⟨_, K.pos _, rfl⟩).symm, b'⟩

/-! ## The beads after the time `T` -/

section
variable {u : ℝ≥0} {h : PlaneField} {η : ℝ → ℂ} {block : ℝ → ℝ → Dec hWin 1} {emb : ℝ → ℝ → ℂ → ℂ} {mark : Side → ℝ → ℝ → RDisk γ} {z : Pth}
  {ℓ : ℝ≥0 → ℝ≥0} {T : ℝ≥0}

/-- The bead of a gap, in the half which begins at a dyadic time `a` before the gap. -/
structure Later (γ : ℝ) (κ : ℝ≥0) (R : Pth → Chain (DBead γ 1)) (h : PlaneField) (η : ℝ → ℂ) (block : ℝ → ℝ → Dec hWin 1) (emb : ℝ → ℝ → ℂ → ℂ)
    (mark : Side → ℝ → ℝ → RDisk γ) (z : Pth) (a s t : ℝ≥0) (l : ℝ≥0 → ℝ≥0) (m : RawChain (Dec hWin 1)) (φ : Side → Pos → Pos) (k : ℕ) (n c : ℝ) : Prop where
  laid : Laid γ κ (after z a) l m φ
  chain : beads γ m = R (afterC a z)
  gapc : IsGap (simMin (after z a)) (s - a) (t - a)
  crit : CritHalf γ κ h η a (after z a) l block emb mark m
  bead : BeadOf γ (after z a) (fun v => invR l (κ * v)) m φ k (s - a) (t - a)
  pos : 0 < c
  dec : m k = some (n, mulDec γ (c : ℂ) (block s t))
  spot : ∀ v, ∀ w ∈ points hWin, spot γ (forestsOf γ m) φ k v = pt w ↔ η (a + invR l (κ * v)) = emb s t (c * w)

/-- A bead in the half at the time `a`, for a gap in this half. -/
theorem exists_later (H : Restart γ β κ B R u h η block emb mark z ℓ T) {a s t : ℝ≥0} (ha : a = 0 ∨ ∃ n, a = dy n T) (Ca : Can γ β κ B R (afterC a z))
    (has : a ≤ s) (hst : s ≤ t) (hg : IsGap (simMin (after z a)) (s - a) (t - a)) {m : RawChain (Dec hWin 1)}
    (hm : beads γ m = R (afterC a z)) : ∃ l φ k n c, IsClock (ancFree (after z a)) l ∧
      GapClock β (ancFree (after z a)) l ∧ Later γ κ R h η block emb mark z a s t l m φ k n c := by
  obtain ⟨l, h1, h2, h3⟩ := Ca.laid
  have K := H.half a ha l h1 h2 _ hm
  obtain ⟨φ, W, w1, w2⟩ := K.weld
  obtain ⟨-, φ', L, -⟩ := h3 _ hm
  have L' : Laid γ κ (after z a) l m φ :=
    ⟨h1, L.fair, W, L.ends, fun k hk => by
      obtain ⟨⟨n, p⟩, hp⟩ := Option.isSome_iff_exists.1 hk
      obtain ⟨g, d, b, -⟩ := w1 k n p hp
      exact ⟨g, d, b⟩, L.long, L.labs⟩
  obtain ⟨k, hk, b⟩ := w2 _ _ hg
  obtain ⟨⟨n, p⟩, hp⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨g, d, b', c, hc, w3, w4⟩ := w1 k n p hp
  have k1 := L'.long k hk
  have k2 := b'.start .left
  have k3 := k1
  rw [b.start, b.stop] at k1
  rw [b'.start, b'.stop] at k3
  rw [b.start] at k2
  obtain ⟨rfl, rfl⟩ := gap_eq hg b'.gap (lev (after z a) (s - a)) ⟨le_rfl, k1⟩ ⟨k2.symm.le, k2.le.trans_lt k3⟩
  have e1 : (a : ℝ) + ((s - a : ℝ≥0) : ℝ) = s := by rw [NNReal.coe_sub has]; ring
  have e2 : (a : ℝ) + ((t - a : ℝ≥0) : ℝ) = t := by rw [NNReal.coe_sub (has.trans hst)]; ring
  rw [e1, e2] at w3 w4
  exact ⟨l, φ, k, n, c, h1, h2, L', hm, hg, K, b, hc, by rw [hp, w3], w4⟩

/-- The gap of the records after `T` is one of the records after each time `a` before it. -/
theorem gap_after {a g d : ℝ≥0} (hT : T ≤ a) (ha : a ≤ T + g) (hg : IsGap (simMin (after z T)) g d) : IsGap (simMin (after z a)) (T + g - a) (T + d - a) := by
  have h1 : T + g - T ∈ simMin (after z T) := by rw [add_tsub_cancel_left]; exact hg.left
  have A := agree_record (z := z) (s := T) (s' := a) (σ := T + g) le_self_add ha h1 (record_later hT ha h1)
  exact A.gap le_rfl (add_le_add_right hg.lt.le _) (by rwa [add_tsub_cancel_left, add_tsub_cancel_left])

theorem ae_later (H : Restart γ β κ B R u h η block emb mark z ℓ T) (hg : IsGap (simMin (after z T)) g d) (h0 : 0 < g) :
    ∀ᶠ N in atTop, T < dy N T ∧ dy N T < T + g :=
  ((dy_lim T).eventually (gt_mem_nhds (lt_add_of_pos_right T h0))).mono fun N hN => ⟨lt_dy N T, hN⟩

/-- **Every bead of the chain at `T` is the block of its interval of times.** -/
theorem Restart.bead_class (H : Restart γ β κ B R u h η block emb mark z ℓ T) {l : ℝ≥0 → ℝ≥0} (hm : beads γ m = R (afterC T z))
    (hl : IsClock (ancFree (after z T)) l) (hl' : GapClock β (ancFree (after z T)) l)
    (L : Laid γ κ (after z T) l m φ) {n : ℝ} {p : Dec hWin 1} (hp : m k = some (n, p))
    (b : BeadOf γ (after z T) (fun v => invR l (κ * v)) m φ k g d) : DBead.mk γ p = DBead.mk γ (block (T + g : ℝ≥0) (T + d : ℝ≥0)) := by
  have hk : (m k).isSome := by rw [hp]; rfl
  -- the record at `T`
  obtain ⟨l₁, h1, h2, h3⟩ := H.canT.laid
  obtain rfl : l₁ = l := gapClock_unique h2 hl'
  have hmT := (S05M5.psi_spec H.canT.neat).1
  obtain ⟨-, φT, LT, -⟩ := h3 _ hmT
  obtain ⟨kT, nT, pT, hpT, eT, bT⟩ := same_bead L LT (H.canT.mid m hm).lens (hmT.trans hm.symm) hp b
  have hkT : (S05M5.Psi γ (R (afterC T z)) kT).isSome := by rw [hpT]; rfl
  -- a number of the bank inside the bead
  have hx := L.long k hk
  rw [b.start, b.stop] at hx
  have hx0 : 0 ≤ -coord .left (after z T g) := by
    have := simMin_anti b.gap.left zero_le .left
    have e : after z T 0 = 0 := by unfold after; rw [add_zero, sub_self]
    rw [e] at this
    exact neg_nonneg.2 (this.trans_eq rfl)
  obtain ⟨q, hq⟩ := exists_rat_btwn ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx0).1 hx)
  obtain ⟨i, hi1, hi2⟩ := (TopologicalSpace.denseRange_denseSeq ℚ).exists_mem_open (isOpen_Ioo.preimage Rat.continuous_coe_real) ⟨q, hq⟩
  change -coord .left (after z T g) < Anc.ratSeq i at hi1
  change Anc.ratSeq i < -coord .left (after z T d) at hi2
  have hi0 : 0 < Anc.ratSeq i := hx0.trans_lt hi1
  -- the gap begins after `T`
  have hg0 : 0 < g := pos_iff_ne_zero.2 fun e => by
    obtain ⟨v, hv, h4, h5⟩ := H.canT.acc d (e ▸ b.gap.lt)
    exact b.gap.empty v ⟨e ▸ h4, h5⟩ hv
  have hz : Continuous z := z.continuous
  have hlev : ∀ t : ℝ≥0, Tendsto (fun N => -coord .left (z (T + t) - z (dy N T))) atTop (𝓝 (-coord .left (after z T t))) := fun t => by
    have h4 : Continuous fun a => -coord .left (z (T + t) - z a) := (continuous_fst.comp (continuous_const.sub hz)).neg
    exact (h4.tendsto T).comp (dy_lim T)
  have key : ∀ᶠ N in atTop, DBead.mk γ (block (T + g : ℝ≥0) (T + d : ℝ≥0)) ∈ S05M5.Fine γ ∧
      look γ R i (afterC (dy N T) z) = S05M5.nf γ (DBead.mk γ (block (T + g : ℝ≥0) (T + d : ℝ≥0))) := by
    filter_upwards [ae_later H b.gap hg0, (hlev g).eventually (gt_mem_nhds hi1), (hlev d).eventually (lt_mem_nhds hi2)] with N ⟨h4, h5⟩ h6 h7
    have hgd : T + g ≤ T + d := add_le_add_right b.gap.lt.le _
    obtain ⟨l', φ', k', n', c, -, -, W⟩ := exists_later H (.inr ⟨N, rfl⟩) (H.canN N) h5.le hgd (gap_after h4.le h5.le b.gap)
      (S05M5.psi_spec (H.canN N).neat).1
    have h8 : ∀ t, T + g ≤ T + t → after z (dy N T) (T + t - dy N T) = z (T + t) - z (dy N T) := fun t ht => by
      unfold after; rw [add_tsub_cancel_of_le (h5.le.trans ht)]
    have hk' : (S05M5.Psi γ (R (afterC (dy N T) z)) k').isSome := by rw [W.dec]; rfl
    have h9 : Hold γ R i (afterC (dy N T) z) k' := (hold_iff hk' W.bead).2 (by
      unfold lev
      show ENNReal.ofReal (-coord .left (after z (dy N T) (T + g - dy N T))) < _ ∧ _ < ENNReal.ofReal (-coord .left (after z (dy N T) (T + d - dy N T)))
      rw [h8 g le_rfl, h8 d hgd]
      exact ⟨(ENNReal.ofReal_lt_ofReal_iff hi0).2 h6, (ENNReal.ofReal_lt_ofReal_iff (hi0.trans h7)).2 h7⟩)
    have e1 : DBead.mk γ (mulDec γ (c : ℂ) (block (T + g : ℝ≥0) (T + d : ℝ≥0))) = DBead.mk γ (block (T + g : ℝ≥0) (T + d : ℝ≥0)) :=
      ((DBead.mk_eq_iff γ _ _).2 ⟨c, W.pos, rfl⟩).symm
    have h10 := fine_of_neat (by rw [W.chain]; exact (H.canN N).neat) W.dec
    rw [e1] at h10
    exact ⟨h10, by rw [(H.canN N).look_eq h9 W.dec, e1]⟩
  obtain ⟨-, hF, -⟩ := key.exists
  have h11 := H.lim i _ (key.mono fun N h => h.2)
  have hH : Hold γ R i (afterC T z) kT := (hold_iff hkT bT).2 ⟨(ENNReal.ofReal_lt_ofReal_iff hi0).2 hi1, (ENNReal.ofReal_lt_ofReal_iff (hi0.trans hi2)).2 hi2⟩
  rw [H.canT.look_eq hH hpT] at h11
  have hFT := fine_of_neat (by rw [hmT]; exact H.canT.neat) hpT
  rw [← eT, ← S05M5.mk_nf hFT, h11, S05M5.mk_nf hF]

end

end MoT.S31B1
