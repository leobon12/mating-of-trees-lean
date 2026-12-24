import MoT.S27OCE
import MoT.S27OCF

/-!
# Piece 27.O2, part G: the beads under an isomorphism of glued spaces (deterministic)

`Mt Φ e`: the data of `SameBeaded`. Closed beads go to closed beads (`Mt.bead`); the conformal maps of the beads are dilations (`Mt.dil`); the order of
the beads is kept (`Mt.order`). Hence `Mt.chain`: the two chains of surfaces are equal.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27OC

open MoT.For MoT.Lev MoT.S27F6 MoT.S29N3B

variable {γ : ℝ} {s t : Side} {r r' : RawChain HField} {F F' : Forests γ} {i j : ℕ} {w : Sph}

/-- The names of the open disks. -/
abbrev Ix (γ : ℝ) (r : RawChain HField) (F : Forests γ) : Type :=
  {i // (r i).isSome} ⊕ {q : Side × ℝ≥0 // q.2 ∈ (F q.1).elim ∅ fun G => jumps G.path}

/-- The charts. -/
def cht (γ : ℝ) (r : RawChain HField) (F : Forests γ) : Ix γ r F → ℂ → Gl γ r F := (glued γ r F).chart

/-- The fields in the charts. -/
def fld (γ : ℝ) (r : RawChain HField) (F : Forests γ) : Ix γ r F → HField := (glued γ r F).field

/-- The data of `SameBeaded` for two glued spaces. -/
structure Mt (Φ : Gl γ r F ≃ₜ Gl γ r' F') (e : Ix γ r F ≃ Ix γ r' F') : Prop where
  mark : Φ (org γ r F) = org γ r' F'
  chart : ∀ k, ∃ ψ : ℂ → ℂ, ConfOnto ψ hWin hWin ∧ fld γ r F k = chg γ hWin ψ (fld γ r' F' (e k)) ∧
    ∀ z ∈ points hWin, Φ (cht γ r F k z) = cht γ r' F' (e k) (ψ z)

theorem Mt.symm {Φ : Gl γ r F ≃ₜ Gl γ r' F'} {e : Ix γ r F ≃ Ix γ r' F'} (h : Mt Φ e) : Mt Φ.symm e.symm := by
  obtain ⟨hm, h⟩ := h
  refine ⟨by rw [← hm, Φ.symm_apply_apply], fun i => ?_⟩
  obtain ⟨ψ, h1, h2, h3⟩ := h (e.symm i)
  rw [e.apply_symm_apply] at h2 h3
  obtain ⟨g, g1, g2, g3⟩ := exists_inv h1
  refine ⟨g, g1, ?_, fun z hz => ?_⟩
  · rw [h2, chg_comp γ h1.conf g1.conf]
    conv_lhs => rw [← chg_id γ (fld γ r' F' i)]
    have he : EqOn (ψ ∘ g) id (points hWin) := g2
    refine Lib.N21_2Fin.pullAdd_congr_window _ (fun z hz => (he hz).symm) fun z hz => ?_
    simp only [corr, he.deriv hWin.isOpen hz]
  · rw [Homeomorph.symm_apply_eq, h3 _ (g1.2.mapsTo hz), g2 z hz]

/-! ## The charts -/

theorem chart_bead (i : {i // (r i).isSome}) {z : ℂ} (hz : z ∈ points hWin) : (cht γ r F (.inl i) z).1 = beadPt r i (pt z) := by
  have h : beadPt r i (pt z) ∈ pts γ r F := .inr (.inl (.inl (.inl ⟨i, z, i.2, le_of_lt (show 0 < z.im from hz), rfl⟩)))
  show (if h : beadPt r i (pt z) ∈ pts γ r F then (⟨_, h⟩ : Gl γ r F) else ⟨origin, mem_insert _ _⟩).1 = _
  rw [dite_eq_left h]

theorem jump_of (q : {q : Side × ℝ≥0 // q.2 ∈ (F q.1).elim ∅ fun G => jumps G.path}) : ∃ G, F q.1.1 = some G ∧ q.1.2 ∈ jumps G.path := by
  obtain ⟨⟨s, v⟩, hq⟩ := q
  cases h : F s with
  | none => simp [h] at hq
  | some G => exact ⟨G, rfl, by simpa [h] using hq⟩

theorem chart_disk (q : {q : Side × ℝ≥0 // q.2 ∈ (F q.1).elim ∅ fun G => jumps G.path}) {G : Forest γ q.1.1} (hG : F q.1.1 = some G)
    {z : ℂ} (hz : z ∈ points hWin) : (cht γ r F (.inr q) z).1 = diskPt γ r G q.1.2 (pt z) := by
  have hq : q.1.2 ∈ jumps G.path := by have := q.2; rw [hG] at this; exact this
  have h : diskPt γ r G q.1.2 (pt z) ∈ pts γ r F := .inr (.inr ⟨_, G, q.1.2, z, hG, hq, hz, rfl⟩)
  have e : ((F q.1.1).elim origin fun G => diskPt γ r G q.1.2 (pt z)) = diskPt γ r G q.1.2 (pt z) := by rw [hG]; rfl
  show (if h : ((F q.1.1).elim origin fun G => diskPt γ r G q.1.2 (pt z)) ∈ pts γ r F then (⟨_, h⟩ : Gl γ r F) else ⟨origin, mem_insert _ _⟩).1 = _
  rw [dite_eq_left (by rwa [e])]
  exact e

theorem beadPt_continuous (r : RawChain HField) (i : ℕ) : Continuous (beadPt r i) := by
  refine continuous_const.prodMk (Continuous.prodMk (continuous_pi fun j => ?_) continuous_const)
  by_cases h : j = i
  · simp only [h, ite_true]; exact continuous_id
  · simp only [h, ite_false]; exact continuous_const

/-- Limits from inside. -/
theorem inner (hw : w ∈ Hc) : ∃ l : Filter ℂ, l.NeBot ∧ (∀ᶠ z in l, z ∈ points hWin) ∧ Tendsto pt l (𝓝 w) := by
  refine ⟨comap pt (𝓝 w) ⊓ 𝓟 (points hWin), ?_, mem_inf_of_right (mem_principal_self _), tendsto_comap.mono_left inf_le_left⟩
  rw [inf_neBot_iff]
  rintro A ⟨U, hU, hUA⟩ B hB
  obtain ⟨_, h1, z, hz, rfl⟩ := mem_closure_iff_nhds.1 hw U hU
  exact ⟨z, hUA h1, hB hz⟩

theorem S_iff {ψ : ℂ → ℂ} (h : ConfOnto ψ hWin hWin) {S : Sph ≃ₜ Sph} (hS : ∀ z ∈ points hWin, S (pt z) = pt (ψ z)) : S w ∈ Hc ↔ w ∈ Hc := by
  refine ⟨fun hw => ?_, S_Hc h hS⟩
  have h1 : pt '' {z : ℂ | 0 < z.im} = S '' (pt '' {z : ℂ | 0 < z.im}) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨z', hz', rfl⟩ := h.2.surjOn hz
      exact ⟨_, ⟨z', hz', rfl⟩, hS z' hz'⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨ψ z, h.2.mapsTo hz, (hS z hz).symm⟩
  unfold Hc at hw ⊢
  rw [h1, ← S.image_closure] at hw
  obtain ⟨x, hx, he⟩ := hw
  rwa [← S.injective he]

section Match

variable {Φ : Gl γ r F ≃ₜ Gl γ r' F'} {e : Ix γ r F ≃ Ix γ r' F'}

theorem opening_mem (hi : (r i).isSome) : beadPt r i (pt 0) ∈ pts γ r F :=
  .inr (.inl (.inl (.inl ⟨i, 0, hi, by simp, rfl⟩)))

/-- **Beads go to beads.** -/
theorem Mt.bead_ix (h : Mt Φ e) (H : Good γ r) (H' : Good γ r') (hF : Regs F) (hF' : Regs F') (i : {i // (r i).isSome}) : ∃ i', e (.inl i) = .inl i' := by
  rcases he : e (.inl i) with i' | q
  · exact ⟨i', rfl⟩
  exfalso
  obtain ⟨ψ, h1, -, h3⟩ := h.chart (.inl i)
  rw [he] at h3
  obtain ⟨G, hG, hv⟩ := jump_of q
  obtain ⟨l, hl, hl1, hl2⟩ := inner (w := pt 0) (mem_Hc.2 (.inr ⟨0, by simp, rfl⟩))
  let o : Gl γ r F := ⟨beadPt r i (pt 0), opening_mem i.2⟩
  have k1 : Tendsto (fun z => cht γ r F (.inl i) z) l (𝓝 o) := by
    rw [tendsto_subtype_rng]
    exact Tendsto.congr' (hl1.mono fun z hz => (chart_bead i hz).symm) (((beadPt_continuous r i).tendsto _).comp hl2)
  have k2 : Tendsto (fun z => (Φ (cht γ r F (.inl i) z)).1) l (𝓝 (Φ o).1) :=
    (continuous_subtype_val.tendsto _).comp ((Φ.continuous.tendsto _).comp k1)
  have k3 : IsCompact (att γ r' q.1.1 '' closedDisk G q.1.2) := (closedDisk_compact G _).image (att_continuous H' _)
  have k4 : (Φ o).1 ∈ att γ r' q.1.1 '' closedDisk G q.1.2 := by
    refine k3.isClosed.mem_of_tendsto k2 (hl1.mono fun z hz => ?_)
    rw [h3 z hz, chart_disk q hG (h1.2.mapsTo hz), att_disk H']
    exact mem_image_of_mem _ ⟨_, subset_closure ⟨_, h1.2.mapsTo hz, rfl⟩, rfl⟩
  have k5 : Ray (org γ r F) (Φ.symm '' (bk H' F' .left '' Ici 0)) := by
    have := (bank_ray (F := F') H' .left).map Φ.symm
    rwa [h.symm.mark] at this
  obtain ⟨x, ⟨_, ⟨y, -, rfl⟩, hx⟩, hxo⟩ := k5.opening H hF i.2
  have k6 : Φ o = bk H' F' .left y := by
    rw [show o = x from Subtype.ext hxo.symm, ← hx, Φ.apply_symm_apply]
  rw [k6] at k4
  obtain ⟨p, hp, hp'⟩ := k4
  exact disk_line (hF' _ G hG) hv hp (congrArg (fun x : Pos => x.2.2) hp')

/-- **The closed bead `i` goes to the closed bead `i'` by a homeomorphism of the closed half-planes.** -/
theorem Mt.bead (h : Mt Φ e) {i : {i // (r i).isSome}} {i' : {i // (r' i).isSome}} (he : e (.inl i) = .inl i') :
    ∃ (ψ : ℂ → ℂ) (S : Sph ≃ₜ Sph), ConfOnto ψ hWin hWin ∧ (∀ z ∈ points hWin, S (pt z) = pt (ψ z)) ∧
      fieldAt r i = chg γ hWin ψ (fieldAt r' i') ∧ ∀ w ∈ Hc, ∀ x : Gl γ r F, x.1 = beadPt r i w → (Φ x).1 = beadPt r' i' (S w) := by
  obtain ⟨ψ, h1, h2, h3⟩ := h.chart (.inl i)
  rw [he] at h2 h3
  obtain ⟨S, hS⟩ := conf_sphere h1
  refine ⟨ψ, S, h1, hS, h2, fun w hw x hx => ?_⟩
  obtain ⟨l, hl, hl1, hl2⟩ := inner hw
  have k1 : Tendsto (fun z => cht γ r F (.inl i) z) l (𝓝 x) := by
    rw [tendsto_subtype_rng, hx]
    exact Tendsto.congr' (hl1.mono fun z hz => (chart_bead i hz).symm) (((beadPt_continuous r i).tendsto _).comp hl2)
  have k2 : Tendsto (fun z => (Φ (cht γ r F (.inl i) z)).1) l (𝓝 (Φ x).1) :=
    (continuous_subtype_val.tendsto _).comp ((Φ.continuous.tendsto _).comp k1)
  refine tendsto_nhds_unique k2 (Tendsto.congr' (hl1.mono fun z hz => ?_) (((beadPt_continuous r' i').tendsto _).comp ((S.continuous.tendsto _).comp hl2)))
  show beadPt r' i' (S (pt z)) = (Φ (cht γ r F (.inl i) z)).1
  rw [h3 z hz, chart_bead i' (h1.2.mapsTo hz), hS z hz]

theorem Mt.ray (h : Mt Φ e) {A : Set (Gl γ r F)} (hA : Ray (org γ r F) A) : Ray (org γ r' F') (Φ '' A) := by
  have := hA.map Φ; rwa [h.mark] at this

/-- What is on a bank up to the bead `i`. -/
def upto (H : Good γ r) (F : Forests γ) (i : ℕ) : Set (Gl γ r F) := bk H F .left '' Icc 0 (before γ r .left i).toReal

theorem upto_conn (H : Good γ r) : IsPreconnected (upto H F i) := isPreconnected_Icc.image _ (bk_continuous H _).continuousOn

theorem upto_org (H : Good γ r) : org γ r F ∈ upto H F i := ⟨0, ⟨le_rfl, ENNReal.toReal_nonneg⟩, bk_zero H _⟩

theorem upto_opening (H : Good γ r) (hi : (r i).isSome) : ∃ x ∈ upto H F i, x.1 = beadPt r i (pt 0) :=
  ⟨_, ⟨_, ⟨ENNReal.toReal_nonneg, le_rfl⟩, rfl⟩, by show back _ = _; rw [vec_open H hi]; rfl⟩

theorem upto_low (H : Good γ r) (hi : (r i).isSome) (hj : (r j).isSome) (hij : before γ r .left i ≤ before γ r .left j) :
    ∀ x ∈ upto H F i, x.1.2.1 j = pt 0 := by
  rintro _ ⟨y, hy, rfl⟩
  refine vec_low hj (le_trans ?_ hij)
  rw [← ENNReal.ofReal_toReal (H.start .left i hi).ne]
  exact ENNReal.ofReal_le_ofReal hy.2

/-- **The openings are kept.** -/
theorem Mt.zero (h : Mt Φ e) (H : Good γ r) (H' : Good γ r') (hF : Regs F) {i : {i // (r i).isSome}} {i' : {i // (r' i).isSome}}
    (he : e (.inl i) = .inl i') {S : Sph ≃ₜ Sph} (hS : ∀ w ∈ Hc, ∀ x : Gl γ r F, x.1 = beadPt r i w → (Φ x).1 = beadPt r' i' (S w)) : S (pt 0) = pt 0 := by
  have h0 : pt 0 ∈ Hc := mem_Hc.2 (.inr ⟨0, by simp, rfl⟩)
  obtain ⟨ψ', S', -, -, -, hS'⟩ := h.symm.bead (i := i') (i' := i) (e.symm_apply_eq.2 he.symm)
  let A : Set (Gl γ r F) := Φ.symm '' upto H' F' i'
  have hA : IsPreconnected A := (upto_conn H').image _ Φ.symm.continuous.continuousOn
  have hA0 : org γ r F ∈ A := ⟨_, upto_org H', h.symm.mark⟩
  have hx : ∃ x ∈ A, x.1 = beadPt r i (pt 0) := by
    by_contra hne
    push Not at hne
    have k1 := conn_key H hF i.2 hA hA0 hne
    obtain ⟨y, hy, hy'⟩ := upto_opening (F := F') H' i'.2
    have k2 := hS' _ h0 y hy'
    have k3 := k1 _ (mem_image_of_mem _ hy)
    rw [k2] at k3
    have k4 : S' (pt 0) = pt 0 := (bv_self (r := r) (i := i)).symm.trans k3
    exact hne _ (mem_image_of_mem _ hy) (by rw [k2, k4])
  obtain ⟨_, ⟨y, hy, rfl⟩, hx⟩ := hx
  have k5 := hS _ h0 _ hx
  rw [Φ.apply_symm_apply] at k5
  have k6 := upto_low H' i'.2 i'.2 le_rfl y hy
  rw [k5] at k6
  exact (bv_self (r := r') (i := i')).symm.trans k6

/-- **The order of the beads is kept.** -/
theorem Mt.order_le (h : Mt Φ e) (H : Good γ r) (H' : Good γ r') (hF : Regs F) (hF' : Regs F') {i j : {i // (r i).isSome}} {i' j' : {i // (r' i).isSome}}
    (hi : e (.inl i) = .inl i') (hj : e (.inl j) = .inl j') (hij : lab r i < lab r j) : lab r' i' < lab r' j' := by
  have h0 : pt 0 ∈ Hc := mem_Hc.2 (.inr ⟨0, by simp, rfl⟩)
  by_contra hne
  have hne' : i' ≠ j' := fun e' => by
    subst e'
    have : i = j := Sum.inl.inj (e.injective (hi.trans hj.symm))
    subst this; exact lt_irrefl _ hij
  have hne'' : (i' : ℕ) ≠ j' := fun e' => hne' (Subtype.ext e')
  have hlt : lab r' j' < lab r' i' := lt_of_le_of_ne (not_lt.1 hne) fun e' => hne'' (H'.labels _ _ i'.2 j'.2 e'.symm)
  obtain ⟨ψi, Si, -, -, -, hSi⟩ := h.bead hi
  obtain ⟨ψj, Sj, -, -, -, hSj⟩ := h.symm.bead (e.symm_apply_eq.2 hj.symm)
  have hi0 := h.zero H H' hF hi hSi
  have hj0 := h.symm.zero H' H hF' (e.symm_apply_eq.2 hj.symm) hSj
  have hA : IsPreconnected (Φ '' upto H F i) := (upto_conn H).image _ Φ.continuous.continuousOn
  obtain ⟨x, hx, hx'⟩ := upto_opening (F := F) H i.2
  have k1 := hSi _ h0 x hx'
  rw [hi0] at k1
  have k2 : ∃ y ∈ Φ '' upto H F i, y.1 = beadPt r' j' (pt 0) := by
    by_contra hno
    push Not at hno
    have k3 := conn_key H' hF' j'.2 hA ⟨_, upto_org H, h.mark⟩ hno _ (mem_image_of_mem _ hx)
    rw [k1] at k3
    have k4 : bv r' i' (pt 0) j' = pt 0 := k3
    rw [bv_other hne''.symm, ite_eq_left ⟨j'.2, hlt⟩] at k4
    exact zero_ne_pole k4.symm
  obtain ⟨_, ⟨z, hz, rfl⟩, hy⟩ := k2
  have k5 := hSj _ h0 _ hy
  rw [Φ.symm_apply_apply, hj0] at k5
  have k6 := upto_low H i.2 i.2 le_rfl z hz
  rw [k5] at k6
  have k7 : bv r j (pt 0) i = pt 0 := k6
  rw [bv_other fun e' => absurd hij (by rw [e']; exact lt_irrefl _), ite_eq_left ⟨i.2, hij⟩] at k7
  exact zero_ne_pole k7.symm

/-- **The closing points are kept.** -/
theorem Mt.top (h : Mt Φ e) (H : Good γ r) (H' : Good γ r') (hF : Regs F) (hF' : Regs F') {i : {i // (r i).isSome}} {i' : {i // (r' i).isSome}}
    (he : e (.inl i) = .inl i') {ψ : ℂ → ℂ} {S : Sph ≃ₜ Sph} (hψ : ConfOnto ψ hWin hWin) (hSψ : ∀ z ∈ points hWin, S (pt z) = pt (ψ z))
    (hS : ∀ w ∈ Hc, ∀ x : Gl γ r F, x.1 = beadPt r i w → (Φ x).1 = beadPt r' i' (S w)) : S pole = pole := by
  by_contra hne
  have hx0 : S (S.symm pole) = pole := S.apply_symm_apply _
  set x := S.symm pole with hx
  have h1 : x ≠ pole := fun e' => hne (by rwa [e'] at hx0)
  have h2 : x ≠ pt 0 := fun e' => by
    rw [e', h.zero H H' hF he hS] at hx0; exact zero_ne_pole hx0
  have hxH : x ∈ Hc := (S_iff hψ hSψ).1 (by rw [hx0]; exact mem_Hc.2 (.inl rfl))
  let X : Gl γ r F := ⟨beadPt r i x, (mem_pts H).2 (.inl ⟨_, bv_mem i.2 hxH h1, rfl⟩)⟩
  have h3 := hS x hxH X rfl
  rw [hx0] at h3
  have h4 : beadPt r' i' pole ∈ pts γ r' F' := by rw [← h3]; exact (Φ X).2
  have h5 : ∀ t : Side, ∃ q : ℝ, 0 < q ∧ x = realPt (t.sign * q) := fun t => by
    obtain ⟨_, ⟨_, ⟨y, -, rfl⟩, rfl⟩, hy⟩ := (h.ray (bank_ray (F := F) H t)).closing H' hF' i'.2 h4
    have h6 : bk H F t y = X := Φ.injective (Subtype.ext (hy.trans h3.symm))
    have h7 : bankVec γ r t y i = x := by
      have : (bk H F t y).1.2.1 i = X.1.2.1 i := by rw [h6]
      exact this.trans (bv_self (r := r) (i := i))
    rcases vec_cases H i.2 t y with ⟨-, h8⟩ | ⟨-, h8⟩ | ⟨-, q, hq, h8, -⟩
    · exact absurd (h7.symm.trans h8) h2
    · exact absurd (h7.symm.trans h8) h1
    · exact ⟨q, hq, h7.symm.trans h8⟩
  obtain ⟨q, hq, h6⟩ := h5 .left
  obtain ⟨q', hq', h7⟩ := h5 .right
  have h8 := real_inj (h6.symm.trans h7)
  simp only [Side.sign] at h8
  linarith

/-- **The beads are carried by dilations.** -/
theorem Mt.dil (h : Mt Φ e) (H : Good γ r) (H' : Good γ r') (hF : Regs F) (hF' : Regs F') {i : {i // (r i).isSome}} {i' : {i // (r' i).isSome}}
    (he : e (.inl i) = .inl i') : ∃ a : ℝ, 0 < a ∧ fieldAt r i = chg γ hWin (mulChart a) (fieldAt r' i') ∧
      ∀ (x : ℝ) (y : Gl γ r F), y.1 = beadPt r i (realPt x) → (Φ y).1 = beadPt r' i' (realPt (a * x)) := by
  obtain ⟨ψ, S, h1, h2, h3, h4⟩ := h.bead he
  obtain ⟨a, ha, h5, h6⟩ := conf_dil h1 h2 (h.zero H H' hF he h4) (h.top H H' hF hF' he h1 h2 h4)
  refine ⟨a, ha, ?_, fun x y hy => by rw [← h6]; exact h4 _ (mem_Hc.2 (.inr ⟨x, by simp, rfl⟩)) y hy⟩
  have hE : EqOn ψ (mulChart a) (points hWin) := h5
  rw [h3]
  refine Lib.N21_2Fin.pullAdd_congr_window _ (fun z hz => hE hz) fun z hz => ?_
  simp only [corr, hE.deriv hWin.isOpen hz]

/-- **The chains of surfaces are equal.** -/
theorem Mt.chain (h : Mt Φ e) (H : Good γ r) (H' : Good γ r') (hF : Regs F) (hF' : Regs F') : plainBeads γ r = plainBeads γ r' := by
  have a1 := fun i => h.bead_ix H H' hF hF' i
  have a2 := fun i => h.symm.bead_ix H' H hF' hF i
  choose f hf using a1
  choose g hg using a2
  let E : {i // (r i).isSome} ≃ {i // (r' i).isSome} := ⟨f, g, fun i => Sum.inl.inj ((hg _).symm.trans (by rw [← hf, e.symm_apply_apply])),
    fun i => Sum.inl.inj ((hf _).symm.trans (by rw [← hg, e.apply_symm_apply]))⟩
  have hs : ∀ (u : RawChain HField) (m : ℕ), (u.map (Bead.of γ) m).isSome ↔ (u m).isSome := fun u m => by simp [RawChain.map]
  have hl : ∀ (u : RawChain HField) (m : ℕ) (hm : (u.map (Bead.of γ) m).isSome),
      (u.map (Bead.of γ) m).get hm = (lab u m, Bead.of γ (fieldAt u m)) := fun u m hm => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((hs u m).1 hm)
    simp [RawChain.map, lab, fieldAt, hx]
  refine Quotient.sound ⟨((Equiv.subtypeEquivRight fun m => hs r m).trans E).trans (Equiv.subtypeEquivRight fun m => hs r' m).symm, fun m => ?_, fun m m' => ?_⟩
  · rw [hl, hl]
    obtain ⟨a, ha, h1, -⟩ := h.dil H H' hF hF' (hf ⟨m, (hs r m).1 m.2⟩)
    refine ((DBead.mk_eq_iff γ _ _).2 ⟨a, ha, ?_⟩).symm
    exact Prod.ext h1 (funext fun k => k.elim0)
  · rw [hl, hl, hl, hl]
    have k1 := hf ⟨m, (hs r m).1 m.2⟩
    have k2 := hf ⟨m', (hs r m').1 m'.2⟩
    exact ⟨h.order_le H H' hF hF' k1 k2, h.symm.order_le H' H hF' hF (e.symm_apply_eq.2 k1.symm) (e.symm_apply_eq.2 k2.symm)⟩

end Match

end MoT.S27OC
