import MoT.S27GCC

/-!
# Piece 27.G4, part D: no bead is a loop

`Typ F φ`: what is needed of the first pair: regular disks, the natural time, single visits (27.G4v, 29.N2), and no time after which both paths stay above
their values for a while. Then no bead with a point which is visited once is a loop at its opening point (`noLoop`). This is only needed since the
labels of a chain may coincide.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27GC

open MoT.For MoT.Lev MoT.S27F6 MoT.S34J1

variable {γ : ℝ} {m : RawChain (Dec hWin 1)} {F : (s : Side) → Forest γ s} {φ : Side → Pos → Pos} {s : Side} {x : ℝ≥0 → ℝ} {r t : ℝ≥0} {u y : ℝ} {i : ℕ}

/-! ## Heights and passage times -/

theorem lt_circleTime (hx : IsGoodPath x) (h : r ≤ t) (hu : u ∈ Icc 0 (jump x r)) (h1 : u < height x r t) : t < circleTime x r u := by
  by_contra! hle
  have h2 : x (circleTime x r u) = Function.leftLim x r + u := by
    rw [circleTime_eq]; exact pass_value hx (by have := self_eq (x := x) r; linarith [hu.2])
  have h3 := inf_le hx (s := r) (u := circleTime x r u) (t := t) (by rw [circleTime_eq]; exact le_pass hx _ _) hle
  rw [height_after h] at h1
  rcases lt_max_iff.1 h1 with h4 | h4
  · linarith
  · linarith [hu.1]

theorem circleTime_le (h : r ≤ t) (h1 : height x r t < u) : circleTime x r u ≤ t := by
  rw [height_after h] at h1
  have h2 : infOn x r t < Function.leftLim x r + u := by have := (max_lt_iff.1 h1).1; linarith
  obtain ⟨_, ⟨q, hq, rfl⟩, h3⟩ := exists_lt_of_csInf_lt ((nonempty_Icc.2 h).image _) h2
  rw [circleTime_eq]
  exact (pass_le hq.1 h3).trans hq.2

theorem lineTime_value (hx : IsGoodPath x) (hy : 0 ≤ y) : x (lineTime x y) = -y := by
  rw [lineTime_eq]; exact pass_value hx (by rw [hx.zero]; linarith)

theorem lt_lineTime (hx : IsGoodPath x) (hy : 0 ≤ y) (h : lineCoord x t < y) : t < lineTime x y := by
  by_contra! hle
  have h1 := inf_le hx (s := 0) (zero_le (a := lineTime x y)) hle
  rw [lineTime_value hx hy] at h1
  unfold lineCoord at h; linarith

theorem lineTime_le (h : y < lineCoord x t) : lineTime x y ≤ t := by
  have h2 : infOn x 0 t < -y := by unfold lineCoord at h; linarith
  obtain ⟨_, ⟨q, hq, rfl⟩, h3⟩ := exists_lt_of_csInf_lt ((nonempty_Icc.2 (zero_le (a := t))).image _) h2
  rw [lineTime_eq]
  exact (pass_le hq.1 h3).trans hq.2

/-- If the path at `t > a` is below its left limit at `a`, then a circle in progress at `a` or the line has moved on. -/
theorem moved (hx : IsGoodPath x) {a : ℝ≥0} (h1 : x t < Function.leftLim x a) :
    (∃ r ∈ jumps x, r < a ∧ height x r t < height x r a) ∨ lineCoord x a < lineCoord x t := by
  by_contra! hne
  obtain ⟨h2, h3⟩ := hne
  have h4 := hasSum_le (fun r : jumps x => show (if (r : ℝ≥0) < a then height x r a else 0) ≤ height x r t by
    split_ifs with h5
    · exact h2 r r.2 h5
    · exact height_nonneg _ _ _) (MoT.Pf.S27_F5.f5_vertical_left hx a) (hx.vertical t)
  unfold lineCoord at h3
  linarith

/-! ## The bank -/

theorem bank_up {q : RawChain HField} {s : Side} {y' : ℝ} (h : y ≤ y') (h0 : bankVec γ q s y i ≠ pt 0) (h1 : bankVec γ q s y i ≠ pole) :
    bankVec γ q s y' i ≠ pt 0 := by
  have hle : ENNReal.ofReal y ≤ ENNReal.ofReal y' := ENNReal.ofReal_le_ofReal h
  unfold bankVec at h0 h1 ⊢
  by_cases hs : (q i).isSome
  swap
  · rw [ite_eq_right hs] at h0; exact absurd rfl h0
  rw [ite_eq_left hs] at h0 h1 ⊢
  by_cases k0 : ENNReal.ofReal y ≤ bankPos γ q s i 0
  · rw [ite_eq_left k0] at h0; exact absurd rfl h0
  rw [ite_eq_right k0] at h0 h1
  rw [ite_eq_right fun k => k0 (hle.trans k)]
  by_cases k1 : ∃ x > 0, ENNReal.ofReal y' ≤ bankPos γ q s i x
  swap
  · rw [ite_eq_right k1]; exact fun e => OnePoint.coe_ne_infty _ e.symm
  obtain ⟨x, hx, hx'⟩ := k1
  rw [ite_eq_left ⟨x, hx, hle.trans hx'⟩] at h0
  rw [ite_eq_left ⟨x, hx, hx'⟩]
  set S := {x | 0 < x ∧ ENNReal.ofReal y ≤ bankPos γ q s i x} with hS
  set S' := {x | 0 < x ∧ ENNReal.ofReal y' ≤ bankPos γ q s i x} with hS'
  have hb : BddBelow S := ⟨0, fun z hz => hz.1.le⟩
  have h2 : 0 ≤ sInf S := Real.sInf_nonneg fun z hz => hz.1.le
  have h3 : sInf S ≠ 0 := fun e => h0 (by rw [e, mul_zero]; exact congrArg pt Complex.ofReal_zero)
  have h4 : sInf S ≤ sInf S' := csInf_le_csInf hb ⟨x, hx, hx'⟩ fun z hz => ⟨hz.1, hle.trans hz.2⟩
  have h5 : 0 < sInf S' := (lt_of_le_of_ne h2 (Ne.symm h3)).trans_le h4
  intro e
  have e1 : s.sign * sInf S' = 0 := by
    have : ((s.sign * sInf S' : ℝ) : ℂ) = 0 := OnePoint.coe_injective e
    exact_mod_cast this
  rcases mul_eq_zero.1 e1 with e2 | e2
  · cases s <;> simp [Side.sign] at e2
  · exact h5.ne' e2

/-! ## The first pair -/

/-- What is needed of the first pair and its gluing map. -/
structure Typ (F : (s : Side) → Forest γ s) (φ : Side → Pos → Pos) : Prop where
  reg : ∀ s, Reg (F s)
  full : ∀ s, ∀ v ∈ jumps (F s).path, Full2 γ ((F s).disk v).rep
  timed : ∀ s, (F s).Timed
  root : ∀ s, ∀ v ∈ jumps (F s).path, ∀ t, cc F φ t = cc F φ v → t = v ∨ t = circleTime (F s).path v 0
  circ : ∀ s, ∀ v ∈ jumps (F s).path, ∀ᵐ u ∂volume.restrict (Ioo 0 (jump (F s).path v)), ∀ t, cc F φ t = cc F φ (circleTime (F s).path v u) →
    t = circleTime (F s).path v u
  line : ∀ s, ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), ∀ t, cc F φ t = cc F φ (lineTime (F s).path y) → t = lineTime (F s).path y
  bubble : ∀ a b : ℝ≥0, a < b → ∃ s, ∃ t ∈ Ioo a b, (F s).path t < Function.leftLim (F s).path a

theorem reg_sub {F : Forest γ s} (H : Reg F) (hr : r ∈ jumps F.path) : closedDisk F r ⊆ filled F := by
  rw [filled_eq H]; exact fun p hp => Or.inr (mem_iUnion₂.2 ⟨r, hr, hp⟩)

/-- **No bead with a point which is visited once is a loop at its opening point.** -/
theorem noLoop (W : Welding γ m F φ) (T : Typ F φ) : NoLoop m (cc F φ) := by
  intro i A t1 H hR1
  have R := run_of W fun s => (T.reg s).path
  obtain ⟨θ, hc, hm, h0, h1, h2, h4, h3⟩ := R.chord i
  obtain ⟨p0, p1, -⟩ := H.par R hc hm h0 h1 h2 h3
  have hn : ∀ v, 0 ≤ θ v := fun v => h0 ▸ hm (zero_le (a := v))
  have hR0 : Rn m i 0 = pt 0 := by rw [← h0, ← h3, R.zero]; rfl
  have off : ∀ t, θ t = 0 ∨ θ t = 1 → (cc F φ t).2.1 i = pt 0 := fun t ht => by
    rw [h3]; rcases ht with e | e <;> rw [e]
    · exact hR0
    · exact hR1
  -- the opening time
  set Z : Set ℝ≥0 := {t | 0 < θ t} with hZ
  set a := sInf Z with ha
  have hat : a ≤ t1 := csInf_le (OrderBot.bddBelow _) p0
  have ha0 : θ a = 0 := by
    by_contra hne
    have h5 : 0 < θ a := lt_of_le_of_ne (hn a) (Ne.symm hne)
    have h6 : 0 < a := pos_iff_ne_zero.2 fun e => hne (by rw [e, h0])
    obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds ((hc.tendsto a).eventually (lt_mem_nhds h5)) ⟨0, h6⟩
    obtain ⟨b, hb1, hb2⟩ := exists_between hl
    exact (csInf_le (OrderBot.bddBelow _) (show b ∈ Z from hsub ⟨hb1, hb2.le⟩)).not_gt hb2
  have hlt : a < t1 := lt_of_le_of_ne hat fun e => by rw [← e, ha0] at p0; exact lt_irrefl _ p0
  have hin : ∀ t, a < t → t ≤ t1 → 0 < θ t ∧ θ t < 1 := fun t h5 h6 => by
    obtain ⟨z, hz, hz'⟩ := exists_lt_of_csInf_lt ⟨t1, p0⟩ h5
    exact ⟨lt_of_lt_of_le hz (hm hz'.le), (hm h6).trans_lt p1⟩
  -- from the opening time on the curve is in the bead
  have hci : Continuous fun v => (cc F φ v).2.1 i := (continuous_apply i).comp ((continuous_fst.comp continuous_snd).comp R.cont)
  have inB : ∀ t, a ≤ t → t < t1 → cc F φ t = beadPt (forget m) i ((cc F φ t).2.1 i) := by
    intro t h5 h6
    have hC : IsClosed {t | cc F φ t = beadPt (forget m) i ((cc F φ t).2.1 i)} := isClosed_eq R.cont ((beadPt_cont _ i).comp hci)
    have hS : {t | (cc F φ t).2.1 i ≠ pt 0 ∧ (cc F φ t).2.1 i ≠ pole} ⊆ {t | cc F φ t = beadPt (forget m) i ((cc F φ t).2.1 i)} :=
      fun t ht => mem_bead (R.maps t) ht.1 ht.2
    refine hC.closure_subset_iff.2 hS ?_
    refine mem_closure_iff_nhds.2 fun O hO => ?_
    obtain ⟨w, hw, hsub⟩ := exists_Ico_subset_of_mem_nhds hO ⟨t1, h6⟩
    obtain ⟨q, hq1, hq2⟩ := exists_between (lt_min hw h6)
    obtain ⟨q', hq3, hq4⟩ := exists_between hq2
    have k1 : θ q < θ q' := h4 _ _ hq3 (hin q (h5.trans_lt hq1) (hq2.le.trans (min_le_right _ _))).1 (hin q (h5.trans_lt hq1) (hq2.le.trans (min_le_right _ _))).2
    obtain ⟨z, hz, hne⟩ := Rn_moves (H.moves R) (hn q) k1 (h1 q')
    obtain ⟨e, he, rfl⟩ := intermediate_value_Icc hq3.le hc.continuousOn hz
    by_contra hno
    have hmaps : MapsTo (fun v => (cc F φ v).2.1 i) (Icc q q') ({pt 0, pole} : Set Sph) := fun v hv => by
      by_contra hv'
      rw [mem_insert_iff, mem_singleton_iff, not_or] at hv'
      exact hno ⟨v, hsub ⟨hq1.le.trans hv.1, hv.2.trans_lt (hq4.trans_le (min_le_left _ _))⟩, hv'⟩
    obtain ⟨p, -, hp⟩ := isPreconnected_Icc.eqOn_const_of_mapsTo (T := ({pt 0, pole} : Set Sph)) (toFinite _).isDiscrete hci.continuousOn hmaps ⟨_, Or.inl rfl⟩
    have e1 : (cc F φ e).2.1 i = p := hp he
    have e2 : (cc F φ q).2.1 i = p := hp ⟨le_rfl, hq3.le⟩
    rw [h3] at e1 e2
    exact hne (e1.trans e2.symm)
  have hca : cc F φ a = beadPt (forget m) i (pt 0) := by rw [inB a le_rfl hlt, off a (Or.inl ha0)]
  -- one of the two paths goes below its value at the opening time
  obtain ⟨s, t, ht, hbel⟩ := T.bubble a t1 hlt
  have hx := (T.reg s).path
  rcases moved hx hbel with ⟨r, hr, hra, hh⟩ | hl
  · -- a circle which is in progress at the opening time
    have g1 := height_mem hx r t
    have g2 := height_mem hx r a
    have hsubI : Ioo (height (F s).path r t) (height (F s).path r a) ⊆ Ioo 0 (jump (F s).path r) := Ioo_subset_Ioo g1.1 g2.2
    obtain ⟨u, hu, -, k1, k2⟩ := pick (p := fun u => u ∈ Ioo (height (F s).path r t) (height (F s).path r a) ∧
        ∀ t, cc F φ t = cc F φ (circleTime (F s).path r u) → t = circleTime (F s).path r u)
      ((ae_restrict_mem measurableSet_Ioo).mp ((ae_restrict_of_ae_restrict_of_subset hsubI (T.circ s r hr)).mono fun u h hu => ⟨hu, h⟩)) hh
      (fun u => (cc F φ (circleTime (F s).path r u)).2.1 i) (fun u u' h h' he => by
        have key : ∀ {u}, u ∈ Ioo (height (F s).path r t) (height (F s).path r a) →
            cc F φ (circleTime (F s).path r u) = beadPt (forget m) i ((cc F φ (circleTime (F s).path r u)).2.1 i) := fun {u} hu =>
          inB _ (lt_circleTime hx hra.le (Ioo_subset_Icc_self (hsubI hu)) hu.2).le ((circleTime_le (hra.le.trans ht.1.le) hu.1).trans_lt ht.2)
        refine (circleTime_anti hx).injOn (Ioo_subset_Icc_self (hsubI h.1)) (Ioo_subset_Icc_self (hsubI h'.1)) (h'.2 _ ?_)
        rw [key h.1, key h'.1]; exact congrArg _ he)
    obtain ⟨j, g, U, G, D⟩ := W.dat hr
    have K := D.cell W hx (reg_sub (T.reg s) hr) ((T.reg s).disk r hr)
    have hu' := Ioo_subset_Icc_self (hsubI hu)
    have hji : i = j := by
      by_contra hne
      rw [K.circ u hu'] at k1 k2
      rcases beadPt_ends (forget m) hne (G ((F s).onCircle r u)) with e | e
      · exact k1 e
      · exact k2 e
    subst hji
    have e1 := K.circ _ ⟨(hsubI hu).1.le.trans (hsubI hu).2.le, le_rfl⟩
    rw [circleTime_top hx hr] at e1
    have e2 : (cc F φ r).2.1 i = pt 0 := off r (Or.inl (le_antisymm (ha0 ▸ hm hra.le) (hn r)))
    rw [e1, beadPt_self] at e2
    rw [e2, ← hca] at e1
    rcases T.root s r hr a e1.symm with e | e
    · exact hra.ne' e
    · exact (lt_circleTime hx hra.le ⟨le_rfl, (hx.up r)⟩ (g1.1.trans_lt hh)).ne e
  · -- the line
    have hy0 := lineCoord_nonneg hx a
    obtain ⟨y, hy, -, k1, k2⟩ := pick (p := fun y => y ∈ Ioo (lineCoord (F s).path a) (lineCoord (F s).path t) ∧
        ∀ t, cc F φ t = cc F φ (lineTime (F s).path y) → t = lineTime (F s).path y)
      ((ae_restrict_mem measurableSet_Ioo).mp ((ae_restrict_of_ae_restrict_of_subset (fun y hy => hy0.trans_lt hy.1) (T.line s)).mono fun u h hu => ⟨hu, h⟩)) hl
      (fun y => (cc F φ (lineTime (F s).path y)).2.1 i) (fun y y' h h' he => by
        have key : ∀ {y}, y ∈ Ioo (lineCoord (F s).path a) (lineCoord (F s).path t) →
            cc F φ (lineTime (F s).path y) = beadPt (forget m) i ((cc F φ (lineTime (F s).path y)).2.1 i) := fun {y} hy =>
          inB _ (lt_lineTime hx (hy0.trans hy.1.le) hy.1).le ((lineTime_le hy.2).trans_lt ht.2)
        have h5 := h'.2 (lineTime (F s).path y) (by rw [key h.1, key h'.1]; exact congrArg _ he)
        have h6 := lineTime_value hx (hy0.trans h.1.1.le)
        rw [h5, lineTime_value hx (hy0.trans h'.1.1.le)] at h6
        linarith)
    have hb : ∀ y, 0 ≤ y → (cc F φ (lineTime (F s).path y)).2.1 i = bankVec γ (forget m) s y i := fun y hy => by
      rw [← cc_side W s]
      exact congrArg (fun P : Pos => P.2.1 i) (W.line s y hy)
    rw [hb y (hy0.trans hy.1.le)] at k1 k2
    obtain ⟨e, he⟩ := h2 H.some
    set y' := max y (lineCoord (F s).path e) + 1 with hy'
    have hyy : y ≤ y' := (le_max_left _ _).trans (by linarith)
    have hy'0 : 0 ≤ y' := (hy0.trans hy.1.le).trans hyy
    have h6 : e < lineTime (F s).path y' := lt_lineTime hx hy'0 (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))
    have h7 : θ (lineTime (F s).path y') = 1 := le_antisymm (h1 _) (he ▸ hm h6.le)
    exact bank_up hyy k1 k2 ((hb y' hy'0).symm.trans (off _ (Or.inr h7)))

end MoT.S27GC
