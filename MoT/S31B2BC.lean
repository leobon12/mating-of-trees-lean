import MoT.Sk33Def

/-!
# Piece 31.B2b, part C: one side on one sample (deterministic)

`(r, F)` and `(r', F')` are two exterior chains with forests which both have the properties `SideShape` of 33.P3c, and the process `Y'` of the second is
`Y_{u+·} - Y_u`. The starting time of a circle is the limit of its passages, and these are read from the process (`circle_pass`). So a circle of the second
side is a circle of the first one which starts after `u`, at the time shifted by `u` (`Two.start`), and conversely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B2B

open MoT.Lev MoT.For MoT.Zip MoT.Sk33

variable {γ : ℝ} {e : Side}

/-! ## The passages of a circle near its root -/

theorem circle_near {x : ℝ≥0 → ℝ} (hx : IsGoodPath x) {v : ℝ≥0} (hv : v ∈ jumps x) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Ioo 0 δ, v < circleTime x v (Lev.jump x v - z) ∧ circleTime x v (Lev.jump x v - z) ≤ v + ε := by
  obtain ⟨_, ⟨t, ht, rfl⟩, h1⟩ := exists_lt_of_csInf_lt ⟨_, mem_image_of_mem x (left_mem_Icc.2 le_self_add)⟩ (hx.fall v hv ε hε)
  refine ⟨x v - x t, sub_pos.2 h1, fun z hz => ?_⟩
  have e1 : Function.leftLim x v + (Lev.jump x v - z) = x v - z := by unfold Lev.jump; ring
  have hm : t ∈ {t | v ≤ t ∧ x t < Function.leftLim x v + (Lev.jump x v - z)} := ⟨ht.1, by rw [e1]; linarith [hz.2]⟩
  refine ⟨?_, (csInf_le (OrderBot.bddBelow _) hm).trans ht.2⟩
  have h2 : ∀ᶠ s in 𝓝[>] v, x v - z < x s := (hx.cadlag.isRightContinuous v).eventually (lt_mem_nhds (by linarith [hz.1]))
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
  refine (show v < b from hb).trans_le (le_csInf ⟨t, hm⟩ fun s hs => ?_)
  by_contra hlt
  have h3 := hs.2
  rw [e1] at h3
  rcases hs.1.eq_or_lt with h4 | h4
  · rw [← h4] at h3; linarith [hz.1]
  · exact lt_asymm h3 (hb' ⟨h4, not_le.1 hlt⟩)

/-- Something which holds for almost every height holds arbitrarily near to the root. -/
theorem exists_near {p : ℝ → Prop} {l δ : ℝ} (hl : 0 < l) (hδ : 0 < δ) (h : ∀ᵐ z ∂volume.restrict (Ioo 0 l), p z) :
    ∃ z ∈ Ioo 0 l, z < δ ∧ p z := by
  by_contra hne
  push Not at hne
  have h1 := (ae_restrict_iff' measurableSet_Ioo).1 h
  have h2 : volume (Ioo 0 (min l δ)) = 0 := by
    refine measure_mono_null (fun z hz => ?_) h1
    have h3 := lt_min_iff.1 hz.2
    exact fun h4 => hne z ⟨hz.1, h3.1⟩ h3.2 (h4 ⟨hz.1, h3.1⟩)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
  linarith [lt_min hl hδ]

/-! ## The last bank of a completed bead -/

section Bead
variable {r : RawChain HField} {F : Forest γ e}

theorem bead_time_pos (S : SideShape γ e r F) {i : ℕ} (hi : (r i).isSome) : 0 < lineTime F.path (gluedEnd γ e r i) := by
  refine pos_iff_ne_zero.2 fun h => ?_
  obtain ⟨h1, h2⟩ := S.bead_jump i hi
  rw [h, Lev.jump, leftLim_eq_of_eq_bot _ (by simp), sub_self] at h1
  linarith

theorem circle_time_pos (S : SideShape γ e r F) {v : ℝ≥0} (hv : v ∈ jumps F.path) : 0 < circleTime F.path v 0 := by
  refine pos_iff_ne_zero.2 fun h => ?_
  have h1 := S.circle_jump v hv
  have h2 : 0 < Lev.jump F.path v := hv
  rw [h, Lev.jump, leftLim_eq_of_eq_bot _ (by simp), sub_self] at h1
  linarith

/-- The real banks of the beads completed by the time `t`, as a sum over all indices. -/
def bankAt (γ : ℝ) (e : Side) (r : RawChain HField) (F : Forest γ e) (t : ℝ≥0) (j : ℕ) : ℝ :=
  if (r j).isSome ∧ lineTime F.path (gluedEnd γ e r j) ≤ t then bankD γ e (fieldAt r j) else 0

theorem bankAt_nonneg (t : ℝ≥0) (j : ℕ) : 0 ≤ bankAt γ e r F t j := by
  unfold bankAt; split_ifs
  exacts [ENNReal.toReal_nonneg, le_rfl]

theorem sum_bank (S : SideShape γ e r F) (t : ℝ≥0) : HasSum (bankAt γ e r F t) (-infOn (sideProc γ e r F) 0 t) := by
  have h := S.removed t
  have h1 := (hasSum_subtype_iff_indicator (s := {i | (r i).isSome ∧ lineTime F.path (gluedEnd γ e r i) ≤ t})
    (f := fun i => bankD γ e (fieldAt r i))).1 h
  refine h1.congr_fun fun j => ?_
  unfold bankAt
  by_cases hj : (r j).isSome ∧ lineTime F.path (gluedEnd γ e r j) ≤ t
  · rw [ite_eq_left hj]
    exact (indicator_of_mem (s := {i | (r i).isSome ∧ lineTime F.path (gluedEnd γ e r i) ≤ t}) hj fun i => bankD γ e (fieldAt r i)).symm
  · rw [ite_eq_right hj]
    exact (indicator_of_notMem (s := {i | (r i).isSome ∧ lineTime F.path (gluedEnd γ e r i) ≤ t}) hj fun i => bankD γ e (fieldAt r i)).symm

variable {i : ℕ}

theorem inf_at (S : SideShape γ e r F) (hi : (r i).isSome) :
    infOn (sideProc γ e r F) 0 (lineTime F.path (gluedEnd γ e r i)) = sideProc γ e r F (lineTime F.path (gluedEnd γ e r i)) := by
  refine IsLeast.csInf_eq ⟨⟨_, ⟨bot_le, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  rcases hw.2.eq_or_lt with h | h
  · rw [h]
  · exact (S.bead_min i hi w h).le

theorem inf_le (S : SideShape γ e r F) (hi : (r i).isSome) {w t : ℝ≥0} (hwt : w ≤ t) (ht : t < lineTime F.path (gluedEnd γ e r i)) :
    infOn (sideProc γ e r F) 0 t ≤ sideProc γ e r F w :=
  csInf_le ⟨_, by rintro _ ⟨s, hs, rfl⟩; exact (S.bead_min i hi s (hs.2.trans_lt ht)).le⟩ ⟨w, ⟨bot_le, hwt⟩, rfl⟩

/-- Before the time of a bead the process stays above its final value plus the real bank. -/
theorem bead_gap (S : SideShape γ e r F) (hi : (r i).isSome) {w : ℝ≥0} (hw : w < lineTime F.path (gluedEnd γ e r i)) :
    sideProc γ e r F (lineTime F.path (gluedEnd γ e r i)) + bankD γ e (fieldAt r i) ≤ sideProc γ e r F w := by
  set T := lineTime F.path (gluedEnd γ e r i) with hT
  have h1 := sum_bank S T
  rw [hT, inf_at S hi, ← hT] at h1
  have h2 := (sum_bank S w).add (hasSum_ite_eq i (bankD γ e (fieldAt r i)))
  have h3 := hasSum_le (fun j => ?_) h2 h1
  · linarith [inf_le S hi le_rfl hw]
  · by_cases hj : j = i
    · subst hj
      have e1 : bankAt γ e r F w j = 0 := ite_eq_right fun h => not_lt.2 h.2 hw
      have e2 : bankAt γ e r F T j = bankD γ e (fieldAt r j) := ite_eq_left ⟨hi, le_rfl⟩
      simp [e1, e2]
    · rw [ite_eq_right hj, add_zero]
      unfold bankAt
      by_cases h : (r j).isSome ∧ lineTime F.path (gluedEnd γ e r j) ≤ w
      · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.trans hw.le⟩]
      · rw [ite_eq_right h]; exact bankAt_nonneg T j

/-- **The real bank of a bead** is the old minimum minus the value at its time. -/
theorem bead_bank (S : SideShape γ e r F) (hi : (r i).isSome) :
    sInf (sideProc γ e r F '' Ico 0 (lineTime F.path (gluedEnd γ e r i))) =
      sideProc γ e r F (lineTime F.path (gluedEnd γ e r i)) + bankD γ e (fieldAt r i) := by
  have hT0 := bead_time_pos S hi
  set T := lineTime F.path (gluedEnd γ e r i) with hT
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_csInf ⟨_, mem_image_of_mem _ ⟨le_rfl, hT0⟩⟩ ?_)
  · have h1 := sum_bank S T
    rw [hT, inf_at S hi, ← hT] at h1
    obtain ⟨A, hA⟩ := ((h1.eventually (lt_mem_nhds (show -sideProc γ e r F T - ε < _ by linarith))).and (eventually_ge_atTop {i})).exists
    have hiA : i ∈ A := hA.2 (Finset.mem_singleton_self i)
    set B := (A.erase i).filter fun j => (r j).isSome ∧ lineTime F.path (gluedEnd γ e r j) ≤ T with hB
    set w : ℝ≥0 := B.sup fun j => lineTime F.path (gluedEnd γ e r j) with hw
    have hwT : w < T := (Finset.sup_lt_iff hT0).2 fun j hj => by
      obtain ⟨h2, h3, h4⟩ := Finset.mem_filter.1 hj
      exact lt_of_le_of_ne h4 fun h5 => Finset.ne_of_mem_erase h2 (S.bead_inj j i h3 hi h5)
    have h2 : ∑ j ∈ A, bankAt γ e r F T j ≤ bankD γ e (fieldAt r i) + ∑ j ∈ A.erase i, bankAt γ e r F w j := by
      rw [← Finset.add_sum_erase _ _ hiA]
      refine add_le_add (ite_eq_left (show (r i).isSome ∧ T ≤ T from ⟨hi, le_rfl⟩)).le (Finset.sum_le_sum fun j hj => ?_)
      by_cases h : (r j).isSome ∧ lineTime F.path (gluedEnd γ e r j) ≤ T
      · have h3 : j ∈ B := Finset.mem_filter.2 ⟨hj, h⟩
        unfold bankAt
        rw [ite_eq_left h, ite_eq_left ⟨h.1, Finset.le_sup (f := fun j => lineTime F.path (gluedEnd γ e r j)) h3⟩]
      · exact (ite_eq_right h).le.trans (bankAt_nonneg w j)
    have h3 := sum_le_hasSum (A.erase i) (fun j _ => bankAt_nonneg w j) (sum_bank S w)
    have h4 : infOn (sideProc γ e r F) 0 w < sideProc γ e r F T + bankD γ e (fieldAt r i) + ε := by linarith [hA.1]
    obtain ⟨_, ⟨s, hs, rfl⟩, h5⟩ := exists_lt_of_csInf_lt ⟨_, mem_image_of_mem _ (left_mem_Icc.2 bot_le)⟩ h4
    have hb : BddBelow (sideProc γ e r F '' Ico 0 T) := ⟨sideProc γ e r F T, by
      rintro _ ⟨q, hq, rfl⟩
      exact (S.bead_min i hi q hq.2).le⟩
    exact (csInf_le hb (mem_image_of_mem _ (⟨bot_le, hs.2.trans_lt hwT⟩ : s ∈ Ico 0 T))).trans h5.le
  · rintro _ ⟨w, hw, rfl⟩
    exact bead_gap S hi hw.2

end Bead

/-! ## Two sides, the second one shifted -/

/-- An entry of the list of a side. -/
def Entry (r : RawChain HField) (F : Forest γ e) (T : ℝ≥0) (q : ℝ × RDisk γ) : Prop :=
  (∃ v ∈ jumps F.path, circleTime F.path v 0 = T ∧ (Lev.jump F.path v, F.disk v) = q) ∨
    ∃ i, (r i).isSome ∧ lineTime F.path (gluedEnd γ e r i) = T ∧ (perim γ (fieldAt r i), RDisk.mk γ (fieldAt r i)) = q

/-- What is used of the two sides. -/
structure Two (r r' : RawChain HField) (F F' : Forest γ e) (u : ℝ≥0) : Prop where
  S : SideShape γ e r F
  S' : SideShape γ e r' F'
  good : IsGoodPath F.path
  good' : IsGoodPath F'.path
  bank : ∀ i, (r' i).isSome → 0 < bankD γ e (fieldAt r' i)
  proc : ∀ t, sideProc γ e r' F' t = sideProc γ e r F (u + t) - sideProc γ e r F u
  fwd : ∀ T q, Entry r' F' T q → Entry r F (u + T) q
  bwd : ∀ T q, 0 < T → Entry r F (u + T) q → Entry r' F' T q

variable {r r' : RawChain HField} {F F' : Forest γ e} {u : ℝ≥0}

/-- The last time before `T` at which `Y` is below `Y_T + z`. -/
def lastBelow (Y : ℝ≥0 → ℝ) (T : ℝ≥0) (z : ℝ) : ℝ≥0 := sSup {w | w < T ∧ Y w < Y T + z}

theorem below_bdd (Y : ℝ≥0 → ℝ) (T : ℝ≥0) (z : ℝ) : BddAbove {w | w < T ∧ Y w < Y T + z} := ⟨T, fun _ hw => hw.1.le⟩

theorem lastBelow_shift {Y Y' : ℝ≥0 → ℝ} (h : ∀ t, Y' t = Y (u + t) - Y u) {T : ℝ≥0} {z : ℝ} (hu : u < lastBelow Y (u + T) z) :
    lastBelow Y (u + T) z = u + lastBelow Y' T z := by
  have key : ∀ w, (w < T ∧ Y' w < Y' T + z) ↔ (u + w < u + T ∧ Y (u + w) < Y (u + T) + z) := fun w => by
    rw [h, h]
    refine and_congr (add_lt_add_iff_left u).symm ⟨fun h1 => by linarith, fun h1 => by linarith⟩
  apply le_antisymm
  · refine csSup_le' fun s hs => ?_
    rcases le_total s u with h1 | h1
    · exact h1.trans le_self_add
    · have e1 : u + (s - u) = s := add_tsub_cancel_of_le h1
      rw [← e1] at hs
      calc s = u + (s - u) := e1.symm
        _ ≤ _ := add_le_add_right (le_csSup (below_bdd Y' T z) ((key _).2 hs)) u
  · have h1 : lastBelow Y' T z ≤ lastBelow Y (u + T) z - u := csSup_le' fun w hw =>
      le_tsub_of_add_le_left (le_csSup (below_bdd Y (u + T) z) ((key w).1 hw))
    calc u + lastBelow Y' T z ≤ u + (lastBelow Y (u + T) z - u) := add_le_add_right h1 u
      _ = _ := add_tsub_cancel_of_le hu.le

namespace Two

variable (H : Two r r' F F' u) {v v' T : ℝ≥0}
include H

/-- A circle which begins before `u` is a new minimum after `u`. -/
theorem old_min (hv : v ∈ jumps F.path) (hT : circleTime F.path v 0 = u + T) (hvu : v < u) {w : ℝ≥0} (hw : w < T) :
    sideProc γ e r' F' T < sideProc γ e r' F' w := by
  obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ v + ε < u := by
    obtain ⟨m, h1, h2⟩ := exists_between hvu
    exact ⟨m - v, tsub_pos_of_lt h1, by rwa [add_tsub_cancel_of_le h1.le]⟩
  obtain ⟨δ, hδ, h1⟩ := circle_near H.good hv hε
  obtain ⟨z, hz, hzδ, h2⟩ := exists_near hv hδ (H.S.circle_pass v hv)
  have h3 := (h1 z ⟨hz.1, hzδ⟩).2
  rw [h2, hT] at h3
  have h4 : ¬ sideProc γ e r F (u + w) < sideProc γ e r F (u + T) + z := fun h5 => by
    have h6 := le_csSup (below_bdd _ _ _) (show u + w ∈ {w | w < u + T ∧ sideProc γ e r F w < sideProc γ e r F (u + T) + z} from
      ⟨by gcongr, h5⟩)
    exact absurd ((le_self_add.trans h6).trans h3) (not_le.2 hε')
  rw [H.proc, H.proc]
  linarith [not_lt.1 h4, hz.1]

/-- **The starting time.** Two circles with the same time and size, the first one from `u` on. -/
theorem start (hv : v ∈ jumps F.path) (hv' : v' ∈ jumps F'.path) (hT : circleTime F.path v 0 = u + circleTime F'.path v' 0)
    (hl : Lev.jump F.path v = Lev.jump F'.path v') (hu : u ≤ v) : v = u + v' := by
  have key : ∀ ε : ℝ≥0, 0 < ε → v ≤ u + v' + ε ∧ u + v' ≤ v + ε := fun ε hε => by
    obtain ⟨δ, hδ, h1⟩ := circle_near H.good hv hε
    obtain ⟨δ', hδ', h1'⟩ := circle_near H.good' hv' hε
    obtain ⟨z, hz, hzδ, h2, h2'⟩ := exists_near hv (lt_min hδ hδ') ((H.S.circle_pass v hv).and (hl ▸ H.S'.circle_pass v' hv'))
    obtain ⟨a1, a2⟩ := h1 z ⟨hz.1, hzδ.trans_le (min_le_left _ _)⟩
    obtain ⟨b1, b2⟩ := h1' z ⟨hz.1, hzδ.trans_le (min_le_right _ _)⟩
    have h3 : circleTime F.path v (Lev.jump F.path v - z) = u + circleTime F'.path v' (Lev.jump F'.path v' - z) := by
      rw [h2, ← hl, h2', hT]
      refine lastBelow_shift H.proc ?_
      have := hu.trans_lt a1
      rwa [h2, hT] at this
    constructor
    · calc v ≤ _ := a1.le
        _ = _ := h3
        _ ≤ u + (v' + ε) := add_le_add_right b2 u
        _ = _ := (add_assoc _ _ _).symm
    · calc u + v' ≤ u + _ := add_le_add_right b1.le u
        _ = _ := h3.symm
        _ ≤ _ := a2
  exact le_antisymm (le_of_forall_pos_le_add fun ε hε => (key ε hε).1) (le_of_forall_pos_le_add fun ε hε => (key ε hε).2)

/-- Every circle of the second side is one of the first side. -/
theorem down (hv' : v' ∈ jumps F'.path) :
    u + v' ∈ jumps F.path ∧ Lev.jump F.path (u + v') = Lev.jump F'.path v' ∧ F.disk (u + v') = F'.disk v' := by
  obtain ⟨w, hw, hw'⟩ := H.S'.circle_min v' hv'
  rcases H.fwd _ _ (.inl ⟨v', hv', rfl, rfl⟩) with ⟨v, hv, hT, hq⟩ | ⟨i, hi, hT, -⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hq
    have hu : u ≤ v := by
      by_contra hlt
      exact absurd hw' (not_le.2 (H.old_min hv hT (not_le.1 hlt) hw))
    have := H.start hv hv' hT h1 hu
    subst this
    exact ⟨hv, h1, h2⟩
  · have h1 := H.S.bead_min i hi (u + w) (by rw [hT]; gcongr)
    rw [hT] at h1
    rw [H.proc, H.proc] at hw'
    linarith

/-- Every circle of the first side which begins after `u` is one of the second side. -/
theorem up (hv : v ∈ jumps F.path) (hu : u < v) : ∃ v' ∈ jumps F'.path, v = u + v' := by
  obtain ⟨δ, hδ, h1⟩ := circle_near H.good hv one_pos
  have hT : u < circleTime F.path v 0 := by
    obtain ⟨z, hz, hzδ, h2⟩ := exists_near hv hδ (H.S.circle_pass v hv)
    refine (hu.trans (h1 z ⟨hz.1, hzδ⟩).1).trans_le ?_
    rw [h2]; exact csSup_le' fun w hw => hw.1.le
  obtain ⟨T, hT'⟩ : ∃ T, circleTime F.path v 0 = u + T := ⟨_, (add_tsub_cancel_of_le hT.le).symm⟩
  have hT0 : 0 < T := by rw [hT'] at hT; exact pos_of_lt_add_right hT
  rcases H.bwd T _ hT0 (.inl ⟨v, hv, hT', rfl⟩) with ⟨v', hv', h2, h3⟩ | ⟨i, hi, h2, -⟩
  · exact ⟨v', hv', H.start hv hv' (by rw [h2, hT']) (Prod.mk.inj h3).1.symm hu.le⟩
  · exfalso
    obtain ⟨z, hz, hzδ, h3⟩ := exists_near hv (lt_min hδ (H.bank i hi)) (H.S.circle_pass v hv)
    have h4 := hu.trans (h1 z ⟨hz.1, hzδ.trans_le (min_le_left _ _)⟩).1
    rw [h3, hT'] at h4
    obtain ⟨w, ⟨hw, hw'⟩, huw⟩ := exists_lt_of_lt_csSup' h4
    obtain ⟨s, rfl⟩ : ∃ s, w = u + s := ⟨_, (add_tsub_cancel_of_le huw.le).symm⟩
    have h5 := bead_gap H.S' hi (w := s) (by rw [h2]; exact lt_of_add_lt_add_left hw)
    rw [h2, H.proc, H.proc] at h5
    linarith [hzδ.trans_le (min_le_right _ _)]

end Two

end MoT.S31B2B
