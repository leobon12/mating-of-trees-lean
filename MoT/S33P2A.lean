import MoT.S31B4C

/-!
# Piece 33.P2, part A: the passage times of a good path (deterministic)

`y ↦ τ_y = lineTime x y` is a nondecreasing right continuous function on the whole line, zero for `y < 0`, with limit infinity. The descent of
a jump `r` lies strictly between `τ_{b-}` and `τ_b`, `b` the line coordinate of `r`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P2

open MoT.Lev

variable {x : ℝ≥0 → ℝ}

theorem below_nonempty (hx : IsGoodPath x) (y : ℝ) : {t | x t < -y}.Nonempty := by
  by_contra h
  refine hx.unbdd ⟨-y, ?_⟩
  rintro _ ⟨t, rfl⟩
  by_contra ht
  exact h ⟨t, not_le.1 ht⟩

theorem lineTime_le {y : ℝ} {t : ℝ≥0} (h : x t < -y) : lineTime x y ≤ t := csInf_le (OrderBot.bddBelow _) h

theorem lineTime_mono (hx : IsGoodPath x) : Monotone (lineTime x) := fun y y' h =>
  csInf_le_csInf (OrderBot.bddBelow _) (below_nonempty hx y') fun t (ht : x t < -y') => show x t < -y by linarith

theorem lineTime_neg (hx : IsGoodPath x) {y : ℝ} (hy : y < 0) : lineTime x y = 0 :=
  le_antisymm (lineTime_le (by rw [hx.zero]; linarith)) zero_le

theorem lineTime_right (hx : IsGoodPath x) (y : ℝ) : ContinuousWithinAt (lineTime x) (Ioi y) y := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with v hv using ha.trans_le (lineTime_mono hx (le_of_lt hv))
  · obtain ⟨t, ht, hta⟩ := exists_lt_of_csInf_lt (below_nonempty hx y) ha
    have ht' : x t < -y := ht
    filter_upwards [Ioo_mem_nhdsGT (show y < -x t by linarith)] with v hv
    exact (lineTime_le (by linarith [hv.2])).trans_lt hta

theorem lineTime_top (hx : IsGoodPath x) : Tendsto (lineTime x) atTop atTop := by
  refine (lineTime_mono hx).tendsto_atTop_atTop fun K => ?_
  obtain ⟨m, hm⟩ := (isBounded_image_of_isCadlag_of_isCompact hx.cadlag (isCompact_Icc (a := (0 : ℝ≥0)) (b := K))).bddBelow
  refine ⟨-m, le_csInf (below_nonempty hx _) fun t ht => ?_⟩
  by_contra h
  have h1 : x t < - -m := ht
  have h2 := hm (mem_image_of_mem x (⟨zero_le, (not_le.1 h).le⟩ : t ∈ Icc 0 K))
  linarith

theorem bdd_below (hx : IsGoodPath x) (t : ℝ≥0) : BddBelow (x '' Icc 0 t) :=
  (isBounded_image_of_isCadlag_of_isCompact hx.cadlag isCompact_Icc).bddBelow

theorem lineCoord_nonneg (hx : IsGoodPath x) (t : ℝ≥0) : 0 ≤ lineCoord x t := by
  have h := csInf_le (bdd_below hx t) (mem_image_of_mem x (⟨le_rfl, zero_le⟩ : (0 : ℝ≥0) ∈ Icc 0 t))
  rw [hx.zero] at h
  exact neg_nonneg.2 h

theorem neg_lineCoord_le (hx : IsGoodPath x) {s t : ℝ≥0} (h : s ≤ t) : -lineCoord x t ≤ x s := by
  rw [lineCoord, neg_neg]
  exact csInf_le (bdd_below hx t) (mem_image_of_mem x ⟨zero_le, h⟩)

/-- Before the line coordinate of `t` all passages are over. -/
theorem lineTime_le_of_lt {t : ℝ≥0} {y : ℝ} (h : y < lineCoord x t) :
    ∃ s ≤ t, x s < -y ∧ lineTime x y ≤ s := by
  have h1 : sInf (x '' Icc 0 t) < -y := by
    have : y < -sInf (x '' Icc 0 t) := h
    linarith
  obtain ⟨_, ⟨s, hs, rfl⟩, h2⟩ := exists_lt_of_csInf_lt ⟨_, mem_image_of_mem x (⟨le_rfl, zero_le⟩ : (0 : ℝ≥0) ∈ Icc 0 t)⟩ h1
  exact ⟨s, hs.2, h2, lineTime_le h2⟩

/-- The passage at the line coordinate of `t` is not before `t`. -/
theorem le_lineTime (hx : IsGoodPath x) (t : ℝ≥0) : t ≤ lineTime x (lineCoord x t) :=
  le_csInf (below_nonempty hx _) fun s (hs : x s < -lineCoord x t) => by
    by_contra h
    exact absurd hs (not_lt.2 (neg_lineCoord_le hx (not_le.1 h).le))

/-- A time whose line coordinate is no jump of `y ↦ τ_y` is a passage time. -/
theorem eq_lineTime (hx : IsGoodPath x) {t : ℝ≥0}
    (h : Function.leftLim (lineTime x) (lineCoord x t) = lineTime x (lineCoord x t)) : t = lineTime x (lineCoord x t) := by
  refine le_antisymm (le_lineTime hx t) (h ▸ ?_)
  refine le_of_tendsto ((lineTime_mono hx).tendsto_leftLim _) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨s, hs, -, h2⟩ := lineTime_le_of_lt hy
  exact h2.trans hs

/-- **The descent of a jump** lies over its line coordinate, strictly inside. -/
theorem jump_inside (hx : IsGoodPath x) {r : ℝ≥0} (hr : r ∈ jumps x) :
    (∀ y < lineCoord x r, lineTime x y < r) ∧ r ≤ circleTime x r 0 ∧ circleTime x r 0 < lineTime x (lineCoord x r) := by
  have hj : Function.leftLim x r < x r := sub_pos.1 hr
  have hr0 : 0 < r := by
    refine pos_iff_ne_zero.2 fun h0 => hj.ne ?_
    have : 𝓝[<] r = ⊥ := by
      rw [h0]
      have : Iio (0 : ℝ≥0) = ∅ := by ext; simp
      rw [this, nhdsWithin_empty]
    exact leftLim_eq_of_eq_bot _ this
  have hne : (x '' Ico 0 r).Nonempty := ⟨_, mem_image_of_mem x ⟨le_rfl, hr0⟩⟩
  have hbd : BddBelow (x '' Ico 0 r) := (bdd_below hx r).mono (image_mono Ico_subset_Icc_self)
  have hst := hx.strict r hr 0 hr0
  -- the infimum up to `r` is the one before `r`
  have hinf : sInf (x '' Icc 0 r) = sInf (x '' Ico 0 r) := by
    refine le_antisymm (csInf_le_csInf (bdd_below hx r) hne (image_mono Ico_subset_Icc_self)) (le_csInf (hne.mono (image_mono Ico_subset_Icc_self)) ?_)
    rintro _ ⟨s, hs, rfl⟩
    rcases hs.2.lt_or_eq with h | h
    · exact csInf_le hbd (mem_image_of_mem x ⟨hs.1, h⟩)
    · rw [h]; exact (hst.trans hj).le
  have hb : -lineCoord x r = sInf (x '' Ico 0 r) := by rw [lineCoord, neg_neg, infOn, hinf]
  refine ⟨fun y hy => ?_, ?_, ?_⟩
  · obtain ⟨_, ⟨s, hs, rfl⟩, h2⟩ := exists_lt_of_csInf_lt hne (show sInf (x '' Ico 0 r) < -y by rw [← hb]; linarith)
    exact (lineTime_le h2).trans_lt hs.2
  · have : {t | r ≤ t ∧ x t < Function.leftLim x r + 0}.Nonempty := by
      by_contra h
      obtain ⟨m, hm⟩ := bdd_below hx r
      refine hx.unbdd ⟨min m (Function.leftLim x r), ?_⟩
      rintro _ ⟨t, rfl⟩
      rcases le_total t r with h1 | h1
      · exact (min_le_left _ _).trans (hm (mem_image_of_mem x ⟨zero_le, h1⟩))
      · refine (min_le_right _ _).trans (not_lt.1 fun h2 => h ⟨t, h1, by rwa [add_zero]⟩)
    exact le_csInf this fun t ht => ht.1
  · rw [← hb] at hst
    have hB := le_lineTime hx r
    set τ := lineTime x (lineCoord x r) with hτ
    obtain ⟨hv, -, -⟩ := S31B4.line_time hx (lineCoord_nonneg hx r)
    rw [← hτ] at hv
    -- just before `τ` the path is below `x_{r-}` as there is no downward jump
    have hrτ : r < τ := hB.lt_of_ne fun h => by
      rw [← h] at hv; rw [hv] at hj; linarith
    have hl : Function.leftLim x τ < Function.leftLim x r := by
      have := hx.up τ
      rw [jump] at this
      linarith
    have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨r, hrτ⟩
    obtain ⟨t, ht, ht'⟩ := (((hx.cadlag.tendsto_nhdsLT_leftLim τ).eventually_lt_const hl).and (Ioo_mem_nhdsLT hrτ)).exists
    exact lt_of_le_of_lt (csInf_le (OrderBot.bddBelow _) ⟨ht'.1.le, by rwa [add_zero]⟩) ht'.2

end MoT.S33P2
