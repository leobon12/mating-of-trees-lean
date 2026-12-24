import MoT.S32L6CDef
import MoT.LevBasic

/-!
# 32.L6c, part E: the reversed excursion is cadlag, and stays away from zero before its end
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L6C

open MoT.Lev

variable {y : ℝ≥0 → ℝ}

theorem leftLim_left (hy : IsCadlag y) (t : ℝ≥0) : Tendsto (Function.leftLim y) (𝓝[<] t) (𝓝 (Function.leftLim y t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have h := (hy.tendsto_nhdsLT_leftLim t) (Metric.closedBall_mem_nhds _ (half_pos hε))
  obtain ⟨a, ha, h1⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (pos_iff_ne_zero.2 ht)).1 h
  filter_upwards [Ioo_mem_nhdsLT ha] with u hu
  have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, hu.1⟩
  have h2 : Function.leftLim y u ∈ Metric.closedBall (Function.leftLim y t) (ε / 2) := by
    refine Metric.isClosed_closedBall.mem_of_tendsto (hy.tendsto_nhdsLT_leftLim u) ?_
    filter_upwards [Ioo_mem_nhdsLT hu.1] with w hw
    exact h1 ⟨hw.1, hw.2.trans hu.2⟩
  exact (Metric.mem_closedBall.1 h2).trans_lt (half_lt_self hε)

theorem leftLim_right (hy : IsCadlag y) (t : ℝ≥0) : Tendsto (Function.leftLim y) (𝓝[>] t) (𝓝 (y t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h := (hy.1 t).tendsto (Metric.closedBall_mem_nhds _ (half_pos hε))
  obtain ⟨a, ha, h1⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one t)).1 h
  filter_upwards [Ioo_mem_nhdsGT ha] with u hu
  have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨t, hu.1⟩
  have h2 : Function.leftLim y u ∈ Metric.closedBall (y t) (ε / 2) := by
    refine Metric.isClosed_closedBall.mem_of_tendsto (hy.tendsto_nhdsLT_leftLim u) ?_
    filter_upwards [Ioo_mem_nhdsLT hu.1] with w hw
    exact h1 ⟨hw.1, hw.2.trans hu.2⟩
  exact (Metric.mem_closedBall.1 h2).trans_lt (half_lt_self hε)

/-- The path on `(L,T)` read back from `T`. -/
def back (y : ℝ≥0 → ℝ) (L T s : ℝ≥0) : ℝ := if s < T - L then Function.leftLim y (T - s) - y L else 0

theorem back_cadlag (hy : IsCadlag y) (L T : ℝ≥0) : IsCadlag (back y L T) where
  isRightContinuous s := by
    show Tendsto _ (𝓝[>] s) (𝓝 _)
    by_cases hs : s < T - L
    · have e : back y L T s = Function.leftLim y (T - s) - y L := ite_eq_left hs
      have hc : Tendsto (fun x => T - x) (𝓝[>] s) (𝓝[<] (T - s)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const.sub continuous_id).tendsto s).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT hs] with x hx
        exact tsub_lt_tsub_left_of_le (hx.2.le.trans tsub_le_self) hx.1
      rw [e]
      refine (((leftLim_left hy (T - s)).comp hc).sub_const (y L)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hs] with x hx
      exact (ite_eq_left hx.2).symm
    · have e : back y L T s = 0 := ite_eq_right hs
      rw [e]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (ite_eq_right (not_lt.2 ((not_lt.1 hs).trans (le_of_lt hx)))).symm
  tendsto_nhdsLT s := by
    by_cases hs : s ≤ T - L
    · refine ⟨y (T - s) - y L, ?_⟩
      have hc : Tendsto (fun x => T - x) (𝓝[<] s) (𝓝[>] (T - s)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const.sub continuous_id).tendsto s).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact tsub_lt_tsub_left_of_le (hs.trans tsub_le_self) hx
      refine (((leftLim_right hy (T - s)).comp hc).sub_const (y L)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (ite_eq_left (lt_of_lt_of_le hx hs)).symm
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT (not_le.1 hs)] with x hx
      exact (ite_eq_right (not_lt.2 hx.1.le)).symm

/-- On a compact part of the gap the left limits stay above the starting value. -/
theorem lower_bound (hy : IsCadlag y) {L T s : ℝ≥0} (h1 : ∀ t ∈ Ioo L T, y L < y t) (h2 : y L < Function.leftLim y T)
    (h3 : ∀ t, jump y t ≤ 0) (hs : L < s) : ∃ e : ℝ, 0 < e ∧ ∀ u ∈ Icc s T, e ≤ Function.leftLim y u - y L := by
  refine (isCompact_Icc (a := s) (b := T)).induction_on (p := fun S => ∃ e : ℝ, 0 < e ∧ ∀ u ∈ S, e ≤ Function.leftLim y u - y L)
    ⟨1, one_pos, by simp⟩ (fun A B hAB ⟨e, he, h⟩ => ⟨e, he, fun u hu => h u (hAB hu)⟩) ?_ fun u hu => ?_
  · rintro A B ⟨e, he, h⟩ ⟨e', he', h'⟩
    refine ⟨min e e', lt_min he he', fun u hu => ?_⟩
    rcases hu with hu | hu
    · exact (min_le_left _ _).trans (h u hu)
    · exact (min_le_right _ _).trans (h' u hu)
  · have hLu : L < u := hs.trans_le hu.1
    have ha : 0 < Function.leftLim y u - y L := by
      rcases hu.2.eq_or_lt with e | e
      · rw [e]; linarith
      · have a := h1 u ⟨hLu, e⟩
        have b := h3 u
        rw [jump] at b
        linarith
    have hl : ∀ᶠ w in 𝓝[<] u, (Function.leftLim y u - y L) / 2 ≤ Function.leftLim y w - y L :=
      ((leftLim_left hy u).sub_const (y L)).eventually (Ici_mem_nhds (half_lt_self ha))
    have hr : ∃ b : ℝ, 0 < b ∧ ∀ᶠ w in 𝓝[>] u, w ∈ Icc s T → b ≤ Function.leftLim y w - y L := by
      rcases hu.2.eq_or_lt with e | e
      · refine ⟨1, one_pos, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with w hw hw'
        exact absurd (hw'.2.trans_eq e.symm) (not_le.2 hw)
      · have hb : 0 < y u - y L := sub_pos.2 (h1 u ⟨hLu, e⟩)
        refine ⟨(y u - y L) / 2, half_pos hb, ?_⟩
        filter_upwards [((leftLim_right hy u).sub_const (y L)).eventually (Ici_mem_nhds (half_lt_self hb))] with w hw _
        exact hw
    obtain ⟨b, hb, hr⟩ := hr
    refine ⟨{w | min ((Function.leftLim y u - y L) / 2) b ≤ Function.leftLim y w - y L}, ?_, _, lt_min (half_pos ha) hb, fun w hw => hw⟩
    rw [mem_nhdsWithin_iff_eventually, ← nhdsNE_sup_pure, ← nhdsLT_sup_nhdsGT, eventually_sup, eventually_sup]
    refine ⟨⟨hl.mono fun w hw _ => (min_le_left _ _).trans hw, hr.mono fun w hw hK => (min_le_right _ _).trans (hw hK)⟩, ?_⟩
    rw [eventually_pure]
    exact fun _ => (min_le_left _ _).trans (half_le_self ha.le)

theorem back_good (hy : IsCadlag y) {L T : ℝ≥0} (h1 : ∀ t ∈ Ioo L T, y L < y t) (h2 : y L < Function.leftLim y T)
    (h3 : ∀ t, jump y t ≤ 0) : Good (code (back y L T)) := by
  intro m n hmn hn
  have hnT : q n < T - L := by
    by_contra h
    have : code (back y L T) n = 0 := ite_eq_right h
    exact hn.ne' this
  have hL : L < T - q m := lt_tsub_comm.1 (hmn.trans hnT)
  obtain ⟨e, he, h⟩ := lower_bound hy h1 h2 h3 hL
  obtain ⟨k, hk1, hk2⟩ := exists_q (Real.toNNReal_pos.2 he)
  refine ⟨k, hk1, fun l hl => ?_⟩
  have hl' : q l < T - L := (hl.trans_lt hmn).trans hnT
  have e1 : code (back y L T) l = Function.leftLim y (T - q l) - y L := ite_eq_left hl'
  rw [e1]
  exact (Real.lt_toNNReal_iff_coe_lt.1 hk2).le.trans (h _ ⟨tsub_le_tsub_left hl T, tsub_le_self⟩)

end MoT.S32L6C
