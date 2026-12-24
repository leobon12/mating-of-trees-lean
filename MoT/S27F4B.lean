import MoT.S27F4A

/-!
# 27.F4, part B: the path reversed at a fixed time

`rev x t` is `u ↦ x_t - x_{(t-u)-}` on `[0,t]`, continued by `x`. If its running supremum moves only by jumps up to the time `t`, then
(vertical) holds for `x` at the time `t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology MoT.Lev MoT.Sec27
open scoped NNReal ENNReal

namespace MoT.S27F4

variable {x : ℝ≥0 → ℝ} {t : ℝ≥0}

/-- The path reversed at the time `t`, continued by the path itself. -/
def rev (x : ℝ≥0 → ℝ) (t u : ℝ≥0) : ℝ := if u ≤ t then x t - Function.leftLim x (t - u) else x u

lemma rev_of_le {u : ℝ≥0} (h : u ≤ t) : rev x t u = x t - Function.leftLim x (t - u) := by simp [rev, h]

lemma rev_of_gt {u : ℝ≥0} (h : t < u) : rev x t u = x u := by simp [rev, h]

lemma coe_sub_dist {t u w : ℝ≥0} (hu : u ≤ t) (hw : w ≤ t) : ((t - w : ℝ≥0) : ℝ) - ((t - u : ℝ≥0) : ℝ) = u - w := by
  rw [NNReal.coe_sub hu, NNReal.coe_sub hw]; ring

/-- Left limits of the path at points `t - w`, `w` slightly larger than `u`. -/
lemma rev_right (hx : IsCadlag x) (h0 : x 0 = 0) (u : ℝ≥0) : ContinuousWithinAt (rev x t) (Ioi u) u := by
  rcases lt_or_ge u t with hut | hut
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, H⟩ := Pf.S27_F1.near hx (t - u) (half_pos hε)
    refine ⟨min δ (t - u), lt_min hδ (sub_pos.2 (NNReal.coe_lt_coe.2 hut)), fun {w} hw hd => ?_⟩
    have huw : u < w := hw
    rw [NNReal.dist_eq] at hd
    have hd1 := (abs_lt.1 (hd.trans_le (min_le_left _ _))).2
    have hwt : w < t := by
      have := (abs_lt.1 (hd.trans_le (min_le_right _ _))).2
      exact NNReal.coe_lt_coe.1 (by linarith)
    have huw' := NNReal.coe_lt_coe.2 huw
    rw [rev_of_le hwt.le, rev_of_le hut.le, Real.dist_eq]
    have hc := coe_sub_dist hut.le hwt.le
    have hlt : t - w < t - u := by rw [← NNReal.coe_lt_coe]; linarith
    -- the point `t - u - δ` or `0` is a left end
    obtain ⟨a, ha1, ha2⟩ : ∃ a : ℝ≥0, a < t - w ∧ ((t - u : ℝ≥0) : ℝ) - δ < a := by
      have hpos : 0 < t - w := tsub_pos_of_lt hwt
      refine ⟨((max (((t - u : ℝ≥0) : ℝ) - δ) 0 + ((t - w : ℝ≥0) : ℝ)) / 2).toNNReal, ?_, ?_⟩
      · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity)]
        have : max (((t - u : ℝ≥0) : ℝ) - δ) 0 < ((t - w : ℝ≥0) : ℝ) := max_lt (by linarith) (by exact_mod_cast hpos)
        linarith
      · rw [Real.coe_toNNReal _ (by positivity)]
        have := le_max_left (((t - u : ℝ≥0) : ℝ) - δ) 0
        linarith
    have h1 := Pf.S27_F1.abs_leftLim_sub_le hx ha1 (l := Function.leftLim x (t - u)) (η := ε / 2) fun q hq => by
      have h2 := NNReal.coe_lt_coe.2 hq.1
      have h3 := NNReal.coe_lt_coe.2 (hq.2.trans hlt)
      exact (H q (by rw [abs_lt]; constructor <;> linarith)).1 (hq.2.trans hlt)
    calc |x t - Function.leftLim x (t - w) - (x t - Function.leftLim x (t - u))|
        = |Function.leftLim x (t - w) - Function.leftLim x (t - u)| := by rw [← abs_neg]; congr 1; ring
      _ ≤ ε / 2 := h1
      _ < ε := half_lt_self hε
  · have h1 : ContinuousWithinAt x (Ioi u) u := hx.isRightContinuous u
    refine h1.congr (fun w hw => rev_of_gt (hut.trans_lt hw)) ?_
    rcases hut.eq_or_lt with rfl | h
    · rw [rev_of_le le_rfl, tsub_self, leftLim_zero, h0, sub_zero]
    · exact rev_of_gt h

lemma rev_left (hx : IsCadlag x) {u : ℝ≥0} (hut : u ≤ t) :
    Tendsto (rev x t) (𝓝[<] u) (𝓝 (x t - x (t - u))) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := Pf.S27_F1.near hx (t - u) (half_pos hε)
  refine ⟨δ, hδ, fun {w} hw hd => ?_⟩
  have hwu : w < u := hw
  have hwt := hwu.le.trans hut
  rw [NNReal.dist_eq] at hd
  have hd1 := (abs_lt.1 hd).1
  have hwu' := NNReal.coe_lt_coe.2 hwu
  have hc := coe_sub_dist hut hwt
  have hlt : t - u < t - w := by rw [← NNReal.coe_lt_coe]; linarith
  rw [rev_of_le hwt, Real.dist_eq]
  have h1 := Pf.S27_F1.abs_leftLim_sub_le hx hlt (l := x (t - u)) (η := ε / 2) fun q hq => by
    have h2 := NNReal.coe_lt_coe.2 hq.1
    have h3 := NNReal.coe_lt_coe.2 hq.2
    exact (H q (by rw [abs_lt]; constructor <;> linarith)).2 hq.1.le
  calc |x t - Function.leftLim x (t - w) - (x t - x (t - u))|
      = |Function.leftLim x (t - w) - x (t - u)| := by rw [← abs_neg]; congr 1; ring
    _ ≤ ε / 2 := h1
    _ < ε := half_lt_self hε

theorem isCadlag_rev (hx : IsCadlag x) (h0 : x 0 = 0) (t : ℝ≥0) : IsCadlag (rev x t) where
  isRightContinuous := rev_right hx h0
  tendsto_nhdsLT u := by
    rcases eq_or_ne u 0 with rfl | hu
    · exact ⟨0, by rw [show Iio (0 : ℝ≥0) = ∅ from Iio_bot, nhdsWithin_empty]; exact tendsto_bot⟩
    · rcases le_or_gt u t with h | h
      · exact ⟨_, rev_left hx h⟩
      · obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT u
        refine ⟨l, hl.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT h] with w hw
        exact (rev_of_gt hw.1).symm

lemma leftLim_rev (hx : IsCadlag x) {u : ℝ≥0} (hu0 : 0 < u) (hut : u ≤ t) :
    Function.leftLim (rev x t) u = x t - x (t - u) := by
  have := neBot hu0
  exact leftLim_eq_of_tendsto (rev_left hx hut)

lemma jump_rev (hx : IsCadlag x) {u : ℝ≥0} (hu0 : 0 < u) (hut : u ≤ t) : jump (rev x t) u = jump x (t - u) := by
  rw [jump, leftLim_rev hx hu0 hut, rev_of_le hut, jump]; ring

lemma rev_zero : rev x t 0 = jump x t := by rw [rev_of_le zero_le, tsub_zero, jump]

/-- The running infimum of the reversed path is below the distance from the running supremum. -/
theorem runSup_sub_le (hx : IsCadlag x) (h0 : x 0 = 0) (hj : jump x t = 0) :
    runSup x t - x t ≤ -infOn (rev x t) 0 t := by
  have hc := isCadlag_rev hx h0 t
  rw [sub_le_iff_le_add]
  refine runSup_le fun v hv => ?_
  suffices infOn (rev x t) 0 t ≤ x t - x v by linarith
  rcases hv.eq_or_lt with rfl | hv
  · rw [sub_self, ← hj, ← rev_zero]
    exact infOn_le hc ⟨le_rfl, zero_le⟩
  · have hu : 0 < t - v := tsub_pos_of_lt hv
    have h1 := leftLim_rev hx hu tsub_le_self
    rw [tsub_tsub_cancel_of_le hv.le] at h1
    rw [← h1]
    exact le_leftLim hc hu fun q hq => infOn_le hc ⟨hq.1, hq.2.le.trans tsub_le_self⟩

lemma sub_le_runSup_rev (hx : IsCadlag x) (h0 : x 0 = 0) (hj : 0 ≤ jump x t) {v : ℝ≥0} (hv : v ≤ t) :
    x t - x v ≤ runSup (rev x t) (t - v) := by
  have hc := isCadlag_rev hx h0 t
  rcases hv.eq_or_lt with rfl | hv
  · rw [sub_self, tsub_self]
    refine hj.trans ?_
    rw [← rev_zero]
    exact le_runSup hc le_rfl
  · have h1 := leftLim_rev hx (tsub_pos_of_lt hv) tsub_le_self
    rw [tsub_tsub_cancel_of_le hv.le] at h1
    rw [← h1]
    exact leftLim_le_runSup hc _

/-- **From the reversed path to (vertical).** -/
theorem vertical_of_rev (hx : IsCadlag x) (h0 : x 0 = 0) (hj : 0 ≤ jump x t)
    (h : runSup (rev x t) t ≤ ∑' r : (jumps (rev x t) ∩ Iic t : Set ℝ≥0), supJump (rev x t) r) :
    HasSum (fun r : jumps x => height x r t) (x t - infOn x 0 t) := by
  have hc := isCadlag_rev hx h0 t
  refine vertical_of_le hx (le_trans ?_ (h.trans ?_))
  · suffices x t - runSup (rev x t) t ≤ infOn x 0 t by linarith
    refine le_infOn zero_le fun v hv => ?_
    have h1 := sub_le_runSup_rev hx h0 hj hv.2
    have h2 := runSup_mono hc (tsub_le_self : t - v ≤ t)
    linarith
  · -- the jump `u` of the reversed path is the jump `t - u`
    have hpos : ∀ u : (jumps (rev x t) ∩ Iic t : Set ℝ≥0), 0 < (u : ℝ≥0) := fun u => pos_of_mem_jumps hc u.2.1
    set g : (jumps (rev x t) ∩ Iic t : Set ℝ≥0) → jumps x := fun u =>
      ⟨t - u, by
        have h1 : 0 < jump (rev x t) u := u.2.1
        rwa [jump_rev hx (hpos u) u.2.2] at h1⟩ with hg
    have hgi : Function.Injective g := fun u v huv => by
      have h1 : t - (u : ℝ≥0) = t - v := congrArg Subtype.val huv
      exact Subtype.ext ((tsub_right_inj u.2.2 v.2.2).1 h1)
    have hle : ∀ u : (jumps (rev x t) ∩ Iic t : Set ℝ≥0), supJump (rev x t) u ≤ height x (g u) t := by
      intro u
      have hut : (u : ℝ≥0) ≤ t := u.2.2
      have hgt : t - (u : ℝ≥0) ≤ t := tsub_le_self
      rw [height, ite_eq_right hgt.not_gt, supJump]
      refine max_le_max ?_ le_rfl
      rw [rev_of_le hut]
      suffices x t - Function.leftLim (runSup (rev x t)) u ≤ infOn x (t - u) t by linarith
      refine le_infOn hgt fun v hv => ?_
      rcases hv.1.eq_or_lt with rfl | hv1
      · have h1 := leftLim_le_leftLim_runSup hc u
        rw [leftLim_rev hx (hpos u) hut] at h1
        linarith
      · have h1 := sub_le_runSup_rev hx h0 hj hv.2
        have h2 : t - v < u := by
          have := (tsub_lt_tsub_iff_left_of_le hv.2).2 hv1
          rwa [tsub_tsub_cancel_of_le hut] at this
        have h3 := (runSup_mono hc).le_leftLim h2
        linarith
    have hs := summable_height hx t
    refine le_trans (Summable.tsum_le_tsum hle ?_ (hs.comp_injective hgi)) ?_
    · exact Summable.of_nonneg_of_le (fun u => supJump_nonneg _ _) hle (hs.comp_injective hgi)
    · exact tsum_comp_le_tsum_of_inj hs (fun r => height_nonneg x r t) hgi

end MoT.S27F4
