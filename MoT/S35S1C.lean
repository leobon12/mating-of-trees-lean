import MoT.Sk35Def

/-!
# 35.S1, part C: paths on the whole line and their marked falls (nothing random)

`zp w`, `zm w` are the two halves of a path `w` on `ℝ`, turned so that the falls of `w` are upward jumps: `-w` on `[0,∞)`, and
`t ↦ w((-t)-)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S1

open MoT.Lev MoT.Sk35
open MoT.Zip (falls)

/-! ## Limits -/

theorem tl {T : Type*} [LinearOrder T] [TopologicalSpace T] [OrderTopology T] {x : T → ℝ} (hx : IsCadlag x) (r : T) :
    Tendsto x (𝓝[<] r) (𝓝 (Function.leftLim x r)) := hx.tendsto_nhdsLT_leftLim r

/-- The left limits converge from the left to the left limit. -/
theorem ll_left {T : Type*} [LinearOrder T] [TopologicalSpace T] [OrderTopology T] {x : T → ℝ} (hx : IsCadlag x) (r : T) :
    Tendsto (Function.leftLim x) (𝓝[<] r) (𝓝 (Function.leftLim x r)) :=
  (continuousWithinAt_leftLim_Iic (tl hx r)).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)

/-- The left limits converge from the right to the value. -/
theorem ll_right {T : Type*} [LinearOrder T] [TopologicalSpace T] [OrderTopology T] [DenselyOrdered T] {x : T → ℝ} (hx : IsCadlag x) (r : T) :
    Tendsto (Function.leftLim x) (𝓝[>] r) (𝓝 (x r)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ s in 𝓝[>] r, dist (x s) (x r) < ε / 2 := Metric.tendsto_nhds.1 (hx.isRightContinuous r) _ (half_pos hε)
  by_cases hr : ∃ b, r < b
  · obtain ⟨b, hb, h2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hr.choose_spec).1 h1
    filter_upwards [Ioo_mem_nhdsGT hb] with s hs
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨r, hs.1⟩
    refine lt_of_le_of_lt (le_of_tendsto ((tl hx s).dist tendsto_const_nhds) ?_) (half_lt_self hε)
    filter_upwards [Ioo_mem_nhdsLT hs.1] with q hq
    exact (h2 ⟨hq.1, hq.2.trans hs.2⟩).le
  · have : 𝓝[>] r = ⊥ := by
      rw [show Ioi r = ∅ from eq_empty_iff_forall_notMem.2 fun b hb => hr ⟨b, hb⟩, nhdsWithin_empty]
    rw [this]
    exact Filter.eventually_bot

theorem toNN_left {x : ℝ} (hx : 0 < x) : Tendsto Real.toNNReal (𝓝[<] x) (𝓝[<] x.toNNReal) :=
  tendsto_nhdsWithin_iff.2 ⟨(continuous_real_toNNReal.tendsto x).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun _ ht => (Real.toNNReal_lt_toNNReal_iff hx).2 ht⟩

theorem toNN_right {x : ℝ} (hx : 0 ≤ x) : Tendsto Real.toNNReal (𝓝[>] x) (𝓝[>] x.toNNReal) :=
  tendsto_nhdsWithin_iff.2 ⟨(continuous_real_toNNReal.tendsto x).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun _ ht => (Real.toNNReal_lt_toNNReal_iff (hx.trans_lt ht)).2 ht⟩

theorem neg_left (x : ℝ) : Tendsto (fun t : ℝ => -t) (𝓝[<] x) (𝓝[>] (-x)) :=
  tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto x).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun t (ht : t < x) => show -x < -t from neg_lt_neg ht⟩

theorem neg_right (x : ℝ) : Tendsto (fun t : ℝ => -t) (𝓝[>] x) (𝓝[<] (-x)) :=
  tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto x).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun t (ht : x < t) => show -t < -x from neg_lt_neg ht⟩

theorem coe_left (t : ℝ≥0) : Tendsto (fun s : ℝ≥0 => (s : ℝ)) (𝓝[<] t) (𝓝[<] (t : ℝ)) :=
  tendsto_nhdsWithin_iff.2 ⟨(NNReal.continuous_coe.tendsto t).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun _ ht => NNReal.coe_lt_coe.2 ht⟩

theorem coe_right (t : ℝ≥0) : Tendsto (fun s : ℝ≥0 => (s : ℝ)) (𝓝[>] t) (𝓝[>] (t : ℝ)) :=
  tendsto_nhdsWithin_iff.2 ⟨(NNReal.continuous_coe.tendsto t).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun _ ht => NNReal.coe_lt_coe.2 ht⟩

theorem jump_of_tendsto {T : Type*} [LinearOrder T] [TopologicalSpace T] [OrderTopology T] {x : T → ℝ} {r : T} (h : 𝓝[<] r ≠ ⊥) {l : ℝ}
    (hl : Tendsto x (𝓝[<] r) (𝓝 l)) : jump x r = x r - l := by
  have : (𝓝[<] r).NeBot := ⟨h⟩
  rw [jump, leftLim_eq_of_tendsto hl]

theorem ne_bot_real (x : ℝ) : 𝓝[<] x ≠ ⊥ := (inferInstance : (𝓝[<] x).NeBot).ne

theorem ne_bot_nn {t : ℝ≥0} (ht : 0 < t) : 𝓝[<] t ≠ ⊥ := (nhdsLT_neBot_of_exists_lt ⟨0, ht⟩ : (𝓝[<] t).NeBot).ne

theorem jump_zero_nn (x : ℝ≥0 → ℝ) : jump x 0 = 0 := by
  rw [jump, leftLim_eq_of_isBot (fun _ => zero_le), sub_self]

/-! ## The path on both sides -/

section two
variable {y xm : ℝ≥0 → ℝ} (hy : IsCadlag y) (hx : IsCadlag xm) (h0 : y 0 = xm 0)
include hy hx

omit hx in
theorem twoPath_left_pos {x : ℝ} (h : 0 < x) : Tendsto (twoPath y xm) (𝓝[<] x) (𝓝 (Function.leftLim y x.toNNReal)) := by
  refine ((tl hy _).comp (toNN_left h)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT h] with t ht
  rw [twoPath, ite_eq_left ht.1.le, Function.comp_apply]

omit hy in
theorem twoPath_left_neg {x : ℝ} (h : x ≤ 0) : Tendsto (twoPath y xm) (𝓝[<] x) (𝓝 (xm (-x).toNNReal)) := by
  refine ((ll_right hx _).comp ((toNN_right (neg_nonneg.2 h)).comp (neg_left x))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [twoPath, ite_eq_right (not_le.2 (lt_of_lt_of_le ht h))]
  rfl

theorem twoPath_right (x : ℝ) : Tendsto (twoPath y xm) (𝓝[>] x) (𝓝 (twoPath y xm x)) := by
  rcases le_or_gt 0 x with h | h
  · rw [twoPath, ite_eq_left h]
    refine ((hy.isRightContinuous x.toNNReal).tendsto.comp (toNN_right h)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [twoPath, ite_eq_left (h.trans (le_of_lt ht)), Function.comp_apply]
  · rw [twoPath, ite_eq_right (not_le.2 h)]
    refine ((ll_left hx _).comp ((toNN_left (neg_pos.2 h)).comp (neg_right x))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT h] with t ht
    rw [twoPath, ite_eq_right (not_le.2 ht.2)]
    rfl

theorem twoPath_cadlag : IsCadlag (twoPath y xm) := by
  refine ⟨twoPath_right hy hx, fun x => ?_⟩
  rcases lt_or_ge 0 x with h | h
  · exact ⟨_, twoPath_left_pos hy h⟩
  · exact ⟨_, twoPath_left_neg hx h⟩

theorem jump_twoPath_pos {x : ℝ} (h : 0 < x) : jump (twoPath y xm) x = jump y x.toNNReal := by
  rw [jump_of_tendsto (ne_bot_real x) (twoPath_left_pos hy h), twoPath, ite_eq_left h.le, jump]

theorem jump_twoPath_neg {x : ℝ} (h : x < 0) : jump (twoPath y xm) x = -jump xm (-x).toNNReal := by
  rw [jump_of_tendsto (ne_bot_real x) (twoPath_left_neg hx h.le), twoPath, ite_eq_right (not_le.2 h), jump, neg_sub]

include h0 in
theorem jump_twoPath_zero : jump (twoPath y xm) 0 = 0 := by
  rw [jump_of_tendsto (ne_bot_real 0) (twoPath_left_neg hx le_rfl), twoPath, ite_eq_left le_rfl]
  simp [h0]

end two

/-! ## The two halves of a path on the line -/

/-- The half after zero, upside down. -/
def zp (w : ℝ → ℝ) (t : ℝ≥0) : ℝ := -w t

/-- The half before zero, read backwards. -/
def zm (w : ℝ → ℝ) (t : ℝ≥0) : ℝ := Function.leftLim w (-(t : ℝ))

section half
variable {w : ℝ → ℝ} (hw : IsCadlag w)
include hw

theorem zp_left (t : ℝ≥0) : Tendsto (zp w) (𝓝[<] t) (𝓝 (-Function.leftLim w t)) := ((tl hw _).comp (coe_left t)).neg

theorem zp_cadlag : IsCadlag (zp w) :=
  ⟨fun t => (((hw.isRightContinuous (t : ℝ)).tendsto).comp (coe_right t)).neg, fun t => ⟨_, zp_left hw t⟩⟩

theorem jump_zp {t : ℝ≥0} (ht : 0 < t) : jump (zp w) t = -jump w t := by
  rw [jump_of_tendsto (ne_bot_nn ht) (zp_left hw t), jump, zp]
  ring

theorem zm_left (t : ℝ≥0) : Tendsto (zm w) (𝓝[<] t) (𝓝 (w (-(t : ℝ)))) :=
  (ll_right hw _).comp ((neg_left _).comp (coe_left t))

theorem zm_cadlag : IsCadlag (zm w) :=
  ⟨fun t => (ll_left hw _).comp ((neg_right _).comp (coe_right t)), fun t => ⟨_, zm_left hw t⟩⟩

theorem leftLim_zm {t : ℝ≥0} (ht : 0 < t) : Function.leftLim (zm w) t = w (-(t : ℝ)) := by
  have : (𝓝[<] t).NeBot := ⟨ne_bot_nn ht⟩
  exact leftLim_eq_of_tendsto (zm_left hw t)

theorem jump_zm {t : ℝ≥0} (ht : 0 < t) : jump (zm w) t = -jump w (-(t : ℝ)) := by
  rw [jump, leftLim_zm hw ht, jump, zm]
  ring

end half

/-! ## The shift -/

section shift
variable {w : ℝ → ℝ} (hw : IsCadlag w) (u : ℝ)
include hw

theorem shift_left (t : ℝ) : Tendsto (fun t => w (u + t) - w u) (𝓝[<] t) (𝓝 (Function.leftLim w (u + t) - w u)) := by
  refine ((tl hw _).comp (tendsto_nhdsWithin_iff.2 ⟨((continuous_const_add u).tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩)).sub_const _
  exact eventually_nhdsWithin_of_forall fun s (hs : s < t) => show u + s < u + t by linarith

theorem shift_cadlag : IsCadlag fun t => w (u + t) - w u := by
  refine ⟨fun t => ?_, fun t => ⟨_, shift_left hw u t⟩⟩
  refine ((hw.isRightContinuous (u + t)).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨((continuous_const_add u).tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩)).sub_const _
  exact eventually_nhdsWithin_of_forall fun s (hs : t < s) => show u + t < u + s by linarith

theorem jump_shift (t : ℝ) : jump (fun t => w (u + t) - w u) t = jump w (u + t) := by
  rw [jump_of_tendsto (ne_bot_real t) (shift_left hw u t), jump]
  ring

end shift

end MoT.S35S1
