import MoT.Sk35Def

/-!
# 35.J1, part A: the two-sided path and its list, on one sample

* `jump_pos`, `jump_neg`, `jump_zero`: the jumps of the path glued from two half-axes;
* `fallList_two`: its list of downward jumps is the sum of the lists of the two halves;
* `low_two`: if the path on the negative half-axis is unbounded below, the two-sided path falls below every level towards `-∞`;
* `fallList_shift`: the list of the shifted path is the translated list.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35J1

open MoT.Sk35

variable {y x : ℝ≥0 → ℝ}

theorem two_nonneg (y x : ℝ≥0 → ℝ) {t : ℝ} (h : 0 ≤ t) : twoPath y x t = y t.toNNReal := ite_eq_left h

theorem two_neg (y x : ℝ≥0 → ℝ) {t : ℝ} (h : t < 0) : twoPath y x t = Function.leftLim x (-t).toNNReal := ite_eq_right (not_le.2 h)

theorem jump_at_zero (f : ℝ≥0 → ℝ) : Lev.jump f 0 = 0 := by
  rw [Lev.jump, leftLim_eq_of_eq_bot _ (by simp), sub_self]

theorem left_neg (hx : IsCadlag x) (v : ℝ≥0) : Function.leftLim (twoPath y x) (-(v : ℝ)) = x v :=
  Zip.leftLim_leftLim hx v fun _ ht => two_neg y x ht

theorem jump_neg (hx : IsCadlag x) {v : ℝ≥0} (hv : 0 < v) : Lev.jump (twoPath y x) (-(v : ℝ)) = -Lev.jump x v := by
  have h : -(v : ℝ) < 0 := neg_lt_zero.2 (NNReal.coe_pos.2 hv)
  rw [Lev.jump, left_neg hx, two_neg y x h, neg_neg, Real.toNNReal_coe, Lev.jump]
  ring

theorem jump_zero (hx : IsCadlag x) (h : y 0 = x 0) : Lev.jump (twoPath y x) 0 = 0 := by
  have h1 := left_neg (y := y) hx 0
  rw [NNReal.coe_zero, neg_zero] at h1
  rw [Lev.jump, h1, two_nonneg y x le_rfl, Real.toNNReal_zero, h, sub_self]

theorem jump_pos (hy : IsCadlag y) {v : ℝ≥0} (hv : 0 < v) : Lev.jump (twoPath y x) (v : ℝ) = Lev.jump y v := by
  obtain ⟨l, hl⟩ := hy.2 v
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 hv
  have hne : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hv⟩
  have ht : Tendsto Real.toNNReal (𝓝[<] (v : ℝ)) (𝓝[<] v) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuous_real_toNNReal.tendsto (v : ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio (v : ℝ)))
      rwa [Real.toNNReal_coe] at this
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have h1 := (Real.toNNReal_lt_toNNReal_iff hv').2 ht
      rwa [Real.toNNReal_coe] at h1
  have h2 : Tendsto (twoPath y x) (𝓝[<] (v : ℝ)) (𝓝 l) := by
    refine (hl.comp ht).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hv'] with t ht
    exact (two_nonneg y x ht.1.le).symm
  rw [Lev.jump, Lev.jump, leftLim_eq_of_tendsto hl, leftLim_eq_of_tendsto h2, two_nonneg y x hv'.le, Real.toNNReal_coe]

/-! ## The list -/

section List
variable {𝓓 : Type} [MeasurableSpace 𝓓]

theorem meas_up : Measurable fun q : ℝ≥0 × ℝ × 𝓓 => ((q.1 : ℝ), q.2) := measurable_fst.coe_nnreal_real.prodMk measurable_snd

theorem meas_down : Measurable fun q : ℝ≥0 × ℝ × 𝓓 => (-(q.1 : ℝ), q.2) := measurable_fst.coe_nnreal_real.neg.prodMk measurable_snd

/-- The list of the two-sided path from the lists of the halves. -/
def joinList (N M : Measure (ℝ≥0 × ℝ × 𝓓)) : Measure (ℝ × ℝ × 𝓓) :=
  N.map (fun q => ((q.1 : ℝ), q.2)) + M.map fun q => (-(q.1 : ℝ), q.2)

/-- The marked downward jumps of the two-sided path are those of the two halves. -/
theorem fallList_two (hy : IsCadlag y) (hx : IsCadlag x) (h : y 0 = x 0) (d dm : ℝ≥0 → 𝓓) :
    fallList (twoPath y x) (twoMark d dm) =
      joinList (Lev.markMeasure {t | Lev.jump y t < 0} fun t => (-Lev.jump y t, d t))
        (Lev.markMeasure (Lev.jumps x) fun t => (Lev.jump x t, dm t)) := by
  let J : Set ℝ≥0 := {t | Lev.jump y t < 0}
  have hJ : ∀ v : J, (0 : ℝ≥0) < v := fun v => pos_iff_ne_zero.2 fun e => by
    have h1 : Lev.jump y v < 0 := v.2
    rw [e, jump_at_zero] at h1; exact lt_irrefl _ h1
  have hI : ∀ v : Lev.jumps x, (0 : ℝ≥0) < v := fun v => pos_iff_ne_zero.2 fun e => by
    have h1 : 0 < Lev.jump x v := v.2
    rw [e, jump_at_zero] at h1; exact lt_irrefl _ h1
  let φ : J ⊕ Lev.jumps x → Zip.falls (twoPath y x) := Sum.elim
    (fun v => ⟨((v : ℝ≥0) : ℝ), show Lev.jump (twoPath y x) ((v : ℝ≥0) : ℝ) < 0 by rw [jump_pos hy (hJ v)]; exact v.2⟩)
    (fun v => ⟨-((v : ℝ≥0) : ℝ), show Lev.jump (twoPath y x) (-((v : ℝ≥0) : ℝ)) < 0 by
      rw [jump_neg hx (hI v)]; exact neg_lt_zero.2 v.2⟩)
  have hφ : Function.Bijective φ := by
    constructor
    · rintro (v | v) (w | w) e
      · have e' : ((v : ℝ≥0) : ℝ) = ((w : ℝ≥0) : ℝ) := congrArg (fun q : Zip.falls (twoPath y x) => (q : ℝ)) e
        exact congrArg Sum.inl (Subtype.ext (NNReal.coe_injective e'))
      · have e' : ((v : ℝ≥0) : ℝ) = -((w : ℝ≥0) : ℝ) := congrArg (fun q : Zip.falls (twoPath y x) => (q : ℝ)) e
        have := NNReal.coe_pos.2 (hJ v); have := NNReal.coe_pos.2 (hI w); linarith
      · have e' : -((v : ℝ≥0) : ℝ) = ((w : ℝ≥0) : ℝ) := congrArg (fun q : Zip.falls (twoPath y x) => (q : ℝ)) e
        have := NNReal.coe_pos.2 (hI v); have := NNReal.coe_pos.2 (hJ w); linarith
      · have e' : -((v : ℝ≥0) : ℝ) = -((w : ℝ≥0) : ℝ) := congrArg (fun q : Zip.falls (twoPath y x) => (q : ℝ)) e
        exact congrArg Sum.inr (Subtype.ext (NNReal.coe_injective (neg_injective e')))
    · rintro ⟨r, hr⟩
      have hr' : Lev.jump (twoPath y x) r < 0 := hr
      rcases lt_trichotomy r 0 with h0 | h0 | h0
      · have hc : ((-r).toNNReal : ℝ) = -r := Real.coe_toNNReal _ (by linarith)
        have hp : 0 < (-r).toNNReal := Real.toNNReal_pos.2 (by linarith)
        have e : r = -(((-r).toNNReal : ℝ≥0) : ℝ) := by rw [hc, neg_neg]
        rw [e, jump_neg hx hp] at hr'
        exact ⟨.inr ⟨(-r).toNNReal, neg_lt_zero.1 hr'⟩, Subtype.ext e.symm⟩
      · rw [h0, jump_zero hx h] at hr'; exact absurd hr' (lt_irrefl _)
      · have hc : (r.toNNReal : ℝ) = r := Real.coe_toNNReal _ h0.le
        have hp : 0 < r.toNNReal := Real.toNNReal_pos.2 h0
        rw [← hc, jump_pos hy hp] at hr'
        exact ⟨.inl ⟨r.toNNReal, hr'⟩, Subtype.ext hc⟩
  ext A hA
  unfold joinList fallList Lev.markMeasure
  rw [Measure.add_apply, Measure.map_apply meas_up hA, Measure.map_apply meas_down hA, Measure.sum_apply _ hA,
    Measure.sum_apply _ (meas_up hA), Measure.sum_apply _ (meas_down hA), ← (Equiv.ofBijective φ hφ).tsum_eq,
    Summable.tsum_sum ENNReal.summable ENNReal.summable]
  congr 1
  · refine tsum_congr fun v => ?_
    rw [Measure.dirac_apply' _ hA, Measure.dirac_apply' _ (meas_up hA)]
    have e : ((φ (.inl v) : ℝ), -Lev.jump (twoPath y x) (φ (.inl v)), twoMark d dm (φ (.inl v))) =
        (((v : ℝ≥0) : ℝ), -Lev.jump y v, d v) := by
      show (((v : ℝ≥0) : ℝ), -Lev.jump (twoPath y x) ((v : ℝ≥0) : ℝ), twoMark d dm ((v : ℝ≥0) : ℝ)) = _
      have h0 : (0 : ℝ) ≤ ((v : ℝ≥0) : ℝ) := (v : ℝ≥0).2
      rw [jump_pos hy (hJ v), twoMark, ite_eq_left h0, Real.toNNReal_coe]
    simp only [Equiv.ofBijective_apply, e, indicator, mem_preimage, Pi.one_apply]
  · refine tsum_congr fun v => ?_
    rw [Measure.dirac_apply' _ hA, Measure.dirac_apply' _ (meas_down hA)]
    have e : ((φ (.inr v) : ℝ), -Lev.jump (twoPath y x) (φ (.inr v)), twoMark d dm (φ (.inr v))) =
        (-((v : ℝ≥0) : ℝ), Lev.jump x v, dm v) := by
      show (-((v : ℝ≥0) : ℝ), -Lev.jump (twoPath y x) (-((v : ℝ≥0) : ℝ)), twoMark d dm (-((v : ℝ≥0) : ℝ))) = _
      have h0 : ¬ (0 : ℝ) ≤ -((v : ℝ≥0) : ℝ) := not_le.2 (neg_lt_zero.2 (NNReal.coe_pos.2 (hI v)))
      rw [jump_neg hx (hI v), neg_neg, twoMark, ite_eq_right h0, neg_neg, Real.toNNReal_coe]
    simp only [Equiv.ofBijective_apply, e, indicator, mem_preimage, Pi.one_apply]

/-! ## The shift -/

theorem jump_shift (y : ℝ → ℝ) (u r : ℝ) : Lev.jump (fun t => y (u + t) - y u) r = Lev.jump y (u + r) := by
  have hm : map (fun t => u + t) (𝓝[<] r) = 𝓝[<] (u + r) := by
    have := (Homeomorph.addLeft u).isEmbedding.map_nhdsWithin_eq (Iio r) r
    simp at this ⊢
  have hl : Function.leftLim (fun t => y (u + t) - y u) r = Function.leftLim y (u + r) - y u := by
    by_cases H : ∃ l, Tendsto y (𝓝[<] (u + r)) (𝓝 l)
    · obtain ⟨l, hl⟩ := H
      rw [leftLim_eq_of_tendsto hl]
      refine leftLim_eq_of_tendsto (Tendsto.sub_const ?_ _)
      rw [← hm] at hl
      exact hl
    · rw [leftLim_eq_of_not_tendsto _ H]
      refine leftLim_eq_of_not_tendsto _ ?_
      rintro ⟨l, hl⟩
      refine H ⟨l + y u, ?_⟩
      rw [← hm, tendsto_map'_iff]
      exact (hl.add_const (y u)).congr fun x => sub_add_cancel _ _
  show y (u + r) - y u - _ = y (u + r) - _
  rw [hl]; ring

theorem fallList_shift (y : ℝ → ℝ) (m : ℝ → 𝓓) (u : ℝ) :
    fallList (fun t => y (u + t) - y u) (fun t => m (u + t)) = (fallList y m).map fun q => (q.1 - u, q.2) := by
  have hg : Measurable fun q : ℝ × ℝ × 𝓓 => (q.1 - u, q.2) := (measurable_fst.sub_const u).prodMk measurable_snd
  let E : Zip.falls (fun t => y (u + t) - y u) ≃ Zip.falls y :=
    { toFun := fun r => ⟨u + r, by have := r.2; unfold Zip.falls at *; rw [mem_ofPred_eq, jump_shift] at this; exact this⟩
      invFun := fun r => ⟨r - u, by have := r.2; unfold Zip.falls at *; rw [mem_ofPred_eq, jump_shift, add_sub_cancel]; exact this⟩
      left_inv := fun r => by ext; simp
      right_inv := fun r => by ext; simp }
  ext A hA
  rw [Measure.map_apply hg hA]
  unfold fallList
  rw [Measure.sum_apply _ hA, Measure.sum_apply _ (hg hA), ← E.tsum_eq]
  refine tsum_congr fun r => ?_
  rw [Measure.dirac_apply' _ hA, Measure.dirac_apply' _ (hg hA)]
  have h1 : ((r : ℝ), -Lev.jump (fun t => y (u + t) - y u) r, m (u + r)) =
      (fun q : ℝ × ℝ × 𝓓 => (q.1 - u, q.2)) ((E r : ℝ), -Lev.jump y (E r), m (E r)) := by
    show _ = (u + (r : ℝ) - u, -Lev.jump y (u + r), m (u + r))
    rw [jump_shift, add_sub_cancel_left]
  simp only [h1, indicator, mem_preimage, Pi.one_apply]

end List

/-! ## Towards `-∞` -/

theorem low_two (hx : IsCadlag x) (hb : ¬ BddBelow (range x)) (r m : ℝ) : ∃ v < r, twoPath y x v < m := by
  set R : ℝ≥0 := (-r).toNNReal + 1 with hR
  obtain ⟨b, hb'⟩ := (isBounded_image_of_isCadlag_of_isCompact hx (isCompact_Icc (a := 0) (b := R))).bddBelow
  obtain ⟨s, hs⟩ : ∃ s, x s < min b m := by
    by_contra H
    push Not at H
    exact hb ⟨min b m, by rintro _ ⟨s, rfl⟩; exact H s⟩
  have hsR : R < s := by
    by_contra H
    exact absurd (hb' (mem_image_of_mem _ ⟨zero_le, not_lt.1 H⟩)) (not_le.2 (hs.trans_le (min_le_left _ _)))
  obtain ⟨q, h1, h2⟩ := exists_between (hs.trans_le (min_le_right _ _))
  have h3 : ∀ᶠ t in 𝓝[>] s, x t < q := (hx.1 s).eventually (gt_mem_nhds h1)
  obtain ⟨w, hw, hw'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (show s < s + 1 by simp)).1 h3
  have hw0 : (0 : ℝ≥0) < w := lt_of_le_of_lt zero_le hw
  have hne : (𝓝[<] w).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hw0⟩
  have hl : Function.leftLim x w ≤ q := by
    refine le_of_tendsto (hx.tendsto_nhdsLT_leftLim w) ?_
    filter_upwards [Ioo_mem_nhdsLT hw] with t ht using le_of_lt (hw' ht)
  have h4 : -r ≤ ((-r).toNNReal : ℝ) := Real.le_coe_toNNReal _
  have h5 : (R : ℝ) = ((-r).toNNReal : ℝ) + 1 := by rw [hR]; push_cast; rfl
  have h6 : (R : ℝ) < w := NNReal.coe_lt_coe.2 (hsR.trans hw)
  refine ⟨-(w : ℝ), by linarith, ?_⟩
  rw [two_neg y x (neg_lt_zero.2 (NNReal.coe_pos.2 hw0)), neg_neg, Real.toNNReal_coe]
  exact hl.trans_lt h2

end MoT.S35J1
