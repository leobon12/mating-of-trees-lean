import MoT.S35S1C

/-!
# 35.S1, part D: the list of the marked falls of a two-sided path (nothing random)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S1

open MoT.Lev MoT.Sk35
open MoT.Zip (falls)

variable {𝓓 : Type} [MeasurableSpace 𝓓]

theorem fallList_apply (y : ℝ → ℝ) (m : ℝ → 𝓓) {A : Set (ℝ × ℝ × 𝓓)} (hA : MeasurableSet A) :
    fallList y m A = ∑' r : falls y, A.indicator (1 : ℝ × ℝ × 𝓓 → ℝ≥0∞) ((r : ℝ), -jump y r, m r) := by
  rw [fallList, Measure.sum_apply _ hA]
  exact tsum_congr fun r => Measure.dirac_apply' _ hA

theorem markMeasure_apply {S : Type*} [MeasurableSpace S] (J : Set ℝ≥0) (m : ℝ≥0 → S) {A : Set (ℝ≥0 × S)} (hA : MeasurableSet A) :
    markMeasure J m A = ∑' r : J, A.indicator (1 : ℝ≥0 × S → ℝ≥0∞) ((r : ℝ≥0), m r) := by
  rw [markMeasure, Measure.sum_apply _ hA]
  exact tsum_congr fun r => Measure.dirac_apply' _ hA

/-- Points of the half after zero. -/
def ip (q : ℝ≥0 × ℝ × 𝓓) : ℝ × ℝ × 𝓓 := ((q.1 : ℝ), q.2)

/-- Points of the half before zero. -/
def im (q : ℝ≥0 × ℝ × 𝓓) : ℝ × ℝ × 𝓓 := (-(q.1 : ℝ), q.2)

/-- Translation of the times. -/
def tr (u : ℝ) (q : ℝ × ℝ × 𝓓) : ℝ × ℝ × 𝓓 := (q.1 - u, q.2)

theorem measurable_ip : Measurable (ip (𝓓 := 𝓓)) := (measurable_coe_nnreal_real.comp measurable_fst).prodMk measurable_snd
theorem measurable_im : Measurable (im (𝓓 := 𝓓)) := (measurable_coe_nnreal_real.comp measurable_fst).neg.prodMk measurable_snd
theorem measurable_tr (u : ℝ) : Measurable (tr (𝓓 := 𝓓) u) := (measurable_fst.sub_const u).prodMk measurable_snd

theorem jump_pos_time {x : ℝ≥0 → ℝ} {t : ℝ≥0} (h : jump x t ≠ 0) : 0 < t := by
  rcases eq_or_ne t 0 with rfl | h1
  · exact absurd (jump_zero_nn x) h
  · exact pos_of_ne_zero h1

/-- The falls of both sides together. -/
theorem fallList_twoPath {y xm : ℝ≥0 → ℝ} (hy : IsCadlag y) (hx : IsCadlag xm) (h0 : y 0 = xm 0) (d dm : ℝ≥0 → 𝓓) :
    fallList (twoPath y xm) (twoMark d dm) = (markMeasure {t | jump y t < 0} fun t => (-jump y t, d t)).map ip
      + (markMeasure (jumps xm) fun t => (jump xm t, dm t)).map im := by
  refine Measure.ext fun A hA => ?_
  rw [Measure.add_apply, Measure.map_apply measurable_ip hA, Measure.map_apply measurable_im hA, fallList_apply _ _ hA,
    markMeasure_apply _ _ (measurable_ip hA), markMeasure_apply _ _ (measurable_im hA)]
  set f : falls (twoPath y xm) → ℝ≥0∞ := fun r =>
    A.indicator (1 : ℝ × ℝ × 𝓓 → ℝ≥0∞) ((r : ℝ), -jump (twoPath y xm) r, twoMark d dm r) with hf
  have hsplit : ∀ r, f r = (if (0 : ℝ) < r then f r else 0) + if (r : ℝ) < 0 then f r else 0 := by
    intro r
    rcases lt_trichotomy (r : ℝ) 0 with h | h | h
    · simp [h, h.not_gt]
    · exact absurd r.2 (by
        rw [h]
        show ¬ jump (twoPath y xm) 0 < 0
        rw [jump_twoPath_zero hy hx h0]
        exact lt_irrefl _)
    · simp [h, h.not_gt]
  rw [tsum_congr hsplit, ENNReal.tsum_add]
  congr 1
  · let φ : {t | jump y t < 0} → falls (twoPath y xm) := fun v => ⟨((v : ℝ≥0) : ℝ), by
      have hv : 0 < (v : ℝ≥0) := jump_pos_time (ne_of_lt v.2)
      show jump (twoPath y xm) _ < 0
      rw [jump_twoPath_pos hy hx (NNReal.coe_pos.2 hv), Real.toNNReal_coe]
      exact v.2⟩
    have hφ : Function.Injective φ := fun a b h =>
    Subtype.ext (NNReal.coe_injective (show ((a : ℝ≥0) : ℝ) = ((b : ℝ≥0) : ℝ) from congrArg (fun r : falls _ => (r : ℝ)) h))
    rw [← hφ.tsum_eq]
    · refine tsum_congr fun v => ?_
      have hv : 0 < (v : ℝ≥0) := jump_pos_time (ne_of_lt v.2)
      have hv' : (0 : ℝ) < ((v : ℝ≥0) : ℝ) := NNReal.coe_pos.2 hv
      show (if (0 : ℝ) < ((v : ℝ≥0) : ℝ) then f (φ v) else 0) = _
      rw [ite_eq_left hv', hf]
      show A.indicator 1 (((v : ℝ≥0) : ℝ), -jump (twoPath y xm) ((v : ℝ≥0) : ℝ), twoMark d dm ((v : ℝ≥0) : ℝ)) = _
      rw [jump_twoPath_pos hy hx hv', twoMark, ite_eq_left hv'.le, Real.toNNReal_coe]
      rfl
    · intro r hr
      have h : (0 : ℝ) < r := by
        by_contra h
        exact hr (ite_eq_right h)
      have hj : jump (twoPath y xm) r < 0 := r.2
      rw [jump_twoPath_pos hy hx h] at hj
      exact ⟨⟨(r : ℝ).toNNReal, hj⟩, Subtype.ext (Real.coe_toNNReal _ h.le)⟩
  · let φ : jumps xm → falls (twoPath y xm) := fun v => ⟨-((v : ℝ≥0) : ℝ), by
      have hv : 0 < (v : ℝ≥0) := jump_pos_time (ne_of_gt v.2)
      show jump (twoPath y xm) _ < 0
      rw [jump_twoPath_neg hy hx (neg_neg_of_pos (NNReal.coe_pos.2 hv)), neg_neg, Real.toNNReal_coe]
      exact neg_neg_of_pos v.2⟩
    have hφ : Function.Injective φ := fun a b h => Subtype.ext (NNReal.coe_injective (neg_injective (congrArg (fun r : falls _ => (r : ℝ)) h)))
    rw [← hφ.tsum_eq]
    · refine tsum_congr fun v => ?_
      have hv : 0 < (v : ℝ≥0) := jump_pos_time (ne_of_gt v.2)
      have hv' : -((v : ℝ≥0) : ℝ) < 0 := neg_neg_of_pos (NNReal.coe_pos.2 hv)
      show (if -((v : ℝ≥0) : ℝ) < 0 then f (φ v) else 0) = _
      rw [ite_eq_left hv', hf]
      show A.indicator 1 (-((v : ℝ≥0) : ℝ), -jump (twoPath y xm) (-((v : ℝ≥0) : ℝ)), twoMark d dm (-((v : ℝ≥0) : ℝ))) = _
      rw [jump_twoPath_neg hy hx hv', twoMark, ite_eq_right (not_le.2 hv'), neg_neg, neg_neg, Real.toNNReal_coe]
      rfl
    · intro r hr
      have h : (r : ℝ) < 0 := by
        by_contra h
        exact hr (ite_eq_right h)
      have hj : jump (twoPath y xm) r < 0 := r.2
      rw [jump_twoPath_neg hy hx h] at hj
      refine ⟨⟨(-(r : ℝ)).toNNReal, neg_neg_iff_pos.1 hj⟩, Subtype.ext ?_⟩
      show -(((-(r : ℝ)).toNNReal : ℝ≥0) : ℝ) = r
      rw [Real.coe_toNNReal _ (neg_nonneg.2 h.le), neg_neg]

/-- The falls of the shifted path. -/
theorem fallList_shift {w : ℝ → ℝ} (hw : IsCadlag w) (m : ℝ → 𝓓) (u : ℝ) :
    fallList (fun t => w (u + t) - w u) (fun t => m (u + t)) = (fallList w m).map (tr u) := by
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply (measurable_tr u) hA, fallList_apply _ _ hA, fallList_apply _ _ (measurable_tr u hA)]
  have he : ∀ t, t ∈ falls (fun t => w (u + t) - w u) ↔ Equiv.addLeft u t ∈ falls w := fun t => by
    show jump (fun t => w (u + t) - w u) t < 0 ↔ jump w (u + t) < 0
    rw [jump_shift hw]
  rw [← ((Equiv.addLeft u).subtypeEquiv he).tsum_eq]
  refine tsum_congr fun t => ?_
  rw [jump_shift hw]
  show _ = A.indicator 1 (tr u (u + (t : ℝ), -jump w (u + t), m (u + t)))
  rw [tr, add_sub_cancel_left]

/-- Times and sizes after zero. -/
def af (q : ℝ × ℝ × 𝓓) : ℝ≥0 × ℝ := (q.1.toNNReal, q.2.1)

/-- Times, read backwards, and sizes before zero. -/
def bf (q : ℝ × ℝ × 𝓓) : ℝ≥0 × ℝ := ((-q.1).toNNReal, q.2.1)

theorem measurable_af : Measurable (af (𝓓 := 𝓓)) :=
  (measurable_real_toNNReal.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
theorem measurable_bf : Measurable (bf (𝓓 := 𝓓)) :=
  (measurable_real_toNNReal.comp measurable_fst.neg).prodMk (measurable_fst.comp measurable_snd)

theorem measurableSet_after (u : ℝ) : MeasurableSet {q : ℝ × ℝ × 𝓓 | u < q.1} := measurableSet_lt measurable_const measurable_fst
theorem measurableSet_before (u : ℝ) : MeasurableSet {q : ℝ × ℝ × 𝓓 | q.1 < u} := measurableSet_lt measurable_fst measurable_const
theorem measurableSet_upto (u : ℝ) : MeasurableSet {q : ℝ × ℝ × 𝓓 | q.1 ≤ u} := measurableSet_le measurable_fst measurable_const

/-- The jumps of the half after zero, from the list. -/
theorem jumps_zp {w : ℝ → ℝ} (hw : IsCadlag w) (m : ℝ → 𝓓) :
    ((fallList w m).restrict {q | 0 < q.1}).map af = markMeasure (jumps (zp w)) (jump (zp w)) := by
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply measurable_af hA, Measure.restrict_apply (measurable_af hA),
    fallList_apply _ _ ((measurable_af hA).inter (measurableSet_after 0)), markMeasure_apply _ _ hA]
  let φ : jumps (zp w) → falls w := fun v => ⟨((v : ℝ≥0) : ℝ), by
    have hj : 0 < jump (zp w) v := v.2
    rw [jump_zp hw (jump_pos_time hj.ne')] at hj
    exact neg_pos.1 hj⟩
  have hφ : Function.Injective φ := fun a b h =>
    Subtype.ext (NNReal.coe_injective (show ((a : ℝ≥0) : ℝ) = ((b : ℝ≥0) : ℝ) from congrArg (fun r : falls _ => (r : ℝ)) h))
  rw [← hφ.tsum_eq]
  · refine tsum_congr fun v => ?_
    have hj : 0 < jump (zp w) v := v.2
    have hv := jump_pos_time hj.ne'
    rw [jump_zp hw hv]
    refine indicator_eq_indicator ?_ rfl
    show (((((v : ℝ≥0) : ℝ).toNNReal, -jump w ((v : ℝ≥0) : ℝ)) : ℝ≥0 × ℝ) ∈ A ∧ (0 : ℝ) < ((v : ℝ≥0) : ℝ)) ↔ _
    rw [Real.toNNReal_coe]
    exact and_iff_left (NNReal.coe_pos.2 hv)
  · intro r hr
    have h : (0 : ℝ) < r := (mem_of_indicator_ne_zero hr).2
    have hj : jump w r < 0 := r.2
    refine ⟨⟨(r : ℝ).toNNReal, ?_⟩, Subtype.ext (Real.coe_toNNReal _ h.le)⟩
    show 0 < jump (zp w) _
    rw [jump_zp hw (Real.toNNReal_pos.2 h), Real.coe_toNNReal _ h.le]
    exact neg_pos.2 hj

/-- The jumps of the half before zero, from the list. -/
theorem jumps_zm {w : ℝ → ℝ} (hw : IsCadlag w) (m : ℝ → 𝓓) :
    ((fallList w m).restrict {q | q.1 < 0}).map bf = markMeasure (jumps (zm w)) (jump (zm w)) := by
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply measurable_bf hA, Measure.restrict_apply (measurable_bf hA),
    fallList_apply _ _ ((measurable_bf hA).inter (measurableSet_before 0)), markMeasure_apply _ _ hA]
  let φ : jumps (zm w) → falls w := fun v => ⟨-((v : ℝ≥0) : ℝ), by
    have hj : 0 < jump (zm w) v := v.2
    rw [jump_zm hw (jump_pos_time hj.ne')] at hj
    exact neg_pos.1 hj⟩
  have hφ : Function.Injective φ := fun a b h => Subtype.ext (NNReal.coe_injective (neg_injective (congrArg (fun r : falls _ => (r : ℝ)) h)))
  rw [← hφ.tsum_eq]
  · refine tsum_congr fun v => ?_
    have hj : 0 < jump (zm w) v := v.2
    have hv := jump_pos_time hj.ne'
    rw [jump_zm hw hv]
    refine indicator_eq_indicator ?_ rfl
    show ((((-(-((v : ℝ≥0) : ℝ))).toNNReal, -jump w (-((v : ℝ≥0) : ℝ))) : ℝ≥0 × ℝ) ∈ A ∧ -((v : ℝ≥0) : ℝ) < 0) ↔ _
    rw [neg_neg, Real.toNNReal_coe]
    exact and_iff_left (neg_neg_of_pos (NNReal.coe_pos.2 hv))
  · intro r hr
    have h : (r : ℝ) < 0 := (mem_of_indicator_ne_zero hr).2
    have hj : jump w r < 0 := r.2
    have hr' : -(((-(r : ℝ)).toNNReal : ℝ≥0) : ℝ) = r := by rw [Real.coe_toNNReal _ (neg_nonneg.2 h.le), neg_neg]
    refine ⟨⟨(-(r : ℝ)).toNNReal, ?_⟩, Subtype.ext hr'⟩
    show 0 < jump (zm w) _
    rw [jump_zm hw (Real.toNNReal_pos.2 (neg_pos.2 h)), hr']
    exact neg_pos.2 hj

end MoT.S35S1
