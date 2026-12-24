import MoT.LevLadderDef

/-!
# 32.L1a, the deterministic half: the zero set of `y - inf y` for a path without upward jumps

`Nice y`: right continuous and lower semicontinuous. Such a path attains its infimum on every compact interval, `infSet y` is closed, and
it meets `[s,t]` exactly if `inf_{[s,t]} y ≤ inf_{[0,s]} y`; this is read along countably many times (`Meets`). So the next-point function of
`infSet y` is a measurable function `nxt` of the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L1A

open MoT.Lev

/-- Right continuous and lower semicontinuous: a right continuous path without upward jumps. -/
structure Nice (y : ℝ≥0 → ℝ) : Prop where
  right : ∀ t, ContinuousWithinAt y (Ici t) t
  lsc : LowerSemicontinuous y

/-- A path with left limits, right continuous, whose negative has no downward jumps, is `Nice`. -/
theorem nice_of_neg {y : ℝ≥0 → ℝ} (h : IsCadlag fun t => -y t) (hj : ∀ t, 0 ≤ jump (fun t => -y t) t) : Nice y := by
  have hr : ∀ t, ContinuousWithinAt y (Ici t) t := fun t => by
    have h1 : ContinuousWithinAt (fun t => -y t) (Ici t) t := continuousWithinAt_Ioi_iff_Ici.1 (h.isRightContinuous t)
    exact h1.neg.congr (fun u _ => (neg_neg _).symm) (neg_neg _).symm
  refine ⟨hr, fun t c hc => ?_⟩
  have h2 : ∀ᶠ u in 𝓝[≥] t, c < y u := (hr t).tendsto.eventually (lt_mem_nhds hc)
  have h3 : ∀ᶠ u in 𝓝[<] t, c < y u := by
    have hl := h.tendsto_nhdsLT_leftLim t
    have h4 : Function.leftLim (fun t => -y t) t < -c := by
      have := hj t
      unfold jump at this
      linarith
    filter_upwards [hl.eventually (gt_mem_nhds h4)] with u hu
    linarith
  rw [← nhdsLT_sup_nhdsGE]
  exact Filter.eventually_sup.2 ⟨h3, h2⟩

variable {y : ℝ≥0 → ℝ}

theorem Nice.attains (h : Nice y) {s t : ℝ≥0} (hst : s ≤ t) : ∃ u ∈ Icc s t, ∀ r ∈ Icc s t, y u ≤ y r := by
  obtain ⟨u, hu, hm⟩ := (h.lsc.lowerSemicontinuousOn (Icc s t)).exists_isMinOn (nonempty_Icc.2 hst) isCompact_Icc
  exact ⟨u, hu, fun r hr => hm hr⟩

theorem Nice.mem_iff (h : Nice y) {t : ℝ≥0} : t ∈ infSet y ↔ ∀ r ≤ t, y t ≤ y r := by
  obtain ⟨u, hu, hm⟩ := h.attains (zero_le : 0 ≤ t)
  have hb : BddBelow (y '' Icc 0 t) := ⟨y u, by rintro _ ⟨r, hr, rfl⟩; exact hm r hr⟩
  constructor
  · intro ht r hr
    rw [show y t = infOn y 0 t from ht]
    exact csInf_le hb ⟨r, ⟨zero_le, hr⟩, rfl⟩
  · intro ht
    refine le_antisymm (le_csInf ⟨y t, t, ⟨zero_le, le_rfl⟩, rfl⟩ ?_) (csInf_le hb ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩)
    rintro _ ⟨r, hr, rfl⟩
    exact ht r hr.2

theorem Nice.zero_mem (h : Nice y) : (0 : ℝ≥0) ∈ infSet y :=
  h.mem_iff.2 fun r hr => by rw [nonpos_iff_eq_zero.1 hr]

theorem Nice.isClosed (h : Nice y) : IsClosed (infSet y) := by
  refine isClosed_of_closure_subset fun t ht => h.mem_iff.2 fun r hr => ?_
  by_contra hlt
  rw [not_le] at hlt
  have hrt : r < t := lt_of_le_of_ne hr (by rintro rfl; exact lt_irrefl _ hlt)
  obtain ⟨u, ⟨h1, h2⟩, hu⟩ := mem_closure_iff_nhds.1 ht _ (Filter.inter_mem (h.lsc t _ hlt) (lt_mem_nhds hrt))
  exact absurd (h.mem_iff.1 hu r (le_of_lt h2)) (not_le.2 h1)

theorem Nice.unbdd (h : Nice y) (hb : ¬ BddBelow (range y)) : ¬ BddAbove (infSet y) := by
  rintro ⟨T, hT⟩
  obtain ⟨u, hu, hm⟩ := h.attains (zero_le : 0 ≤ T)
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := not_bddBelow_iff.1 hb (y u)
  obtain ⟨v, hv, hmv⟩ := h.attains (zero_le : 0 ≤ t)
  have h1 : v ∈ infSet y := h.mem_iff.2 fun r hr => hmv r ⟨zero_le, hr.trans hv.2⟩
  have h2 := hm v ⟨zero_le, hT h1⟩
  have h3 := hmv t ⟨zero_le, le_rfl⟩
  linarith

/-- Restart: after a zero `s` the zero set is that of the increments. -/
theorem Nice.shift (h : Nice y) (s : ℝ≥0) : Nice fun t => y (s + t) - y s := by
  refine ⟨fun t => ?_, ?_⟩
  · have h1 : ContinuousWithinAt (fun t => y (s + t)) (Ici t) t :=
      ContinuousWithinAt.comp (t := Ici (s + t)) (h.right (s + t)) (by fun_prop) fun u hu => add_le_add_right (mem_Ici.1 hu) s
    exact h1.sub continuousWithinAt_const
  · intro t c hc
    have h1 : c + y s < y (s + t) := by linarith
    have h2 : Tendsto (fun t => s + t) (𝓝 t) (𝓝 (s + t)) := (by fun_prop : Continuous fun t => s + t).tendsto t
    filter_upwards [h2.eventually (h.lsc (s + t) _ h1)] with u hu
    linarith

theorem Nice.shiftSet_eq (h : Nice y) {s : ℝ≥0} (hs : s ∈ infSet y) :
    shiftSet (infSet y) s = infSet fun t => y (s + t) - y s := by
  ext t
  rw [(h.shift s).mem_iff, shiftSet, mem_ofPred_eq, h.mem_iff]
  constructor
  · intro ht r hr
    linarith [ht (s + r) (add_le_add_right hr s)]
  · intro ht r hr
    rcases le_total s r with h1 | h1
    · have := ht (r - s) (tsub_le_iff_left.2 hr)
      rw [add_tsub_cancel_of_le h1] at this
      linarith
    · have h2 := h.mem_iff.1 hs r h1
      have h3 := ht 0 zero_le
      rw [add_zero] at h3
      linarith

/-- Change of scale. -/
theorem Nice.scale (h : Nice y) {a c : ℝ≥0} (ha : 0 < a) : Nice fun t => (a : ℝ) * y (c * t) := by
  refine ⟨fun t => ?_, ?_⟩
  · have h1 : ContinuousWithinAt (fun t => y (c * t)) (Ici t) t :=
      ContinuousWithinAt.comp (t := Ici (c * t)) (h.right (c * t)) (by fun_prop) fun u hu => mul_le_mul_right (mem_Ici.1 hu) c
    exact continuousWithinAt_const.mul h1
  · intro t b hb
    have ha' : (0 : ℝ) < a := ha
    have h1 : b / a < y (c * t) := (div_lt_iff₀' ha').2 hb
    have h2 : Tendsto (fun t => c * t) (𝓝 t) (𝓝 (c * t)) := (by fun_prop : Continuous fun t => c * t).tendsto t
    filter_upwards [h2.eventually (h.lsc (c * t) _ h1)] with u hu
    exact (div_lt_iff₀' ha').1 hu

theorem Nice.scale_set (h : Nice y) {a c : ℝ≥0} (ha : 0 < a) (hc : 0 < c) :
    (fun t => c * t) '' infSet y = infSet fun t => (a : ℝ) * y (c⁻¹ * t) := by
  have ha' : (0 : ℝ) < a := ha
  ext t
  rw [(h.scale (c := c⁻¹) ha).mem_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩ r hr
    dsimp only at hr ⊢
    rw [inv_mul_cancel_left₀ hc.ne']
    exact mul_le_mul_of_nonneg_left (h.mem_iff.1 hu _ ((inv_mul_le_iff₀ hc).2 hr)) ha'.le
  · intro ht
    refine ⟨c⁻¹ * t, h.mem_iff.2 fun r hr => ?_, mul_inv_cancel_left₀ hc.ne' t⟩
    have := ht (c * r) (by rwa [le_inv_mul_iff₀ hc] at hr)
    rw [inv_mul_cancel_left₀ hc.ne'] at this
    exact le_of_mul_le_mul_left this ha'

/-! ## The zero set along countably many times -/

/-- Countably many times of `[s,t]`: both ends and a dense sequence. -/
def times (s t : ℝ≥0) : Set ℝ≥0 := {s, t} ∪ (range (TopologicalSpace.denseSeq ℝ≥0) ∩ Icc s t)

theorem times_countable (s t : ℝ≥0) : (times s t).Countable :=
  ((countable_singleton t).insert s).union ((countable_range _).mono inter_subset_left)

theorem times_sub {s t : ℝ≥0} (hst : s ≤ t) : times s t ⊆ Icc s t := by
  rintro r ((rfl | rfl) | h)
  · exact ⟨le_rfl, hst⟩
  · exact ⟨hst, le_rfl⟩
  · exact h.2

/-- The values at `times` come below every number which is above some value. -/
theorem Nice.exists_times (h : Nice y) {s t u : ℝ≥0} (hu : u ∈ Icc s t) {c : ℝ} (hc : y u < c) : ∃ r ∈ times s t, y r < c := by
  rcases eq_or_lt_of_le hu.2 with rfl | hut
  · exact ⟨u, .inl (.inr rfl), hc⟩
  · have h1 : ∀ᶠ r in 𝓝[>] u, y r < c := ((h.right u).mono Ioi_subset_Ici_self).tendsto.eventually (gt_mem_nhds hc)
    obtain ⟨v, hv, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hut).1 h1
    obtain ⟨r, hrd⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open (isOpen_Ioo (a := u) (b := min v t))
      (nonempty_Ioo.2 (lt_min hv hut))
    exact ⟨_, .inr ⟨⟨r, rfl⟩, hu.1.trans hrd.1.le, (hrd.2.trans_le (min_le_right _ _)).le⟩, hsub ⟨hrd.1, hrd.2.trans_le (min_le_left _ _)⟩⟩

/-- `inf_{[s,t]} y ≤ inf_{[0,s]} y`, along `times`. -/
def Meets (s t : ℝ≥0) : Set (ℝ≥0 → ℝ) :=
  {y | ∀ r ∈ times 0 s, ∀ n : ℕ, ∃ r' ∈ times s t, y r' < y r + 1 / ((n : ℝ) + 1)}

theorem Nice.meets_iff (h : Nice y) {s t : ℝ≥0} (hst : s ≤ t) : y ∈ Meets s t ↔ (infSet y ∩ Icc s t).Nonempty := by
  constructor
  · intro hy
    obtain ⟨u, hu, hm⟩ := h.attains hst
    have hle : ∀ r ≤ s, y u ≤ y r := by
      intro r hr
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨q, hq, hqu⟩ := h.exists_times (s := 0) (t := s) ⟨zero_le, hr⟩ hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hqu)
      obtain ⟨r', hr', h1⟩ := hy q hq n
      linarith [hm r' (times_sub hst hr')]
    refine ⟨u, h.mem_iff.2 fun r hr => ?_, hu⟩
    rcases le_total r s with h1 | h1
    · exact hle r h1
    · exact hm r ⟨h1, hr.trans hu.2⟩
  · rintro ⟨u, hu, hust⟩ r hr n
    have h1 := h.mem_iff.1 hu r ((times_sub zero_le hr).2.trans hust.1)
    have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact h.exists_times hust (by linarith)

/-- `Meets s t` is known from the values up to the time `t`. -/
theorem measurableSet_meets {T : Type*} [MeasurableSpace T] {f : T → ℝ≥0 → ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (hf : ∀ u ≤ t, Measurable fun x => f x u) : MeasurableSet {x | f x ∈ Meets s t} := by
  have : {x | f x ∈ Meets s t} =
      ⋂ r ∈ times 0 s, ⋂ n : ℕ, ⋃ r' ∈ times s t, {x | f x r' < f x r + 1 / ((n : ℝ) + 1)} := by
    ext x
    simp only [Meets, mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
  rw [this]
  refine .biInter (times_countable 0 s) fun r hr => .iInter fun n => .biUnion (times_countable s t) fun r' hr' => ?_
  exact measurableSet_lt (hf r' (times_sub hst hr').2) ((hf r ((times_sub zero_le hr).2.trans hst)).add_const _)

/-- The next-point function of `infSet y`, read from `Meets`. -/
def nxt (y : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ≥0 :=
  (⨅ n : ℕ, if t ≤ TopologicalSpace.denseSeq ℝ≥0 n ∧ y ∈ Meets t (TopologicalSpace.denseSeq ℝ≥0 n) then
    (TopologicalSpace.denseSeq ℝ≥0 n : ℝ≥0∞) else ⊤).toNNReal

theorem measurable_nxt : Measurable nxt := by
  refine measurable_pi_iff.2 fun t => ENNReal.measurable_toNNReal.comp (.iInf fun n => ?_)
  by_cases h : t ≤ TopologicalSpace.denseSeq ℝ≥0 n
  · simp only [h, true_and]
    exact Measurable.ite (measurableSet_meets h fun u _ => measurable_pi_apply u) measurable_const measurable_const
  · simp only [h, false_and, ite_false]
    exact measurable_const

theorem Nice.next_eq (h : Nice y) (hb : ¬ BddAbove (infSet y)) : next (infSet y) = nxt y := by
  funext t
  have hne : (infSet y ∩ Ici t).Nonempty := by
    obtain ⟨u, hu, htu⟩ := not_bddAbove_iff.1 hb t
    exact ⟨u, hu, htu.le⟩
  have hmem : next (infSet y) t ∈ infSet y ∩ Ici t := (h.isClosed.inter isClosed_Ici).csInf_mem hne (OrderBot.bddBelow _)
  unfold nxt
  suffices hs : (⨅ n : ℕ, if t ≤ TopologicalSpace.denseSeq ℝ≥0 n ∧ y ∈ Meets t (TopologicalSpace.denseSeq ℝ≥0 n) then
    (TopologicalSpace.denseSeq ℝ≥0 n : ℝ≥0∞) else ⊤) = (next (infSet y) t : ℝ≥0∞) by rw [hs, ENNReal.toNNReal_coe]
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_iInf fun n => ?_)
  · obtain ⟨c', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
    rw [ENNReal.coe_lt_coe] at h1
    obtain ⟨n, hn1, hn2⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open (isOpen_Ioo (a := next (infSet y) t) (b := c'))
      (nonempty_Ioo.2 h1)
    have h3 : t ≤ TopologicalSpace.denseSeq ℝ≥0 n := le_trans hmem.2 hn1.le
    refine lt_of_le_of_lt (iInf_le _ n) ?_
    rw [ite_eq_left ⟨h3, (h.meets_iff h3).2 ⟨_, hmem.1, hmem.2, hn1.le⟩⟩]
    exact lt_trans (ENNReal.coe_lt_coe.2 hn2) h2
  · split_ifs with hn
    · obtain ⟨u, hu, hu2⟩ := (h.meets_iff hn.1).1 hn.2
      have h1 : next (infSet y) t ≤ u := csInf_le (OrderBot.bddBelow _) ⟨hu, hu2.1⟩
      exact ENNReal.coe_le_coe.2 (h1.trans hu2.2)
    · exact le_top

end MoT.S32L1A
