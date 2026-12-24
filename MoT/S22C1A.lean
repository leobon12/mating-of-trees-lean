import IGBlueprint.S32Contour
import IGBlueprint.S76QuantumData

/-!
# 22.C1, part A: a list of disjoint time intervals with null complement

`Ivl I o d`: the intervals `(o n, d n)`, `n ∈ I`, of the beads of a half in outward time. `Res` is the set of the residual times `t ≥ 0`, in no
open interval. Only order and Lebesgue measure on the line are used here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace MoT.S22C1

/-- Compact intervals `[o n, d n]`, `n ∈ I`, in `(0,∞)`, pairwise disjoint; the times off the open ones are null; there are such intervals before
every positive time. -/
structure Ivl (I : Set ℕ) (o d : ℕ → ℝ) : Prop where
  pos : ∀ n ∈ I, 0 < o n
  lt : ∀ n ∈ I, o n < d n
  disj : ∀ n ∈ I, ∀ m ∈ I, n ≠ m → d n < o m ∨ d m < o n
  null : volume (Ici (0 : ℝ) \ ⋃ n ∈ I, Ioo (o n) (d n)) = 0
  start : ∀ u : ℝ, 0 < u → ∃ n ∈ I, d n ≤ u

/-- The residual times. -/
def Res (I : Set ℕ) (o d : ℕ → ℝ) : Set ℝ := {t | 0 ≤ t ∧ ∀ n ∈ I, t ∉ Ioo (o n) (d n)}

variable {I : Set ℕ} {o d : ℕ → ℝ}

namespace Ivl

theorem opening (H : Ivl I o d) {n : ℕ} (hn : n ∈ I) : o n ∈ Res I o d := by
  refine ⟨(H.pos n hn).le, fun m hm h => ?_⟩
  by_cases e : n = m
  · subst e; exact lt_irrefl _ h.1
  · have := H.lt n hn
    rcases H.disj n hn m hm e with h1 | h1 <;> linarith [h.1, h.2]

theorem closing (H : Ivl I o d) {n : ℕ} (hn : n ∈ I) : d n ∈ Res I o d := by
  refine ⟨((H.pos n hn).trans (H.lt n hn)).le, fun m hm h => ?_⟩
  by_cases e : n = m
  · subst e; exact lt_irrefl _ h.2
  · have := H.lt n hn
    rcases H.disj n hn m hm e with h1 | h1 <;> linarith [h.1, h.2]

/-- After a residual time there are intervals at once. -/
theorem after (H : Ivl I o d) {s w : ℝ} (hs : s ∈ Res I o d) (hw : s < w) : ∃ n ∈ I, s ≤ o n ∧ o n < w := by
  by_contra hc
  push Not at hc
  have h1 : Ioo s w ⊆ Ici (0 : ℝ) \ ⋃ n ∈ I, Ioo (o n) (d n) := fun p hp => by
    refine ⟨hs.1.trans hp.1.le, fun h => ?_⟩
    simp only [mem_iUnion] at h
    obtain ⟨n, hn, h⟩ := h
    have h2 : s ≤ o n := not_lt.1 fun h' => hs.2 n hn ⟨h', hp.1.trans h.2⟩
    exact absurd (hc n hn h2) (not_le.2 (h.1.trans hp.2))
  have h2 := measure_mono_null h1 H.null
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
  linarith

/-- Between two residual times there is an interval. -/
theorem between (H : Ivl I o d) {s t : ℝ} (hs : s ∈ Res I o d) (ht : t ∈ Res I o d) (h : s < t) : ∃ n ∈ I, s ≤ o n ∧ d n ≤ t := by
  obtain ⟨n, hn, h1, h2⟩ := H.after hs h
  exact ⟨n, hn, h1, not_lt.1 fun h' => ht.2 n hn ⟨h2, h'⟩⟩

/-- There is an interval after every time. -/
theorem beyond (H : Ivl I o d) {t : ℝ} (ht : 0 ≤ t) : ∃ n ∈ I, t ≤ o n := by
  by_cases h : t ∈ Res I o d
  · obtain ⟨n, hn, h1, -⟩ := H.after h (lt_add_one t)
    exact ⟨n, hn, h1⟩
  · simp only [Res, Set.mem_ofPred_eq, not_and, not_forall, not_not] at h
    obtain ⟨m, hm, h1⟩ := h ht
    obtain ⟨n, hn, h2, -⟩ := H.after (H.closing hm) (lt_add_one _)
    exact ⟨n, hn, h1.2.le.trans h2⟩

theorem isClosed_res : IsClosed (Res I o d) := by
  have e : Res I o d = Ici 0 ∩ ⋂ n ∈ I, (Ioo (o n) (d n))ᶜ := by ext t; simp [Res]
  rw [e]
  exact isClosed_Ici.inter (isClosed_biInter fun n _ => isOpen_Ioo.isClosed_compl)

/-- Every residual time is a limit of closing times. -/
theorem res_subset_closure (H : Ivl I o d) : Res I o d ⊆ closure (d '' I) := by
  intro t ht
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨n, hn, h1⟩ := H.start (ε / 2) (by positivity)
    have h2 := (H.pos n hn).trans (H.lt n hn)
    exact ⟨d n, ⟨n, hn, rfl⟩, by rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos h2]; linarith⟩
  · refine Metric.mem_closure_iff.2 fun ε hε => ?_
    -- a point of the null complement cannot fill the interval before `t`
    set s := max (t - ε) 0 with hs
    have hst : s < t := max_lt (by linarith) h0
    have h3 : ¬ Ioo s t ⊆ Ici (0 : ℝ) \ ⋃ n ∈ I, Ioo (o n) (d n) := fun h => by
      have h2 := measure_mono_null h H.null
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
      linarith
    obtain ⟨p, hp, h4⟩ := not_subset.1 h3
    have h5 : 0 ≤ p := (le_max_right _ _).trans hp.1.le
    simp only [Set.mem_sdiff, mem_Ici, h5, true_and, not_not, mem_iUnion] at h4
    obtain ⟨n, hn, h4⟩ := h4
    have h6 : d n ≤ t := not_lt.1 fun h' => ht.2 n hn ⟨h4.1.trans hp.2, h'⟩
    have h7 : t - ε < d n := ((le_max_left _ _).trans_lt hp.1).trans h4.2
    exact ⟨d n, ⟨n, hn, rfl⟩, by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith⟩

/-- Of two different intervals one closes before the other opens. -/
theorem le_iff (H : Ivl I o d) {n m : ℕ} (hn : n ∈ I) (hm : m ∈ I) (h : d m ≤ d n) (hne : m ≠ n) : d m < o n := by
  have := H.lt n hn
  rcases H.disj m hm n hn hne with h1 | h1
  · exact h1
  · linarith [H.lt m hm]

/-- The lengths of the intervals closed by a residual time add up to it. -/
theorem sum_len (H : Ivl I o d) {t : ℝ} (ht : t ∈ Res I o d) :
    (∑' n, if n ∈ I ∧ d n ≤ t then ENNReal.ofReal (d n - o n) else 0) = ENNReal.ofReal t := by
  have h1 : volume (⋃ n, if n ∈ I ∧ d n ≤ t then Ioo (o n) (d n) else ∅) = ENNReal.ofReal t := by
    refine le_antisymm ?_ ?_
    · refine (measure_mono (t := Icc 0 t) ?_).trans (by rw [Real.volume_Icc, sub_zero])
      refine iUnion_subset fun n => ?_
      split_ifs with h
      · exact fun p hp => ⟨((H.pos n h.1).trans hp.1).le, (hp.2.trans_le h.2).le⟩
      · exact empty_subset _
    · have h2 : Ioo 0 t ⊆ (⋃ n, if n ∈ I ∧ d n ≤ t then Ioo (o n) (d n) else ∅) ∪ (Ici (0 : ℝ) \ ⋃ n ∈ I, Ioo (o n) (d n)) := by
        intro p hp
        by_cases h : p ∈ ⋃ n ∈ I, Ioo (o n) (d n)
        · left
          simp only [mem_iUnion] at h
          obtain ⟨n, hn, h⟩ := h
          have : d n ≤ t := not_lt.1 fun h' => ht.2 n hn ⟨h.1.trans hp.2, h'⟩
          exact mem_iUnion.2 ⟨n, by rw [ite_eq_left ⟨hn, this⟩]; exact h⟩
        · exact Or.inr ⟨hp.1.le, h⟩
      calc ENNReal.ofReal t = volume (Ioo 0 t) := by rw [Real.volume_Ioo, sub_zero]
        _ ≤ _ := measure_mono h2
        _ ≤ _ := measure_union_le _ _
        _ = _ := by rw [H.null, add_zero]
  rw [← h1, measure_iUnion]
  · refine tsum_congr fun n => ?_
    split_ifs
    · rw [Real.volume_Ioo]
    · simp
  · intro n m hnm
    simp only [Function.onFun]
    split_ifs with h h' <;> try first | exact Set.disjoint_empty _ | exact Set.empty_disjoint _
    refine Set.disjoint_left.2 fun p hp hq => ?_
    rcases H.disj n h.1 m h'.1 hnm with h1 | h1 <;> linarith [hp.1, hp.2, hq.1, hq.2]
  · intro n
    split_ifs
    · exact measurableSet_Ioo
    · exact MeasurableSet.empty

/-! ## Sums of sizes over the intervals closed by a time -/

/-- `S t`: the sum of the sizes `L n` over the intervals closed by `t`. -/
def _root_.MoT.S22C1.upto (I : Set ℕ) (d : ℕ → ℝ) (L : ℕ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ := ∑' n, if n ∈ I ∧ d n ≤ t then L n else 0

theorem _root_.MoT.S22C1.upto_mono (L : ℕ → ℝ≥0∞) {s t : ℝ} (h : s ≤ t) : upto I d L s ≤ upto I d L t :=
  ENNReal.tsum_le_tsum fun n => by
    by_cases h1 : n ∈ I ∧ d n ≤ s
    · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2.trans h⟩]
    · rw [ite_eq_right h1]; exact zero_le

/-- One more interval between `s` and `t` adds its size. -/
theorem upto_add (H : Ivl I o d) (L : ℕ → ℝ≥0∞) {s t : ℝ} {n : ℕ} (hn : n ∈ I) (h1 : s ≤ o n) (h2 : d n ≤ t) :
    upto I d L s + L n ≤ upto I d L t := by
  have h3 := H.lt n hn
  have e : L n = ∑' m, if m = n then L m else 0 := by rw [tsum_ite_eq]
  rw [e, upto, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun m => ?_
  by_cases h4 : m = n
  · subst h4
    rw [ite_eq_right fun h => absurd h.2 (by linarith), ite_eq_left rfl, ite_eq_left ⟨hn, h2⟩, zero_add]
  · rw [ite_eq_right h4, add_zero]
    by_cases h1' : m ∈ I ∧ d m ≤ s
    · rw [ite_eq_left h1', ite_eq_left ⟨h1'.1, by linarith [h1'.2]⟩]
    · rw [ite_eq_right h1']; exact zero_le

/-- The sum jumps at a closing time by exactly the size of the interval. -/
theorem upto_closing (H : Ivl I o d) (L : ℕ → ℝ≥0∞) {n : ℕ} (hn : n ∈ I) : upto I d L (d n) = upto I d L (o n) + L n := by
  refine le_antisymm ?_ (H.upto_add L hn le_rfl le_rfl)
  have e : L n = ∑' m, if m = n then L m else 0 := by rw [tsum_ite_eq]
  rw [e, upto, upto, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun m => ?_
  by_cases h4 : m = n
  · subst h4
    rw [ite_eq_left ⟨hn, le_rfl⟩, ite_eq_left rfl]; exact le_add_self
  · rw [ite_eq_right h4, add_zero]
    by_cases h1 : m ∈ I ∧ d m ≤ d n
    · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, (H.le_iff hn h1.1 h1.2 h4).le⟩]
    · rw [ite_eq_right h1]; exact zero_le

/-- **The values of the sums at the residual times are Lebesgue null**: a sum of jumps has a null range. -/
theorem null_range (H : Ivl I o d) (L : ℕ → ℝ≥0∞) (hf : ∀ t ∈ Res I o d, upto I d L t < ⊤) :
    volume ((fun t => (upto I d L t).toReal) '' Res I o d) = 0 := by
  set Y : ℝ → ℝ := fun t => (upto I d L t).toReal with hY
  have hm : ∀ s t, t ∈ Res I o d → s ≤ t → Y s ≤ Y t := fun s t ht h => ENNReal.toReal_mono (hf t ht).ne (upto_mono L h)
  have hj : ∀ n ∈ I, Y (d n) = Y (o n) + (L n).toReal := fun n hn => by
    have h1 := hf _ (H.closing hn)
    have h2 := H.upto_closing L hn
    rw [h2] at h1
    simp only [hY, h2]
    exact ENNReal.toReal_add (ENNReal.add_lt_top.1 h1).1.ne (ENNReal.add_lt_top.1 h1).2.ne
  have hL : ∀ n ∈ I, L n ≠ ⊤ := fun n hn => by
    have h1 := hf _ (H.closing hn)
    rw [H.upto_closing L hn] at h1
    exact (ENNReal.add_lt_top.1 h1).2.ne
  have key : ∀ N ∈ I, volume (Y '' (Res I o d ∩ Iic (d N))) = 0 := by
    intro N hN
    set J : ℕ → Set ℝ := fun n => if n ∈ I ∧ d n ≤ d N then Ioo (Y (o n)) (Y (d n)) else ∅ with hJ
    have hJm : ∀ n, MeasurableSet (J n) := fun n => by
      simp only [hJ]; split_ifs
      · exact measurableSet_Ioo
      · exact MeasurableSet.empty
    have hJd : Pairwise (Function.onFun Disjoint J) := fun n m hnm => by
      simp only [Function.onFun, hJ]
      split_ifs with h h' <;> try first | exact Set.disjoint_empty _ | exact Set.empty_disjoint _
      refine Set.disjoint_left.2 fun p hp hq => ?_
      rcases H.disj n h.1 m h'.1 hnm with h1 | h1
      · have := hm _ _ (H.opening h'.1) h1.le; linarith [hp.2, hq.1]
      · have := hm _ _ (H.opening h.1) h1.le; linarith [hp.1, hq.2]
    have hJv : volume (⋃ n, J n) = ENNReal.ofReal (Y (d N)) := by
      rw [measure_iUnion hJd hJm, hY, ENNReal.ofReal_toReal (hf _ (H.closing hN)).ne]
      refine tsum_congr fun n => ?_
      simp only [hJ]
      split_ifs with h
      · rw [Real.volume_Ioo, hj n h.1, add_sub_cancel_left, ENNReal.ofReal_toReal (hL n h.1)]
      · simp
    have hsub : Y '' (Res I o d ∩ Iic (d N)) ⊆ Icc 0 (Y (d N)) \ ⋃ n, J n := by
      rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
      refine ⟨⟨ENNReal.toReal_nonneg, hm _ _ (H.closing hN) ht'⟩, fun h => ?_⟩
      obtain ⟨n, h⟩ := mem_iUnion.1 h
      simp only [hJ] at h
      split_ifs at h with h1
      · rcases lt_or_ge (o n) t with h2 | h2
        · have h3 : d n ≤ t := not_lt.1 fun h' => ht.2 n h1.1 ⟨h2, h'⟩
          exact absurd h.2 (not_lt.2 (hm _ _ ht h3))
        · exact absurd h.1 (not_lt.2 (hm _ _ (H.opening h1.1) h2))
      · exact h
    have hin : ⋃ n, J n ⊆ Icc 0 (Y (d N)) := by
      refine iUnion_subset fun n => ?_
      simp only [hJ]
      split_ifs with h
      · exact fun p hp => ⟨ENNReal.toReal_nonneg.trans hp.1.le, hp.2.le.trans (hm _ _ (H.closing hN) h.2)⟩
      · exact empty_subset _
    refine measure_mono_null hsub ?_
    rw [measure_sdiff hin (MeasurableSet.iUnion hJm).nullMeasurableSet (by rw [hJv]; exact ENNReal.ofReal_ne_top), hJv, Real.volume_Icc, sub_zero,
      tsub_self]
  have hcov : Y '' Res I o d ⊆ ⋃ N ∈ I, Y '' (Res I o d ∩ Iic (d N)) := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨N, hN, h⟩ := H.beyond ht.1
    exact mem_biUnion hN ⟨t, ⟨ht, h.trans (H.lt N hN).le⟩, rfl⟩
  exact measure_mono_null hcov ((measure_biUnion_null_iff I.to_countable).2 key)

end Ivl

end MoT.S22C1
