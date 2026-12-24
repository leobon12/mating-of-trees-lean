import MoT.S33J1A

/-!
# Piece 29.N2, part A: passage times as measurable functions, and the line (deterministic)

* `hit x q a`: the first time after `q` at which the path is below the level `a`, read from countably many times. For a right continuous
  path it is the infimum over all times (`hit_eq`).
* `circle_hit`, `line_hit`: every passage time of a circle or of the line is a `hit`.
* `line_bad`: all but countably many positions of the line have one contour time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S29N2

open MoT.Lev

variable {x : ℝ≥0 → ℝ}

/-- A dense sequence of times. -/
def den : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0

theorem exists_den {a b : ℝ≥0} (h : a < b) : ∃ n, a < den n ∧ den n < b := by
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h)
  exact ⟨n, hn⟩

/-- The first time after `q` at which the path is below `a`, over the dense sequence of times. -/
def hit (x : ℝ≥0 → ℝ) (q : ℝ≥0) (a : ℝ) : ℝ≥0 :=
  (⨅ n, if q ≤ den n ∧ x (den n) < a then ((den n : ℝ≥0) : ℝ≥0∞) else ⊤).toNNReal

theorem measurable_hit {Z : Type*} [MeasurableSpace Z] {X : Z → ℝ≥0 → ℝ} (hX : ∀ t, Measurable fun z => X z t) {a : Z → ℝ} (ha : Measurable a)
    (q : ℝ≥0) : Measurable fun z => hit (X z) q (a z) := by
  refine (Measurable.iInf fun n => ?_).ennreal_toNNReal
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (MeasurableSet.const (q ≤ den n)).inter (measurableSet_lt (hX _) ha)

theorem hit_eq (hx : IsCadlag x) {q : ℝ≥0} {a : ℝ} (hne : {t | q ≤ t ∧ x t < a}.Nonempty) : hit x q a = sInf {t | q ≤ t ∧ x t < a} := by
  suffices h : (⨅ n, if q ≤ den n ∧ x (den n) < a then ((den n : ℝ≥0) : ℝ≥0∞) else ⊤) = ((sInf {t | q ≤ t ∧ x t < a} : ℝ≥0) : ℝ≥0∞) by
    rw [hit, h, ENNReal.toNNReal_coe]
  refine le_antisymm (le_of_forall_gt fun b hb => ?_) (le_iInf fun n => ?_)
  · obtain ⟨b', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hb
    obtain ⟨t, ht, htb⟩ := exists_lt_of_csInf_lt hne (ENNReal.coe_lt_coe.1 h1)
    have h3 : Tendsto x (𝓝[>] t) (𝓝 (x t)) := hx.1 t
    obtain ⟨t', ht', h4⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' htb).1 (h3.eventually (gt_mem_nhds ht.2))
    obtain ⟨n, h5, h6⟩ := exists_den (lt_min htb ht')
    refine (iInf_le _ n).trans_lt ?_
    rw [ite_eq_left ⟨ht.1.trans h5.le, h4 ⟨h5, h6.trans_le (min_le_right _ _)⟩⟩]
    exact (ENNReal.coe_lt_coe.2 (h6.trans_le (min_le_left _ _))).trans h2
  · split_ifs with h
    · exact ENNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) h)
    · exact le_top

/-- The passage at a height of a circle is the first passage after a time of the dense sequence. -/
theorem circle_hit (hx : IsCadlag x) (hc : IsLooptreeCore x) {r : ℝ≥0} (hr : r ∈ jumps x) {u : ℝ} (hu : u ∈ Ioo 0 (Lev.jump x r)) :
    ∃ n, circleTime x r u = hit x (den n) (Function.leftLim x r + u) := by
  have h1 : Function.leftLim x r + u < x r := by have := hu.2; unfold Lev.jump at this; linarith
  have h3 : Tendsto x (𝓝[>] r) (𝓝 (x r)) := hx.1 r
  obtain ⟨t', ht', h4⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one r)).1 (h3.eventually (lt_mem_nhds h1))
  obtain ⟨n, h5, h6⟩ := exists_den (show r < t' from ht')
  have hS : {t | r ≤ t ∧ x t < Function.leftLim x r + u} = {t | den n ≤ t ∧ x t < Function.leftLim x r + u} := by
    ext t
    refine ⟨fun h => ⟨not_lt.1 fun h7 => ?_, h.2⟩, fun h => ⟨h5.le.trans h.1, h.2⟩⟩
    rcases h.1.eq_or_lt with rfl | h8
    · exact lt_asymm h.2 h1
    · exact lt_asymm h.2 (h4 ⟨h8, h7.trans h6⟩)
  have hne := (hc.circle_passage r hr u ⟨hu.1.le, hu.2.le⟩).1
  refine ⟨n, ?_⟩
  rw [hit_eq hx (hS ▸ hne), ← hS]; rfl

theorem line_hit (hx : IsCadlag x) (hc : IsLooptreeCore x) {y : ℝ} (hy : 0 ≤ y) : lineTime x y = hit x 0 (-y) := by
  have hS : {t | x t < -y} = {t | 0 ≤ t ∧ x t < -y} := by ext t; exact ⟨fun h => ⟨zero_le, h⟩, fun h => h.2⟩
  rw [hit_eq hx (hS ▸ (hc.line_passage y hy).1), ← hS]; rfl

theorem dist_zero (hc : IsLooptreeCore x) {s t : ℝ≥0} (h : contour x s = contour x t) : loopDist x s t = 0 := by
  have h1 := Metric.inseparable_iff.1 (SeparationQuotient.mk_eq_mk.1 h)
  change (if IsLoopDist (loopDist x) then loopDist x s t else 0) = 0 at h1
  rwa [ite_eq_left hc.pseudo] at h1

theorem left_zero (h0 : x 0 = 0) : Function.leftLim x 0 = 0 := by
  rw [leftLim_eq_of_eq_bot _ (by rw [show Iio (0 : ℝ≥0) = ∅ from Iio_eq_empty_iff.2 isMin_bot]; simp), h0]

theorem line_pos (h0 : x 0 = 0) (hc : IsLooptreeCore x) {y : ℝ} (hy : 0 < y) : 0 < lineTime x y := by
  refine pos_iff_ne_zero.2 fun h => ?_
  have := (hc.line_passage y hy.le).2
  rw [h, h0] at this; linarith

/-- Two contour times at a position of the line enclose a time of the dense sequence, whose line coordinate is this position. -/
theorem line_bad (hx : IsCadlag x) (h0 : x 0 = 0) (hc : IsLooptreeCore x) :
    {y : ℝ | 0 < y ∧ ∃ s, contour x s = linePt x y ∧ s ≠ lineTime x y}.Countable := by
  refine (countable_range fun n => lineCoord x (den n)).mono ?_
  rintro y ⟨hy, s, hs, hne⟩
  obtain ⟨p1, p2⟩ := hc.line_passage y hy.le
  have hT := line_pos h0 hc hy
  have ha : ∀ q, q < lineTime x y → -y ≤ x q := fun q hq => not_lt.1 fun h =>
    not_lt.2 (show lineTime x y ≤ q from csInf_le (OrderBot.bddBelow _) (show q ∈ {t | x t < -y} from h)) hq
  have ha' : ∀ q, q ≤ lineTime x y → -y ≤ x q := fun q hq => by
    rcases hq.lt_or_eq with h | h
    · exact ha q h
    · rw [h, p2]
  rcases hne.lt_or_gt with h | h
  · obtain ⟨h1, h2⟩ := (hc.zero _ _ h).1 (dist_zero hc hs)
    have h3 : infOn x s (lineTime x y) = -y := by
      refine le_antisymm (p2 ▸ S33J1.inf_le hx ⟨h.le, le_rfl⟩) (le_csInf ⟨_, s, ⟨le_rfl, h.le⟩, rfl⟩ ?_)
      rintro _ ⟨q, hq, rfl⟩; exact ha' q hq.2
    have h4 : Function.leftLim x s = -y := h1.trans (h2.trans h3)
    have hs0 : 0 < s := by
      refine pos_iff_ne_zero.2 fun h5 => ?_
      rw [h5, left_zero h0] at h4; linarith
    obtain ⟨n, h5, h6⟩ := exists_den h
    refine ⟨n, ?_⟩
    have h7 : infOn x 0 (den n) = -y := by
      refine le_antisymm ?_ (le_csInf ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_)
      · rw [← h4]
        exact S33J1.le_left hx hs0 fun q hq => S33J1.inf_le hx ⟨hq.1, hq.2.le.trans h5.le⟩
      · rintro _ ⟨q, hq, rfl⟩; exact ha' q (hq.2.trans h6.le)
    show -infOn x 0 (den n) = y
    rw [h7, neg_neg]
  · exfalso
    obtain ⟨h1, h2⟩ := (hc.zero _ _ h).1 (dist_zero hc hs.symm)
    obtain ⟨t, ht, hts⟩ := exists_lt_of_csInf_lt p1 h
    have h3 : lineTime x y ≤ t := csInf_le (OrderBot.bddBelow _) ht
    have h4 := S33J1.inf_le hx (s := lineTime x y) (t := s) ⟨h3, hts.le⟩
    have h5 := S33J1.le_left hx hT fun q hq => ha q hq.2
    have h6 : x t < -y := ht
    linarith

end MoT.S29N2
