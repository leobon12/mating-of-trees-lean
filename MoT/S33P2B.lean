import MoT.S33P2A
import MoT.Pf.S02_B3c

/-!
# Piece 33.P2, part B: the four clauses on one sample (deterministic)

`tau hx` is `y ↦ τ_y` as a Stieltjes function. If its measure does not charge the complement of the intervals, then nothing is lost.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P2

open MoT.Lev

variable {x : ℝ≥0 → ℝ} {l u : ℕ → ℝ}

/-- `y ↦ τ_y` as a Stieltjes function. -/
def tau (hx : IsGoodPath x) : StieltjesFunction ℝ where
  toFun y := lineTime x y
  mono' _ _ h := NNReal.coe_le_coe.2 (lineTime_mono hx h)
  right_continuous' y := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    exact (NNReal.continuous_coe.tendsto _).comp (lineTime_right hx y)

theorem tau_apply (hx : IsGoodPath x) (y : ℝ) : tau hx y = lineTime x y := rfl

/-- The complement of the intervals in `(0,∞)`. -/
def rest (l u : ℕ → ℝ) : Set ℝ := Ioi 0 \ ⋃ n, Ioo (l n) (u n)

theorem measurableSet_rest (l u : ℕ → ℝ) : MeasurableSet (rest l u) :=
  measurableSet_Ioi.diff (MeasurableSet.iUnion fun _ => measurableSet_Ioo)

theorem no_jump (hx : IsGoodPath x) (hM : (tau hx).measure (rest l u) = 0) {y : ℝ} (hy : y ∈ rest l u) :
    Function.leftLim (lineTime x) y = lineTime x y := by
  have h1 : (tau hx).measure {y} = 0 := measure_mono_null (singleton_subset_iff.2 hy) hM
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero, sub_nonpos, tau_apply] at h1
  have h2 : Function.leftLim (tau hx) y = (Function.leftLim (lineTime x) y : ℝ≥0) :=
    tendsto_nhds_unique ((tau hx).mono.tendsto_leftLim y)
      ((NNReal.continuous_coe.tendsto _).comp ((lineTime_mono hx).tendsto_leftLim y))
  rw [h2] at h1
  exact le_antisymm ((lineTime_mono hx).leftLim_le le_rfl) (NNReal.coe_le_coe.1 h1)

variable (h0 : ∀ n, 0 ≤ l n ∧ l n ≤ u n) (hd : Pairwise fun m n => Disjoint (Ioo (l m) (u m)) (Ioo (l n) (u n)))
include h0 hd

theorem end_right {n : ℕ} (hn : l n < u n) : u n ∈ rest l u := by
  refine ⟨(h0 n).1.trans_lt hn, fun h => ?_⟩
  obtain ⟨m, hm⟩ := mem_iUnion.1 h
  rcases eq_or_ne m n with rfl | hmn
  · exact lt_irrefl _ hm.2
  · obtain ⟨z, hz, hz'⟩ := exists_between (max_lt hm.1 hn)
    exact disjoint_left.1 (hd hmn) ⟨(le_max_left _ _).trans_lt hz, hz'.trans hm.2⟩ ⟨(le_max_right _ _).trans_lt hz, hz'⟩

omit h0 in
theorem end_left {n : ℕ} (hn : l n < u n) (hl : 0 < l n) : l n ∈ rest l u := by
  refine ⟨hl, fun h => ?_⟩
  obtain ⟨m, hm⟩ := mem_iUnion.1 h
  rcases eq_or_ne m n with rfl | hmn
  · exact lt_irrefl _ hm.1
  · obtain ⟨z, hz, hz'⟩ := exists_between (lt_min hm.2 hn)
    exact disjoint_left.1 (hd hmn) ⟨hm.1.trans hz, hz'.trans_le (min_le_left _ _)⟩ ⟨hz, hz'.trans_le (min_le_right _ _)⟩

/-- Clause 2 in `[0,∞]`. -/
theorem fill (hx : IsGoodPath x) (hM : (tau hx).measure (rest l u) = 0) (hz : lineTime x 0 = 0) (y : ℝ) :
    ∑' n, ENNReal.ofReal ((lineTime x (min (u n) y) : ℝ) - lineTime x (min (l n) y)) = lineTime x y := by
  have e1 : ∀ n, ENNReal.ofReal ((lineTime x (min (u n) y) : ℝ) - lineTime x (min (l n) y)) =
      (tau hx).measure (Ioo (l n) (u n) ∩ Iic y) := fun n => by
    rw [← tau_apply hx, ← tau_apply hx, ← StieltjesFunction.measure_Ioc]
    refine le_antisymm ?_ (measure_mono ?_)
    · refine (measure_mono (t := (Ioo (l n) (u n) ∩ Iic y) ∪ rest l u) fun v hv => ?_).trans
        ((measure_union_le _ _).trans (by rw [hM, add_zero]))
      have h1 : v ≤ y := hv.2.trans (min_le_right _ _)
      have h2 : l n < v := by
        rcases min_lt_iff.1 hv.1 with h | h
        exacts [h, absurd h1 (not_le.2 h)]
      rcases (hv.2.trans (min_le_left _ _)).lt_or_eq with h | h
      · exact .inl ⟨⟨h2, h⟩, h1⟩
      · exact .inr (h ▸ end_right h0 hd (h ▸ h2))
    · exact fun v hv => ⟨(min_le_left _ _).trans_lt hv.1.1, le_min hv.1.2.le hv.2⟩
  rw [tsum_congr e1, ← measure_iUnion (fun m n hmn => (hd hmn).mono inter_subset_left inter_subset_left)
    fun n => measurableSet_Ioo.inter measurableSet_Iic]
  have e2 : (tau hx).measure (Ioc 0 y) = lineTime x y := by
    rw [StieltjesFunction.measure_Ioc, tau_apply, tau_apply, hz, NNReal.coe_zero, sub_zero, ENNReal.ofReal_coe_nnreal]
  rw [← e2]
  refine le_antisymm (measure_mono (iUnion_subset fun n v hv => ⟨(h0 n).1.trans_lt hv.1.1, hv.2⟩)) ?_
  refine (measure_mono (t := (⋃ n, Ioo (l n) (u n) ∩ Iic y) ∪ rest l u) fun v hv => ?_).trans
    ((measure_union_le _ _).trans (by rw [hM, add_zero]))
  by_cases h : v ∈ ⋃ n, Ioo (l n) (u n)
  · obtain ⟨n, hn⟩ := mem_iUnion.1 h
    exact .inl (mem_iUnion.2 ⟨n, hn, hv.2⟩)
  · exact .inr ⟨hv.1, h⟩

omit h0 in
theorem disjoint_image (hx : IsGoodPath x) (K : ℝ) : Pairwise (Function.onFun Disjoint fun n =>
    Ioo (lineTime x (min (l n) K)) (lineTime x (min (u n) K))) := fun m n hmn => by
  have h := Ioo_disjoint_Ioo.1 (hd hmn)
  have hT : Monotone fun y => lineTime x (min y K) := fun a b hab => lineTime_mono hx (min_le_min_right _ hab)
  exact Ioo_disjoint_Ioo.2 (by simpa only [hT.map_min, hT.map_max] using hT h)

/-- **The four clauses on one sample.** -/
theorem clauses (hx : IsGoodPath x) (hM : (tau hx).measure (rest l u) = 0) (hz : lineTime x 0 = 0) :
    (∀ r ∈ jumps x, ∃ n, lineCoord x r ∈ Ioo (l n) (u n) ∧ lineTime x (l n) < r ∧ circleTime x r 0 < lineTime x (u n)) ∧
    (∀ y : ℝ, 0 ≤ y → HasSum (fun n => (lineTime x (min (u n) y) : ℝ) - lineTime x (min (l n) y)) (lineTime x y)) ∧
    (∀ᵐ t ∂leb, ∃ n, t ∈ Ioo (lineTime x (l n)) (lineTime x (u n))) ∧
    ∀ n, l n < u n → (∀ t, lineCoord x t = u n → t = lineTime x (u n)) ∧ ∀ t, lineCoord x t = l n → t = lineTime x (l n) := by
  have hmono := lineTime_mono hx
  have hpos : ∀ y n, 0 ≤ (lineTime x (min (u n) y) : ℝ) - lineTime x (min (l n) y) := fun y n =>
    sub_nonneg.2 (NNReal.coe_le_coe.2 (hmono (min_le_min_right _ (h0 n).2)))
  refine ⟨fun r hr => ?_, fun y _ => ?_, ?_, fun n hn => ⟨fun t ht => ?_, fun t ht => ?_⟩⟩
  · obtain ⟨h1, h2, h3⟩ := jump_inside hx hr
    have hb : 0 < lineCoord x r := (lineCoord_nonneg hx r).lt_of_ne fun h => by
      rw [← h, hz] at h3; exact absurd h3 (not_lt.2 zero_le)
    have : lineCoord x r ∈ ⋃ n, Ioo (l n) (u n) := by
      by_contra h
      have h4 := eq_lineTime hx (no_jump hx hM ⟨hb, h⟩)
      exact absurd h3 (not_lt.2 (h4 ▸ h2))
    obtain ⟨n, hn⟩ := mem_iUnion.1 this
    exact ⟨n, hn, h1 _ hn.1, h3.trans_le (hmono hn.2.le)⟩
  · have h1 := fill h0 hd hx hM hz y
    have h2 := ENNReal.hasSum_toReal (h1 ▸ ENNReal.coe_ne_top : ∑' n, ENNReal.ofReal
      ((lineTime x (min (u n) y) : ℝ) - lineTime x (min (l n) y)) ≠ ⊤)
    rw [← ENNReal.tsum_toReal_eq fun n => ENNReal.ofReal_ne_top, h1] at h2
    simpa only [ENNReal.toReal_ofReal (hpos y _), ENNReal.coe_toReal] using h2
  · have key : ∀ K : ℕ, leb (Iic (lineTime x K) \ ⋃ n, Ioo (lineTime x (min (l n) K)) (lineTime x (min (u n) K))) = 0 := fun K => by
      have hsub : ⋃ n, Ioo (lineTime x (min (l n) K)) (lineTime x (min (u n) K)) ⊆ Iic (lineTime x K) :=
        iUnion_subset fun n v hv => hv.2.le.trans (hmono (min_le_right _ _))
      have hs : leb (⋃ n, Ioo (lineTime x (min (l n) K)) (lineTime x (min (u n) K))) = lineTime x K := by
        rw [measure_iUnion (disjoint_image hd hx K) fun n => measurableSet_Ioo, ← fill h0 hd hx hM hz K]
        refine tsum_congr fun n => ?_
        have : NullSingletonClass leb := ⟨Pf.S02_B3.leb_singleton⟩
        rw [measure_congr (Ioo_ae_eq_Ioc (μ := leb)), Pf.S02_B3.leb_Ioc, ← ENNReal.ofReal_coe_nnreal,
          NNReal.coe_sub (hmono (min_le_min_right _ (h0 n).2))]
      rw [measure_sdiff hsub (MeasurableSet.iUnion fun n => measurableSet_Ioo).nullMeasurableSet (by rw [hs]; exact ENNReal.coe_ne_top),
        hs, Pf.S02_B3.leb_Iic, tsub_self]
    have hall := ae_all_iff.2 fun K : ℕ => measure_eq_zero_iff_ae_notMem.1 (key K)
    filter_upwards [hall] with t ht
    obtain ⟨K, hK⟩ := ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually ((lineTime_top hx).eventually_ge_atTop t)).exists
    have h1 : t ∈ ⋃ n, Ioo (lineTime x (min (l n) K)) (lineTime x (min (u n) K)) := by
      by_contra h; exact ht K ⟨hK, h⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 h1
    refine ⟨n, ?_, hn.2.trans_le (hmono (min_le_left _ _))⟩
    rcases le_total (l n) K with h | h
    · simpa only [min_eq_left h] using hn.1
    · have := hn.1.trans hn.2
      rw [min_eq_right h, min_eq_right (h.trans (h0 n).2)] at this
      exact absurd this (lt_irrefl _)
  · have := eq_lineTime hx (t := t) (by rw [ht]; exact no_jump hx hM (end_right h0 hd hn))
    rwa [ht] at this
  · rcases (h0 n).1.lt_or_eq with h | h
    · have := eq_lineTime hx (t := t) (by rw [ht]; exact no_jump hx hM (end_left hd hn h))
      rwa [ht] at this
    · have := le_lineTime hx t
      rw [ht, ← h, hz] at this
      rw [← h, hz]
      exact le_antisymm this zero_le

end MoT.S33P2
