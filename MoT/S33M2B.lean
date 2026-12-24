import MoT.Pf.S27_F1c

/-!
# 33.M2, part B: the reversal of `N` blocks as a map of the time axis

`T 0 = 0 ≤ T 1 ≤ … ≤ T N` are cuts. `swp T N` puts the blocks `(T k, T (k+1)]`, `k < N`, in the opposite order, each block translated.
It is a bijection which keeps Lebesgue measure, `0`, and all times after `T N`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M2

open MoT.Lev MoT.Pf.S27_F1

/-- The number of the block of `t`. -/
def blk (T : ℕ → ℝ≥0) (N : ℕ) (t : ℝ≥0) : ℕ := ((Finset.range N).filter fun j => T (j + 1) < t).card

/-- The reversal of the blocks. -/
def swp (T : ℕ → ℝ≥0) (N : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  if t = 0 ∨ T N < t then t else (T N - T (blk T N t + 1)) + (t - T (blk T N t))

section

variable {T : ℕ → ℝ≥0} {N : ℕ}

theorem blk_eq (hT : Monotone T) {k : ℕ} (hk : k < N) {t : ℝ≥0} (h1 : T k < t) (h2 : t ≤ T (k + 1)) : blk T N t = k := by
  have : (Finset.range N).filter (fun j => T (j + 1) < t) = Finset.range k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, h⟩
      by_contra hj
      exact absurd (h.trans_le (h2.trans (hT (by omega)))) (lt_irrefl _)
    · intro h
      exact ⟨by omega, (hT (by omega : j + 1 ≤ k)).trans_lt h1⟩
  rw [blk, this, Finset.card_range]

theorem exists_blk (h0 : T 0 = 0) {t : ℝ≥0} (h1 : 0 < t) (h2 : t ≤ T N) : ∃ k < N, T k < t ∧ t ≤ T (k + 1) := by
  have h : ∃ n, t ≤ T n := ⟨N, h2⟩
  obtain ⟨m, hm⟩ : ∃ m, Nat.find h = m + 1 := Nat.exists_eq_succ_of_ne_zero fun e => by
    have := Nat.find_spec h
    rw [e, h0] at this
    exact absurd h1 (not_lt.2 this)
  refine ⟨m, ?_, not_le.1 (Nat.find_min h (by omega)), hm ▸ Nat.find_spec h⟩
  have := Nat.find_min' h h2
  omega

theorem swp_zero : swp T N 0 = 0 := by simp [swp]

theorem swp_after (_ : Monotone T) (_ : T 0 = 0) {t : ℝ≥0} (h : T N < t) : swp T N t = t := by simp [swp, h]

theorem swp_blk (hT : Monotone T) {k : ℕ} (hk : k < N) {t : ℝ≥0} (h1 : T k < t) (h2 : t ≤ T (k + 1)) :
    swp T N t = (T N - T (k + 1)) + (t - T k) := by
  have h3 : ¬ (t = 0 ∨ T N < t) := by
    rintro (h | h)
    · exact absurd h1 (by simp [h])
    · exact absurd (h2.trans (hT (by omega : k + 1 ≤ N))) (not_le.2 h)
  rw [swp, ite_eq_right h3, blk_eq hT hk h1 h2]

/-- The same in real numbers. -/
theorem swp_coe (hT : Monotone T) {k : ℕ} (hk : k < N) {t : ℝ≥0} (h1 : T k < t) (h2 : t ≤ T (k + 1)) :
    (swp T N t : ℝ) = T N - T (k + 1) + (t - T k) := by
  rw [swp_blk hT hk h1 h2, NNReal.coe_add, NNReal.coe_sub (hT (by omega)), NNReal.coe_sub h1.le]

theorem swp_mem (hT : Monotone T) {k : ℕ} (hk : k < N) {t : ℝ≥0} (h1 : T k < t) (h2 : t ≤ T (k + 1)) :
    T N - T (k + 1) < swp T N t ∧ swp T N t ≤ T N - T k := by
  have e := swp_coe hT hk h1 h2
  have h3 := NNReal.coe_lt_coe.2 h1
  have h4 := NNReal.coe_le_coe.2 h2
  constructor
  · rw [← NNReal.coe_lt_coe, NNReal.coe_sub (hT (by omega)), e]; linarith
  · rw [← NNReal.coe_le_coe, NNReal.coe_sub (hT (by omega)), e]; linarith

theorem swp_pos (hT : Monotone T) (h0 : T 0 = 0) {t : ℝ≥0} (h : 0 < t) : 0 < swp T N t := by
  rcases lt_or_ge (T N) t with h1 | h1
  · rwa [swp_after hT h0 h1]
  · obtain ⟨k, hk, h2, h3⟩ := exists_blk h0 h h1
    exact (zero_le).trans_lt (swp_mem hT hk h2 h3).1

theorem swp_le (hT : Monotone T) (h0 : T 0 = 0) {t : ℝ≥0} (h : t ≤ T N) : swp T N t ≤ T N := by
  rcases eq_zero_or_pos t with rfl | h1
  · rw [swp_zero]; exact zero_le
  · obtain ⟨k, hk, h2, h3⟩ := exists_blk h0 h1 h
    exact (swp_mem hT hk h2 h3).2.trans tsub_le_self

/-- Different blocks change their order. -/
theorem swp_lt_of_blk (hT : Monotone T) {j k : ℕ} (hjk : j < k) (hk : k < N) {s t : ℝ≥0} (h1 : T j < s) (h2 : s ≤ T (j + 1))
    (h3 : T k < t) (h4 : t ≤ T (k + 1)) : swp T N t < swp T N s :=
  ((swp_mem hT hk h3 h4).2.trans (tsub_le_tsub_left (hT (by omega)) _)).trans_lt (swp_mem hT (by omega) h1 h2).1

/-- The order inside a block stays. -/
theorem swp_lt_of_same (hT : Monotone T) {k : ℕ} (hk : k < N) {s t : ℝ≥0} (h1 : T k < s) (h2 : t ≤ T (k + 1)) (hst : s < t) :
    swp T N s < swp T N t := by
  rw [← NNReal.coe_lt_coe, swp_coe hT hk h1 (hst.le.trans h2), swp_coe hT hk (h1.trans hst) h2]
  have := NNReal.coe_lt_coe.2 hst
  linarith

theorem swp_injective (hT : Monotone T) (h0 : T 0 = 0) : Function.Injective (swp T N) := by
  have key : ∀ s t, s < t → swp T N s ≠ swp T N t := by
    intro s t hst
    rcases lt_or_ge (T N) t with h | h
    · rw [swp_after hT h0 h]
      rcases lt_or_ge (T N) s with h' | h'
      · rw [swp_after hT h0 h']; exact hst.ne
      · exact ((swp_le hT h0 h').trans_lt h).ne
    · rcases eq_zero_or_pos s with rfl | hs
      · rw [swp_zero]; exact (swp_pos hT h0 hst).ne
      · obtain ⟨j, hj, h1, h2⟩ := exists_blk h0 hs (hst.le.trans h)
        obtain ⟨k, hk, h3, h4⟩ := exists_blk h0 (hs.trans hst) h
        rcases lt_trichotomy j k with hjk | rfl | hjk
        · exact (swp_lt_of_blk hT hjk hk h1 h2 h3 h4).ne'
        · exact (swp_lt_of_same hT hk h1 h4 hst).ne
        · exact absurd (hst.trans_le (h4.trans (hT (by omega : k + 1 ≤ j)))) (not_lt.2 h1.le)
  intro s t h
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact key s t h1 h
  · exact key t s h1 h.symm

/-- Every positive time up to `T N` is the image of a time in a block. -/
theorem exists_preimage (hT : Monotone T) (h0 : T 0 = 0) {u : ℝ≥0} (h1 : 0 < u) (h2 : u ≤ T N) :
    ∃ k < N, ∃ t, T k < t ∧ t ≤ T (k + 1) ∧ swp T N t = u := by
  have h0' : (fun j => T N - T (N - j)) 0 = 0 := by simp
  obtain ⟨j, hj, h3, h4⟩ := exists_blk (T := fun j => T N - T (N - j)) (N := N) h0' h1 (by simpa [h0] using h2)
  have e1 : N - j = N - (j + 1) + 1 := by omega
  set k := N - (j + 1) with hk
  have h5 : T (k + 1) ≤ T N := hT (by omega)
  have h6 : T k ≤ T (k + 1) := hT (by omega)
  simp only [e1] at h3
  have h3' := NNReal.coe_lt_coe.2 h3
  have h4' := NNReal.coe_le_coe.2 h4
  rw [NNReal.coe_sub h5] at h3'
  rw [NNReal.coe_sub (h6.trans h5)] at h4'
  have h7 : T N - T (k + 1) ≤ u := by rw [← NNReal.coe_le_coe, NNReal.coe_sub h5]; exact h3'.le
  have e : ((T k + (u - (T N - T (k + 1))) : ℝ≥0) : ℝ) = T k + (u - (T N - T (k + 1))) := by
    rw [NNReal.coe_add, NNReal.coe_sub h7, NNReal.coe_sub h5]
  have h8 : T k < T k + (u - (T N - T (k + 1))) := by rw [← NNReal.coe_lt_coe, e]; linarith
  have h9 : T k + (u - (T N - T (k + 1))) ≤ T (k + 1) := by rw [← NNReal.coe_le_coe, e]; linarith
  refine ⟨k, by omega, _, h8, h9, ?_⟩
  rw [← NNReal.coe_inj, swp_coe hT (by omega) h8 h9, e]
  ring

theorem swp_surjective (hT : Monotone T) (h0 : T 0 = 0) : Function.Surjective (swp T N) := by
  intro u
  rcases eq_zero_or_pos u with rfl | h
  · exact ⟨0, swp_zero⟩
  rcases lt_or_ge (T N) u with h1 | h1
  · exact ⟨u, swp_after hT h0 h1⟩
  · obtain ⟨k, -, t, -, -, h2⟩ := exists_preimage hT h0 h h1
    exact ⟨t, h2⟩

/-! ## Lebesgue measure -/

theorem leb_shift_set (s : ℝ≥0) {B : Set ℝ≥0} (hB : MeasurableSet B) : leb (Ioi s ∩ (fun t => t - s) ⁻¹' B) = leb B := by
  have h : Measurable fun v : ℝ≥0 => v - s := measurable_id.sub_const s
  conv_rhs => rw [← leb_shift s, Measure.map_apply h hB, Measure.restrict_apply (h hB)]
  rw [inter_comm]

/-- A translated interval. -/
theorem leb_translate (p q c : ℝ≥0) {A : Set ℝ≥0} (hA : MeasurableSet A) :
    leb (Ioc q (q + c) ∩ (fun t => p + (t - q)) ⁻¹' A) = leb (Ioc p (p + c) ∩ A) := by
  have key : ∀ r : ℝ≥0, Ioc r (r + c) ∩ (fun t => p + (t - r)) ⁻¹' A =
      Ioi r ∩ (fun t => t - r) ⁻¹' (Iic c ∩ (fun v => p + v) ⁻¹' A) := by
    intro r
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_preimage, mem_Ioi, mem_Iic, tsub_le_iff_left]
    tauto
  have hm : MeasurableSet (Iic c ∩ (fun v => p + v) ⁻¹' A) := measurableSet_Iic.inter ((measurable_const_add p) hA)
  rw [key q, leb_shift_set q hm, ← leb_shift_set p hm, ← key p]
  congr 1
  ext t
  simp only [mem_inter_iff, mem_Ioc, mem_preimage]
  constructor
  · rintro ⟨h1, h2⟩
    rw [add_tsub_cancel_of_le h1.1.le] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [add_tsub_cancel_of_le h1.1.le]
    exact ⟨h1, h2⟩

theorem measurable_blk (T : ℕ → ℝ≥0) (N : ℕ) : Measurable (blk T N) := by
  have e : blk T N = fun t => ∑ j ∈ Finset.range N, if T (j + 1) < t then 1 else 0 := by
    funext t; rw [blk, Finset.card_filter]
  rw [e]
  exact Finset.measurable_fun_sum _ fun j _ => Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem measurable_swp (T : ℕ → ℝ≥0) (N : ℕ) : Measurable (swp T N) := by
  refine Measurable.ite ((measurableSet_singleton 0).union measurableSet_Ioi) measurable_id ?_
  have h : ∀ f : ℕ → ℝ≥0, Measurable fun t => f (blk T N t) := fun f => measurable_from_nat.comp (measurable_blk T N)
  exact (measurable_const.sub (h fun k => T (k + 1))).add (measurable_id.sub (h T))

/-- Lebesgue measure of an interval up to `T n`, block by block. -/
theorem leb_blocks (hT : Monotone T) (h0 : T 0 = 0) (n : ℕ) {A : Set ℝ≥0} (hA : MeasurableSet A) :
    leb (Ioc 0 (T n) ∩ A) = ∑ k ∈ Finset.range n, leb (Ioc (T k) (T (k + 1)) ∩ A) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← Ioc_union_Ioc_eq_Ioc zero_le (hT n.le_succ), union_inter_distrib_right]
    refine measure_union ?_ (measurableSet_Ioc.inter hA)
    exact (Ioc_disjoint_Ioc_of_le le_rfl).mono inter_subset_left inter_subset_left

theorem swp_measurePreserving (hT : Monotone T) (h0 : T 0 = 0) : MeasurePreserving (swp T N) leb leb := by
  refine ⟨measurable_swp T N, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply (measurable_swp T N) hA]
  have hsplit : ∀ B : Set ℝ≥0, MeasurableSet B → leb B = leb (Ioc 0 (T N) ∩ B) + leb (Ioi (T N) ∩ B) := by
    intro B hB
    have h1 : leb B = leb (Ioi 0 ∩ B) := by
      refine le_antisymm ?_ (measure_mono inter_subset_right)
      calc leb B ≤ leb ({0} ∪ (Ioi 0 ∩ B)) := measure_mono fun t ht => by
            rcases eq_zero_or_pos t with h | h
            · exact Or.inl h
            · exact Or.inr ⟨h, ht⟩
        _ ≤ leb {0} + leb (Ioi 0 ∩ B) := measure_union_le _ _
        _ = leb (Ioi 0 ∩ B) := by rw [leb_singleton_zero, zero_add]
    rw [h1, ← Ioc_union_Ioi_eq_Ioi (zero_le : 0 ≤ T N), union_inter_distrib_right]
    exact measure_union ((Ioc_disjoint_Ioi le_rfl).mono inter_subset_left inter_subset_left) (measurableSet_Ioi.inter hB)
  rw [hsplit _ (measurable_swp T N hA), hsplit A hA]
  congr 1
  · rw [leb_blocks hT h0 N (measurable_swp T N hA)]
    set T' : ℕ → ℝ≥0 := fun j => T N - T (N - j) with hT'
    have hT'm : Monotone T' := fun i j hij => tsub_le_tsub_left (hT (by omega)) _
    have h1 := leb_blocks (T := T') hT'm (by simp [hT']) N hA
    have h2 : T' N = T N := by simp [hT', h0]
    rw [h2] at h1
    rw [h1, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    have e1 : N - 1 - j + 1 = N - j := by omega
    have e2 : N - (j + 1) = N - 1 - j := by omega
    set k := N - 1 - j with hk
    have h3 : T k ≤ T (k + 1) := hT (by omega)
    have h4 : T (k + 1) ≤ T N := hT (by omega)
    have e3 : T' j = T N - T (k + 1) := by simp only [hT', e1]
    have e4 : T' (j + 1) = T N - T (k + 1) + (T (k + 1) - T k) := by
      simp only [hT', e2]
      exact (tsub_add_tsub_cancel h4 h3).symm
    have e5 : T (k + 1) = T k + (T (k + 1) - T k) := (add_tsub_cancel_of_le h3).symm
    rw [e3, e4, ← leb_translate _ (T k) _ hA, ← e5]
    congr 1
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_preimage]
    refine and_congr_right fun h => ?_
    rw [swp_blk hT (by omega) h.1 h.2]
  · congr 1
    ext t
    simp only [mem_inter_iff, mem_Ioi, mem_preimage]
    exact and_congr_right fun h => by rw [swp_after hT h0 h]

/-- The place of a time is the amount of time before it. -/
theorem leb_before {φ : ℝ≥0 → ℝ≥0} (h : MeasurePreserving φ leb leb) (r : ℝ≥0) : (leb {t | φ t < r}).toNNReal = r := by
  have h1 := h.measure_preimage (measurableSet_Iio (a := r)).nullMeasurableSet
  have h2 : leb (Iio r) = r := by
    refine le_antisymm ((measure_mono Iio_subset_Iic_self).trans (leb_Iic r).le) ?_
    have h3 : leb {r} = 0 := by
      rcases eq_zero_or_pos r with rfl | hr
      · exact leb_singleton_zero
      · refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) zero_le
        rw [zero_add]
        have hm : 0 < min δ r := lt_min hδ hr
        refine (measure_mono (t := Ioc (r - min δ r) r) ?_).trans ?_
        · rintro _ rfl
          exact ⟨tsub_lt_self hr hm, le_rfl⟩
        · rw [leb_Ioc, tsub_tsub_cancel_of_le (min_le_right _ _)]
          exact_mod_cast min_le_left _ _
    calc (r : ℝ≥0∞) = leb (Iic r) := (leb_Iic r).symm
      _ ≤ leb (Iio r) + leb {r} := by rw [← Iio_union_right]; exact measure_union_le _ _
      _ = leb (Iio r) := by rw [h3, add_zero]
  have h3 : {t | φ t < r} = φ ⁻¹' Iio r := rfl
  rw [h3, h1, h2, ENNReal.toNNReal_coe]

end

end MoT.S33M2
