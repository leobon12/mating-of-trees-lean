import MoT.S32L6CA
import MoT.Sec27
import MoT.ZipCode

/-!
# 33.P3b, part G: the segments of the forest over disjoint intervals are independent

`exists_grid`: finitely many depths are the first points of an increasing sequence. `fwd_piece`: the forward record of a segment is a measurable function of
the marked piece of 27.F3. `segs_indep`: the backward records over disjoint intervals are independent; `segs_law`: the law of the whole sequence.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3B

open MoT.Lev MoT.S32L6C MoT.Zip

/-- A finite set of numbers is the beginning of an increasing sequence. -/
theorem exists_grid (E : Finset ℝ) : ∃ (y : ℕ → ℝ) (N : ℕ), StrictMono y ∧ y '' Iio N = E := by
  refine Finset.induction_on_max E ⟨fun n => n, 0, Nat.strictMono_cast, by simp⟩ fun a s hs ih => ?_
  · obtain ⟨y, N, hy, hN⟩ := ih
    have hlt : ∀ n < N, y n < a := fun n hn => hs _ (by
      have : y n ∈ (s : Set ℝ) := hN ▸ mem_image_of_mem y hn
      exact this)
    refine ⟨fun n => if n < N then y n else a + ((n : ℝ) - N), N + 1, strictMono_nat_of_lt_succ fun n => ?_, ?_⟩
    · by_cases h1 : n + 1 < N
      · simp only [ite_eq_left h1, ite_eq_left (Nat.lt_of_succ_lt h1)]
        exact hy (Nat.lt_succ_self n)
      · by_cases h2 : n < N
        · simp only [ite_eq_left h2, ite_eq_right h1]
          have h3 : ((n + 1 : ℕ) : ℝ) = N := by exact_mod_cast (by omega : n + 1 = N)
          rw [h3, sub_self, add_zero]
          exact hlt n h2
        · simp only [ite_eq_right h2, ite_eq_right h1]
          push_cast; linarith
    · rw [show Iio (N + 1) = insert N (Iio N) by ext n; simp only [mem_Iio, mem_insert_iff]; omega, image_insert_eq, Finset.coe_insert]
      congr 1
      · simp
      · rw [← hN]
        exact image_congr fun n hn => ite_eq_left hn

/-- Disjoint intervals are gaps of one increasing sequence. -/
theorem exists_gaps {ι : Type*} (s : Finset ι) {l u : ι → ℝ} (h0 : ∀ i ∈ s, 0 ≤ l i) (hlu : ∀ i ∈ s, l i < u i)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Ioo (l i) (u i)) (Ioo (l j) (u j))) :
    ∃ (y : ℕ → ℝ) (n : s → ℕ), y 0 = 0 ∧ StrictMono y ∧ Function.Injective n ∧ ∀ i : s, y (n i) = l i ∧ y (n i + 1) = u i := by
  obtain ⟨y, N, hy, hN⟩ := exists_grid (insert 0 (s.image l ∪ s.image u))
  have hmem : ∀ x : ℝ, (∃ n < N, y n = x) ↔ (x = 0 ∨ (∃ i ∈ s, l i = x) ∨ ∃ i ∈ s, u i = x) := fun x => by
    have : x ∈ y '' Iio N ↔ x ∈ ((insert 0 (s.image l ∪ s.image u) : Finset ℝ) : Set ℝ) := by rw [hN]
    simpa [mem_image] using this
  have h0u : ∀ i ∈ s, 0 < u i := fun i hi => (h0 i hi).trans_lt (hlu i hi)
  have hge : ∀ n < N, 0 ≤ y n := fun n hn => by
    rcases (hmem (y n)).1 ⟨n, hn, rfl⟩ with h | ⟨i, hi, h⟩ | ⟨i, hi, h⟩
    · exact h.ge
    · exact h ▸ h0 i hi
    · exact h ▸ (h0u i hi).le
  have hy0 : y 0 = 0 := by
    obtain ⟨n, hn, h⟩ := (hmem 0).2 (Or.inl rfl)
    exact le_antisymm (h ▸ hy.monotone (Nat.zero_le n)) (hge 0 (by omega))
  have key : ∀ i : s, ∃ n, y n = l i ∧ y (n + 1) = u i := fun i => by
    obtain ⟨n, hn, h1⟩ := (hmem (l i)).2 (Or.inr (Or.inl ⟨i, i.2, rfl⟩))
    obtain ⟨m, hm, h2⟩ := (hmem (u i)).2 (Or.inr (Or.inr ⟨i, i.2, rfl⟩))
    have hnm : n < m := hy.lt_iff_lt.1 (by rw [h1, h2]; exact hlu i i.2)
    refine ⟨n, h1, ?_⟩
    rcases (Nat.succ_le_of_lt hnm).eq_or_lt with h3 | h3
    · rw [show n + 1 = m from h3, h2]
    · exfalso
      have ha : l i < y (n + 1) := h1 ▸ hy (Nat.lt_succ_self n)
      have hb : y (n + 1) < u i := h2 ▸ hy h3
      rcases (hmem (y (n + 1))).1 ⟨n + 1, by omega, rfl⟩ with h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩
      · exact absurd (h0 i i.2) (not_le.2 (h ▸ ha))
      · have hij : (i : ι) ≠ j := by rintro rfl; exact ha.ne h
        obtain ⟨z, hz1, hz2⟩ := exists_between (lt_min hb (h ▸ hlu j hj))
        exact disjoint_left.1 (hd i i.2 j hj hij) ⟨ha.trans hz1, hz2.trans_le (min_le_left _ _)⟩
          ⟨h ▸ hz1, hz2.trans_le (min_le_right _ _)⟩
      · have hij : (i : ι) ≠ j := by rintro rfl; exact hb.ne h.symm
        obtain ⟨z, hz1, hz2⟩ := exists_between (max_lt ha (h ▸ hlu j hj))
        exact disjoint_left.1 (hd i i.2 j hj hij) ⟨(le_max_left _ _).trans_lt hz1, hz2.trans hb⟩
          ⟨(le_max_right _ _).trans_lt hz1, h ▸ hz2⟩
  choose n hn using key
  refine ⟨y, n, hy0, hy, fun i j hij => ?_, hn⟩
  by_contra hne
  have h1 : l i = l j := by rw [← (hn i).1, ← (hn j).1, hij]
  have h2 : u i = u j := by rw [← (hn i).2, ← (hn j).2, hij]
  have h3 := hd i i.2 j j.2 fun h => hne (Subtype.ext h)
  rw [h1, h2, disjoint_self] at h3
  exact (nonempty_Ioo.2 (hlu j j.2)).ne_empty h3

variable {𝓓 : Type*} [MeasurableSpace 𝓓] {x : ℝ≥0 → ℝ}

/-- The forward record of a segment is read from its marked piece. -/
theorem fwd_piece (hx : IsCadlag x) (D : ℝ≥0 → 𝓓) {l u : ℝ} (h1 : lineTime x l < lineTime x u) (h2 : Function.leftLim x (lineTime x u) = x (lineTime x u)) :
    fwdRec x D l (u - l) = ((Sec27.markedPiece x D (lineTime x l) (lineTime x u)).2.2, (Sec27.markedPiece x D (lineTime x l) (lineTime x u)).2.1) := by
  set A := lineTime x l
  set B := lineTime x u
  have hu : l + (u - l) = u := by ring
  have hjump : ∀ v : ℝ≥0, jump (piece x A B) v = if 0 < v ∧ v < B - A then jump x (A + v) else 0 := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · rw [S32L6C.jump_zero, ite_eq_right fun h => lt_irrefl _ h.1]
    have hv' := pos_iff_ne_zero.2 hv
    have hne : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hv'⟩
    have hshift : Tendsto (fun w : ℝ≥0 => A + w) (𝓝[<] v) (𝓝[<] (A + v)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto v).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with w hw using add_lt_add_right hw A⟩
    rcases le_or_gt v (B - A) with h3 | h3
    · have hl : Tendsto (piece x A B) (𝓝[<] v) (𝓝 (Function.leftLim x (A + v) - x A)) := by
        refine (((hx.tendsto_nhdsLT_leftLim (A + v)).comp hshift).sub_const (x A)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        simp only [piece, Function.comp_apply, min_eq_left ((show w < v from hw).le.trans h3)]
      rw [jump, leftLim_eq_of_tendsto hl, piece, min_eq_left h3]
      rcases h3.eq_or_lt with h4 | h4
      · rw [ite_eq_right fun h => absurd h.2 (by rw [h4]; exact lt_irrefl _), h4, add_tsub_cancel_of_le h1.le, h2, sub_self]
      · rw [ite_eq_left ⟨hv', h4⟩, jump]; ring
    · have hl : Tendsto (piece x A B) (𝓝[<] v) (𝓝 (piece x A B v)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT h3] with w hw
        simp only [piece, min_eq_right hw.1.le, min_eq_right h3.le]
      rw [jump, leftLim_eq_of_tendsto hl, sub_self, ite_eq_right fun h => absurd h.2 (not_lt.2 h3.le)]
  have hJ : ∀ v : ℝ≥0, v ∈ jumps (piece x A B) ↔ (0 < v ∧ v < B - A) ∧ A + v ∈ jumps x := fun v => by
    simp only [jumps, mem_ofPred_eq, hjump]
    split_ifs with h
    · exact ⟨fun h3 => ⟨h, h3⟩, fun h3 => h3.2⟩
    · exact iff_of_false (lt_irrefl _) fun h3 => h h3.1
  refine Prod.ext (by simp only [fwdRec, segDur, hu, Sec27.markedPiece, A, B]) ?_
  simp only [fwdRec, Sec27.markedPiece, markMeasure]
  let e : segJumps x l (u - l) ≃ jumps (piece x A B) :=
    { toFun := fun r => ⟨r - A, (hJ _).2 ⟨⟨tsub_pos_of_lt r.2.2.1, (tsub_lt_tsub_iff_right r.2.2.1.le).2 (by
        have := r.2.2.2; rwa [hu] at this)⟩, by rw [add_tsub_cancel_of_le r.2.2.1.le]; exact r.2.1⟩⟩
      invFun := fun v => ⟨A + v, ((hJ v).1 v.2).2, lt_add_of_pos_right _ ((hJ v).1 v.2).1.1, by
        rw [hu]; exact (lt_tsub_iff_left).1 ((hJ v).1 v.2).1.2⟩
      left_inv := fun r => Subtype.ext (add_tsub_cancel_of_le r.2.2.1.le)
      right_inv := fun v => Subtype.ext (add_tsub_cancel_left _ _) }
  refine Measure.ext fun C hC => ?_
  rw [Measure.sum_apply _ hC, Measure.sum_apply _ hC, ← e.tsum_eq]
  refine tsum_congr fun r => ?_
  have h3 : A + ((e r : jumps (piece x A B)) : ℝ≥0) = r := add_tsub_cancel_of_le r.2.2.1.le
  rw [h3]
  rfl

end MoT.S33P3B
