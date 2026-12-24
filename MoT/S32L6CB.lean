import MoT.S32L6CA
import MoT.S32L6CDef

/-!
# 32.L6c, part B: jumps and lifetime of a cadlag path from its code
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L6C

open MoT.Lev

variable {V : ℝ≥0 → ℝ}

/-- A jump is the limit of increments along the dense times. -/
theorem approx (hV : IsCadlag V) {i j : ℕ} {r : ℝ≥0} (h1 : q i < r) (h2 : r ≤ q j) {ε : ℝ} {δ : ℝ≥0} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ a b, q i ≤ q a ∧ q a < q b ∧ q b ≤ q j ∧ q b < q a + δ ∧ |code V b - code V a - jump V r| < ε := by
  have hr : 0 < r := pos_of_gt h1
  have hδ2 : 0 < δ / 2 := by positivity
  have l1 : ∀ᶠ y in 𝓝[<] r, |V y - Function.leftLim V r| < ε / 2 := by
    have := (hV.tendsto_nhdsLT_leftLim r) (Metric.ball_mem_nhds _ (half_pos hε))
    exact this
  obtain ⟨a0, ha0, h3⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h1).1 l1
  obtain ⟨a, ha, har⟩ := exists_q (a := max a0 (max (q i) (r - δ / 2))) (b := r)
    (max_lt ha0 (max_lt h1 (tsub_lt_self hr hδ2)))
  simp only [max_lt_iff] at ha
  have hda : r < q a + δ / 2 := by
    exact lt_add_of_tsub_lt_right ha.2.2
  have e1 := h3 ⟨ha.1, har⟩
  have hb : ∃ b, r ≤ q b ∧ q b ≤ q j ∧ q b < r + δ / 2 ∧ |V (q b) - V r| < ε / 2 := by
    rcases h2.eq_or_lt with e | h
    · exact ⟨j, h2, le_rfl, by rw [← e]; exact lt_add_of_pos_right r hδ2, by rw [← e, sub_self, abs_zero]; exact half_pos hε⟩
    · have l2 : ∀ᶠ y in 𝓝[>] r, |V y - V r| < ε / 2 := (hV.1 r).tendsto (Metric.ball_mem_nhds _ (half_pos hε))
      obtain ⟨b0, hb0, h4⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' h).1 l2
      obtain ⟨b, hb, hb'⟩ := exists_q (a := r) (b := min b0 (min (q j) (r + δ / 2)))
        (lt_min hb0 (lt_min h (lt_add_of_pos_right r hδ2)))
      simp only [lt_min_iff] at hb'
      exact ⟨b, hb.le, hb'.2.1.le, hb'.2.2, h4 ⟨hb, hb'.1⟩⟩
  obtain ⟨b, hb1, hb2, hb3, hb4⟩ := hb
  refine ⟨a, b, ha.2.1.le, har.trans_le hb1, hb2, hb3.trans ?_, ?_⟩
  · calc r + δ / 2 < q a + δ / 2 + δ / 2 := by gcongr
      _ = q a + δ := by rw [add_assoc, add_halves]
  · have e1' : |V (q a) - Function.leftLim V r| < ε / 2 := e1
    rw [abs_lt] at e1' hb4 ⊢
    simp only [code, jump]
    constructor <;> linarith [e1'.1, e1'.2, hb4.1, hb4.2]

theorem inv_pos_nn (n : ℕ) : (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) := by positivity

theorem big_iff (hV : IsCadlag V) {i j : ℕ} {h : ℝ≥0∞} :
    Big i j h (code V) ↔ ∃ r, q i < r ∧ r ≤ q j ∧ h < ENNReal.ofReal (jump V r) := by
  constructor
  · rintro ⟨m, hm, H⟩
    choose a b h1 h2 h3 h4 h5 using H
    obtain ⟨φ, -, h6 | ⟨r, hr1, hr2, h6⟩⟩ := cluster hV h1 h2 h3 h4
    · have : (q m : ℝ) ≤ 0 := ge_of_tendsto' h6 fun n => (h5 _).le
      have h0 : q m = 0 := le_antisymm (by exact_mod_cast this) zero_le
      simp [h0] at hm
    · have : (q m : ℝ) ≤ jump V r := ge_of_tendsto' h6 fun n => (h5 _).le
      refine ⟨r, hr1, hr2, hm.trans_le ?_⟩
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal this
  · rintro ⟨r, h1, h2, h3⟩
    lift h to ℝ≥0 using h3.ne_top
    obtain ⟨m, hm1, hm2⟩ := exists_q (ENNReal.coe_lt_coe.1 h3)
    have hm3 : (q m : ℝ) < jump V r := Real.lt_toNNReal_iff_coe_lt.1 hm2
    refine ⟨m, ENNReal.coe_lt_coe.2 hm1, fun n => ?_⟩
    obtain ⟨a, b, k1, k2, k3, k4, k5⟩ := approx hV h1 h2 (sub_pos.2 hm3) (inv_pos_nn n)
    refine ⟨a, b, k1, k2, k3, k4, ?_⟩
    linarith [(abs_lt.1 k5).1]

theorem many_iff (hV : IsCadlag V) {h : ℝ≥0∞} (m : ℕ) : ∀ j, Many h (code V) m j ↔
    ∃ S : Finset ℝ≥0, S.card = m ∧ ∀ r ∈ S, 0 < r ∧ r ≤ q j ∧ h < ENNReal.ofReal (jump V r) := by
  induction m with
  | zero => exact fun j => ⟨fun _ => ⟨∅, rfl, by simp⟩, fun _ => trivial⟩
  | succ m ih =>
    intro j
    simp only [Many, ih, big_iff hV]
    constructor
    · rintro ⟨i, ⟨S, hS, h1⟩, hij, r, h2, h3, h4⟩
      have hr : r ∉ S := fun hr => absurd (h1 r hr).2.1 (not_le.2 h2)
      refine ⟨insert r S, by rw [Finset.card_insert_of_notMem hr, hS], fun s hs => ?_⟩
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact ⟨pos_of_gt h2, h3, h4⟩
      · exact ⟨(h1 s hs).1, (h1 s hs).2.1.trans hij.le, (h1 s hs).2.2⟩
    · rintro ⟨S, hS, h1⟩
      have hne : S.Nonempty := Finset.card_pos.1 (by omega)
      have hr := S.max'_mem hne
      set r := S.max' hne with hrdef
      have hlt : (S.erase r).sup id < r := by
        rw [Finset.sup_lt_iff (by simpa using (h1 r hr).1)]
        exact fun s hs => lt_of_le_of_ne (S.le_max' s (Finset.mem_of_mem_erase hs)) (Finset.ne_of_mem_erase hs)
      obtain ⟨i, hi1, hi2⟩ := exists_q hlt
      refine ⟨i, ⟨S.erase r, by rw [Finset.card_erase_of_mem hr]; omega, fun s hs => ?_⟩, hi2.trans_le (h1 r hr).2.1, r, hi2, (h1 r hr).2⟩
      have := h1 s (Finset.mem_of_mem_erase hs)
      exact ⟨this.1, (Finset.le_sup (f := id) hs).trans hi1.le, this.2.2⟩

theorem many_iff' (hV : IsCadlag V) {h : ℝ≥0∞} (m : ℕ) : (∃ j, Many h (code V) m j) ↔
    ∃ S : Finset ℝ≥0, S.card = m ∧ ∀ r ∈ S, h < ENNReal.ofReal (jump V r) := by
  simp only [many_iff hV]
  constructor
  · rintro ⟨j, S, h1, h2⟩
    exact ⟨S, h1, fun r hr => (h2 r hr).2.2⟩
  · rintro ⟨S, h1, h2⟩
    obtain ⟨j, hj, -⟩ := exists_q (lt_add_one (S.sup id))
    refine ⟨j, S, h1, fun r hr => ⟨pos_of_jump (V := V) fun e => ?_, (Finset.le_sup (f := id) hr).trans hj.le, h2 r hr⟩⟩
    have := h2 r hr
    simp [e] at this

theorem hit_iff (hV : IsCadlag V) {j : ℕ} {x : ℝ} (hx : 0 < x) : Hit j x (code V) ↔ ∃ r, r ≤ q j ∧ jump V r = x := by
  constructor
  · intro H
    choose a b h2 h3 h4 h5 using H
    obtain ⟨φ, hφ, h6⟩ := cluster hV (s := 0) (fun _ => zero_le) h2 h3 h4
    have h7 : Tendsto (fun n => V (q (b (φ n))) - V (q (a (φ n)))) atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => (h5 (φ n)).le) ?_
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    rcases h6 with h6 | ⟨r, -, hr, h6⟩
    · exact absurd (tendsto_nhds_unique h7 h6) hx.ne'
    · exact ⟨r, hr, tendsto_nhds_unique h6 h7⟩
  · rintro ⟨r, hr, rfl⟩ n
    obtain ⟨i, -, hi⟩ := exists_q (pos_of_jump hx.ne')
    obtain ⟨a, b, -, k2, k3, k4, k5⟩ := approx hV hi hr (Nat.one_div_pos_of_nat (α := ℝ) (n := n)) (inv_pos_nn n)
    exact ⟨a, b, k2, k3, k4, k5⟩

end MoT.S32L6C
