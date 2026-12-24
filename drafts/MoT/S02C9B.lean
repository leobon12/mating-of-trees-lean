import MoT.Pf.S02_B6b

/-!
# 2.C9, part B: sums along a dyadic grid

Path by path: the increments of a continuous function over the grid intervals that start in a gap of `F` at an age larger than `δ`
sum to `∑ (w b - w (a + δ))` over the gaps `(a,b)` longer than `δ`, in the limit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MoT.Lev
open scoped NNReal Classical

namespace MoT.S02C9

/-- The grid point `j/2^k`. -/
def gr (k j : ℕ) : ℝ≥0 := (j : ℝ≥0) / 2 ^ k

/-- The increment over the `j`-th interval of the grid. -/
def dl (w : ℝ≥0 → ℝ) (k j : ℕ) : ℝ := w (gr k (j + 1)) - w (gr k j)

lemma tele (w : ℝ≥0 → ℝ) (k c n : ℕ) :
    ∑ j ∈ Finset.range n, (if j < c then dl w k j else 0) = w (gr k (min c n)) - w (gr k 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs with h
    · rw [min_eq_right h.le, min_eq_right (Nat.succ_le_of_lt h), dl]; ring
    · rw [min_eq_left (not_lt.1 h), min_eq_left ((not_lt.1 h).trans n.le_succ), add_zero]

lemma gr_lt_iff (k j : ℕ) (b : ℝ≥0) : gr k j < b ↔ j < ⌈b * 2 ^ k⌉₊ := by
  rw [gr, div_lt_iff₀ (by positivity), Nat.lt_ceil]

lemma gr_le_iff (k j : ℕ) (b : ℝ≥0) : gr k j ≤ b ↔ j < ⌊b * 2 ^ k⌋₊ + 1 := by
  rw [gr, div_le_iff₀ (by positivity), Nat.lt_succ_iff, Nat.le_floor_iff zero_le]

lemma tendsto_inv_pow : Tendsto (fun k : ℕ => (1 / 2 ^ k : ℝ≥0)) atTop (𝓝 0) := by
  have := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by norm_num)
  simpa [div_pow] using this

/-- Grid points next to `b`, stopped at the integer `m`. -/
lemma tendsto_gr {c : ℕ → ℕ} {b : ℝ≥0} (m : ℕ) (h1 : ∀ k, b * 2 ^ k ≤ c k) (h2 : ∀ k, (c k : ℝ≥0) ≤ b * 2 ^ k + 1) :
    Tendsto (fun k => gr k (min (c k) (m * 2 ^ k))) atTop (𝓝 (min b m)) := by
  have e : ∀ k, gr k (min (c k) (m * 2 ^ k)) = min ((c k : ℝ≥0) / 2 ^ k) m := fun k => by
    have hk : (0 : ℝ≥0) < 2 ^ k := by positivity
    rw [gr, Nat.cast_min, ← min_div_div_right hk.le]
    congr 1
    push_cast
    exact mul_div_cancel_right₀ _ hk.ne'
  simp only [e]
  refine Tendsto.min ?_ tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h := fun k => b + 1 / 2 ^ k)
    (by simpa using tendsto_const_nhds.add tendsto_inv_pow) (fun k => ?_) fun k => ?_
  · exact (le_div_iff₀ (by positivity)).2 (h1 k)
  · dsimp only
    rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
    exact h2 k

variable {w : ℝ≥0 → ℝ}

/-- The increments up to a time `b` sum to `w (b ∧ m)`. -/
lemma tendsto_upto (hw : Continuous w) (h0 : w 0 = 0) (b : ℝ≥0) (m : ℕ) :
    Tendsto (fun k => ∑ j ∈ Finset.range (m * 2 ^ k), (if gr k j < b then dl w k j else 0)) atTop (𝓝 (w (min b m))) := by
  have e : ∀ k, ∑ j ∈ Finset.range (m * 2 ^ k), (if gr k j < b then dl w k j else 0) =
      w (gr k (min ⌈b * 2 ^ k⌉₊ (m * 2 ^ k))) := fun k => by
    simp only [gr_lt_iff]
    rw [tele]; simp [gr, h0]
  simp only [e]
  exact (hw.tendsto _).comp (tendsto_gr m (fun k => Nat.le_ceil _) fun k => (Nat.ceil_lt_add_one zero_le).le)

lemma tendsto_between (hw : Continuous w) (h0 : w 0 = 0) {a b : ℝ≥0} (hab : a < b) (m : ℕ) :
    Tendsto (fun k => ∑ j ∈ Finset.range (m * 2 ^ k), (if a < gr k j ∧ gr k j < b then dl w k j else 0)) atTop
      (𝓝 (w (min b m) - w (min a m))) := by
  have e1 : Tendsto (fun k => ∑ j ∈ Finset.range (m * 2 ^ k), (if gr k j ≤ a then dl w k j else 0)) atTop (𝓝 (w (min a m))) := by
    have e : ∀ k, ∑ j ∈ Finset.range (m * 2 ^ k), (if gr k j ≤ a then dl w k j else 0) =
        w (gr k (min (⌊a * 2 ^ k⌋₊ + 1) (m * 2 ^ k))) := fun k => by
      simp only [gr_le_iff]
      rw [tele]; simp [gr, h0]
    simp only [e]
    refine (hw.tendsto _).comp (tendsto_gr m (fun k => ?_) fun k => ?_)
    · push_cast; exact (Nat.lt_floor_add_one _).le
    · push_cast; gcongr; exact Nat.floor_le zero_le
  refine ((tendsto_upto hw h0 b m).sub e1).congr fun k => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : gr k j ≤ a
  · simp [h1, h1.trans_lt hab]
  · simp [h1, not_le.1 h1]

/-! ## The gaps -/

variable {F : Set ℝ≥0}

lemma exists_gap (hF : IsClosed F) (h0 : (0 : ℝ≥0) ∈ F) {q s : ℝ≥0} (hs : s ∈ F) (hqs : q < s) (hq : q ∉ F) :
    ∃ a b, IsGap F a b ∧ a < q ∧ q < b ∧ b ≤ s := by
  have hA : (F ∩ Iic q).Nonempty := ⟨0, h0, mem_Iic.2 zero_le⟩
  have hB : (F ∩ Ici q).Nonempty := ⟨s, hs, hqs.le⟩
  have ha := (hF.inter isClosed_Iic).csSup_mem hA ⟨q, fun _ h => h.2⟩
  have hb := (hF.inter isClosed_Ici).csInf_mem hB (OrderBot.bddBelow _)
  have ha' : sSup (F ∩ Iic q) < q := lt_of_le_of_ne ha.2 fun h => hq (h ▸ ha.1)
  have hb' : q < sInf (F ∩ Ici q) := lt_of_le_of_ne hb.2 fun h => hq (h.symm ▸ hb.1)
  refine ⟨_, _, ⟨ha'.trans hb', ha.1, hb.1, fun t ht htF => ?_⟩, ha', hb', csInf_le (OrderBot.bddBelow _) ⟨hs, hqs.le⟩⟩
  rcases le_total t q with h | h
  · exact not_le.2 ht.1 (le_csSup ⟨q, fun _ h => h.2⟩ ⟨htF, h⟩)
  · exact not_le.2 ht.2 (csInf_le (OrderBot.bddBelow _) ⟨htF, h⟩)

lemma gap_unique {g g' : ℝ≥0 × ℝ≥0} (h : IsGap F g.1 g.2) (h' : IsGap F g'.1 g'.2) {q : ℝ≥0} (hq : q ∈ Ioo g.1 g.2)
    (hq' : q ∈ Ioo g'.1 g'.2) : g = g' := by
  have h1 : ∀ {c d : ℝ≥0 × ℝ≥0}, IsGap F c.1 c.2 → IsGap F d.1 d.2 → q ∈ Ioo c.1 c.2 → q ∈ Ioo d.1 d.2 → c.1 ≤ d.1 ∧ d.2 ≤ c.2 :=
    fun hc hd h1 h2 => ⟨not_lt.1 fun h => hd.empty _ ⟨h, h1.1.trans h2.2⟩ hc.left,
      not_lt.1 fun h => hd.empty _ ⟨h2.1.trans h1.2, h⟩ hc.right⟩
  obtain ⟨a1, a2⟩ := h1 h h' hq hq'
  obtain ⟨b1, b2⟩ := h1 h' h hq' hq
  exact Prod.ext (le_antisymm a1 b1) (le_antisymm b2 a2)

/-- The gaps with right end at most `s`, longer than `δ`. -/
def gapsTo (F : Set ℝ≥0) {δ : ℝ≥0} (hδ : 0 < δ) (s : ℝ≥0) : Finset (ℝ≥0 × ℝ≥0) :=
  (Pf.S02_B6b.finite_gaps F (NNReal.coe_pos.2 hδ) s).toFinset

lemma mem_gapsTo {δ : ℝ≥0} (hδ : 0 < δ) (s : ℝ≥0) (g : ℝ≥0 × ℝ≥0) :
    g ∈ gapsTo F hδ s ↔ IsGap F g.1 g.2 ∧ g.2 ≤ s ∧ g.1 + δ < g.2 := by
  rw [gapsTo, Finite.mem_toFinset]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [← NNReal.coe_lt_coe, NNReal.coe_add, lt_sub_iff_add_lt, add_comm]

lemma indicator_gaps (hF : IsClosed F) (h0 : (0 : ℝ≥0) ∈ F) {s : ℝ≥0} (hs : s ∈ F) {δ : ℝ≥0} (hδ : 0 < δ) (q : ℝ≥0) (x : ℝ) :
    (if q < s ∧ ¬ (F ∩ Icc (q - δ) q).Nonempty then x else 0) =
      ∑ g ∈ gapsTo F hδ s, if g.1 + δ < q ∧ q < g.2 then x else 0 := by
  by_cases h : q < s ∧ ¬ (F ∩ Icc (q - δ) q).Nonempty
  · rw [ite_eq_left h]
    have hq : q ∉ F := fun hq => h.2 ⟨q, hq, tsub_le_self, le_rfl⟩
    obtain ⟨a, b, hg, haq, hqb, hbs⟩ := exists_gap hF h0 hs h.1 hq
    have ha : a + δ < q := by
      refine lt_tsub_iff_right.1 (not_le.1 fun hle => h.2 ⟨a, hg.left, hle, haq.le⟩)
    rw [Finset.sum_eq_single_of_mem (a, b) ((mem_gapsTo hδ s _).2 ⟨hg, hbs, ha.trans hqb⟩), ite_eq_left ⟨ha, hqb⟩]
    intro g hg' hne
    refine ite_eq_right fun hq' => hne ?_
    exact gap_unique ((mem_gapsTo hδ s _).1 hg').1 hg ⟨(le_self_add).trans_lt hq'.1, hq'.2⟩ ⟨haq, hqb⟩
  · rw [ite_eq_right h]
    refine (Finset.sum_eq_zero fun g hg => ite_eq_right fun hq => h ?_).symm
    obtain ⟨hg1, hg2, -⟩ := (mem_gapsTo hδ s _).1 hg
    refine ⟨hq.2.trans_le hg2, fun ⟨t, htF, ht1, ht2⟩ => hg1.empty t ⟨?_, ht2.trans_lt hq.2⟩ htF⟩
    exact (lt_tsub_iff_right.2 hq.1).trans_le ht1

/-- The sum over the gaps longer than `δ`, of the increment from age `δ` to the end, stopped at time `m`. -/
def gapSum (F : Set ℝ≥0) {δ : ℝ≥0} (hδ : 0 < δ) (s : ℝ≥0) (w : ℝ≥0 → ℝ) (m : ℕ) : ℝ :=
  ∑ g ∈ gapsTo F hδ s, (w (min g.2 m) - w (min (g.1 + δ) m))

/-- **Limit along the grid.** -/
theorem tendsto_gapSum (hw : Continuous w) (hw0 : w 0 = 0) (hF : IsClosed F) (h0 : (0 : ℝ≥0) ∈ F) {s : ℝ≥0} (hs : s ∈ F)
    {δ : ℝ≥0} (hδ : 0 < δ) (m : ℕ) :
    Tendsto (fun k => ∑ j ∈ Finset.range (m * 2 ^ k),
      (if gr k j < s ∧ ¬ (F ∩ Icc (gr k j - δ) (gr k j)).Nonempty then dl w k j else 0)) atTop (𝓝 (gapSum F hδ s w m)) := by
  simp only [indicator_gaps hF h0 hs hδ]
  simp only [Finset.sum_comm (s := Finset.range _)]
  exact tendsto_finsetSum _ fun g hg => tendsto_between hw hw0 ((mem_gapsTo hδ s _).1 hg).2.2 m

end MoT.S02C9
