import MoT.Pf.S27_F1a

/-!
# 33.J2, part A: jumps and marks as Borel functions of the path and of the list

* `jump_neg`: the jump of `-x`.
* `jm`: the jump of a right continuous path with left limits at the time `v`, as a jointly Borel function of path and time.
* `Hit A N v`: "the list `N` has a point at the time `v` with mark in `A`", as a jointly Borel event of list and time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33J2

open MoT.Lev

/-! ## The sign -/

theorem leftLim_neg (x : ℝ≥0 → ℝ) (t : ℝ≥0) : Function.leftLim (fun u => -x u) t = -Function.leftLim x t := by
  by_cases h0 : t = 0
  · subst h0
    have hb : 𝓝[<] (0 : ℝ≥0) = ⊥ := by
      rw [show Iio (0 : ℝ≥0) = ∅ from Iio_eq_empty_iff.2 isMin_bot, nhdsWithin_empty]
    rw [leftLim_eq_of_eq_bot _ hb, leftLim_eq_of_eq_bot _ hb]
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
  by_cases h : ∃ y, Tendsto x (𝓝[<] t) (𝓝 y)
  · obtain ⟨y, hy⟩ := h
    rw [leftLim_eq_of_tendsto hy, leftLim_eq_of_tendsto hy.neg]
  · have h' : ¬ ∃ y, Tendsto (fun u => -x u) (𝓝[<] t) (𝓝 y) := fun ⟨y, hy⟩ => h ⟨-y, by simpa using hy.neg⟩
    rw [leftLim_eq_of_not_tendsto _ h, leftLim_eq_of_not_tendsto _ h']

theorem jump_neg (x : ℝ≥0 → ℝ) (t : ℝ≥0) : jump (fun u => -x u) t = -jump x t := by
  unfold jump
  rw [leftLim_neg]
  ring

/-! ## Dyadic labels -/

/-- The number of the dyadic interval of length `2^{-n}` which contains `t`. -/
def dy (n : ℕ) (t : ℝ≥0) : ℕ := ⌊t * 2 ^ n⌋₊

theorem measurable_dy (n : ℕ) : Measurable (dy n) := Nat.measurable_floor.comp (measurable_id.mul_const _)

theorem lt_of_dy_eq {n : ℕ} {u v : ℝ≥0} (h : dy n u = dy n v) : (u : ℝ) < v + (1 / 2) ^ n := by
  have h1 : u * 2 ^ n < (dy n v : ℝ≥0) + 1 := h ▸ Nat.lt_floor_add_one _
  have h2 : (dy n v : ℝ≥0) ≤ v * 2 ^ n := Nat.floor_le zero_le
  have h3 : (u : ℝ) * 2 ^ n < v * 2 ^ n + 1 := by exact_mod_cast h1.trans_le (add_le_add_left h2 1)
  have h4 : (0 : ℝ) < 2 ^ n := by positivity
  rw [one_div, inv_pow, ← mul_lt_mul_iff_left₀ h4, add_mul, inv_mul_cancel₀ h4.ne']
  exact h3

theorem tendsto_half : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem eq_of_dy {u v : ℝ≥0} (h : ∃ᶠ n in atTop, dy n u = dy n v) : u = v := by
  have key : ∀ a b : ℝ≥0, (∃ᶠ n in atTop, dy n a = dy n b) → a ≤ b := fun a b hab => by
    by_contra hlt
    have hlt : (0 : ℝ) < a - b := sub_pos.2 (by exact_mod_cast not_le.1 hlt)
    obtain ⟨n, h1, h2⟩ := (hab.and_eventually (tendsto_half.eventually_lt_const hlt)).exists
    have := lt_of_dy_eq h1
    linarith
  exact le_antisymm (key u v h) (key v u (h.mono fun _ h => h.symm))

/-! ## The jump as a Borel function of path and time -/

/-- The value `x_{v+} - x_{v-}` read at dyadic times. -/
def jm (x : ℝ≥0 → ℝ) (v : ℝ≥0) : ℝ :=
  limUnder atTop fun n : ℕ => x (((dy n v : ℝ≥0) + 1) / 2 ^ n) - x (((⌈v * 2 ^ n⌉₊ - 1 : ℕ) : ℝ≥0) / 2 ^ n)

theorem measurable_jm : Measurable fun q : (ℝ≥0 → ℝ) × ℝ≥0 => jm q.1 q.2 := by
  have ev : ∀ (c : ℕ → ℝ≥0) (k : ℝ≥0 → ℕ), Measurable k → Measurable fun q : (ℝ≥0 → ℝ) × ℝ≥0 => q.1 (c (k q.2)) := fun c k hk => by
    have h : Measurable fun q : (ℝ≥0 → ℝ) × ℕ => q.1 (c q.2) := measurable_from_prod_countable_left fun k => measurable_pi_apply (c k)
    exact h.comp (measurable_fst.prodMk (hk.comp measurable_snd))
  refine (StronglyMeasurable.limUnder fun n => Measurable.stronglyMeasurable ?_).measurable
  refine (ev (fun k => ((k : ℝ≥0) + 1) / 2 ^ n) (dy n) (measurable_dy n)).sub
    (ev (fun k => ((k - 1 : ℕ) : ℝ≥0) / 2 ^ n) (fun v => ⌈v * 2 ^ n⌉₊) ?_)
  exact Nat.measurable_ceil.comp (measurable_id.mul_const _)

theorem jm_eq {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (v : ℝ≥0) : jm x v = jump x v := by
  refine Tendsto.limUnder_eq (Tendsto.sub ?_ ?_)
  · refine (hx.isRightContinuous v).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩)
    · refine NNReal.tendsto_coe.1 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_half.const_add (v : ℝ)) (fun n => ?_) (fun n => ?_))
      · have h : v * 2 ^ n < (dy n v : ℝ≥0) + 1 := Nat.lt_floor_add_one _
        exact_mod_cast ((lt_div_iff₀ (by positivity)).2 h).le
      · have h : (dy n v : ℝ≥0) ≤ v * 2 ^ n := Nat.floor_le zero_le
        have h' : ((dy n v : ℝ≥0) : ℝ) ≤ v * 2 ^ n := by exact_mod_cast h
        have h4 : (0 : ℝ) < 2 ^ n := by positivity
        push_cast at h' ⊢
        rw [div_le_iff₀ h4, add_mul, inv_mul_cancel₀ h4.ne']
        linarith
    · exact (lt_div_iff₀ (show (0 : ℝ≥0) < 2 ^ n by positivity)).2 (Nat.lt_floor_add_one (v * 2 ^ n))
  · by_cases h0 : v = 0
    · subst h0
      have hb : 𝓝[<] (0 : ℝ≥0) = ⊥ := by
        rw [show Iio (0 : ℝ≥0) = ∅ from Iio_eq_empty_iff.2 isMin_bot, nhdsWithin_empty]
      rw [leftLim_eq_of_eq_bot _ hb]
      simp
    have hv : 0 < v := pos_iff_ne_zero.2 h0
    have hc : ∀ n : ℕ, (((⌈v * 2 ^ n⌉₊ - 1 : ℕ) : ℝ≥0) : ℝ) = (⌈v * 2 ^ n⌉₊ : ℝ) - 1 := fun n => by
      have : 0 < ⌈v * 2 ^ n⌉₊ := Nat.ceil_pos.2 (by positivity)
      rw [NNReal.coe_natCast, Nat.cast_sub this, Nat.cast_one]
    have h1 : ∀ n : ℕ, (⌈v * 2 ^ n⌉₊ : ℝ) < v * 2 ^ n + 1 := fun n => by
      exact_mod_cast Nat.ceil_lt_add_one (zero_le : 0 ≤ v * 2 ^ n)
    have h2 : ∀ n : ℕ, (v : ℝ) * 2 ^ n ≤ ⌈v * 2 ^ n⌉₊ := fun n => by exact_mod_cast Nat.le_ceil (v * 2 ^ n)
    have hlt : ∀ n : ℕ, ((⌈v * 2 ^ n⌉₊ - 1 : ℕ) : ℝ≥0) / 2 ^ n < v := fun n => by
      rw [← NNReal.coe_lt_coe, NNReal.coe_div, hc]
      push_cast
      rw [div_lt_iff₀ (by positivity)]
      linarith [h1 n]
    refine (hx.tendsto_nhdsLT_leftLim v).comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hlt⟩)
    refine NNReal.tendsto_coe.1 (tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_half.const_sub (v : ℝ)) tendsto_const_nhds (fun n => ?_) fun n => ?_)
    · have h4 : (0 : ℝ) < 2 ^ n := by positivity
      rw [NNReal.coe_div, hc]
      push_cast
      rw [le_div_iff₀ h4, sub_mul, inv_mul_cancel₀ h4.ne']
      linarith [h2 n]
    · exact_mod_cast (hlt n).le

/-! ## The mark at a time, as a Borel event of the list -/

variable {S : Type*} [MeasurableSpace S]

/-- Points of size above `1/(j+1)`, with mark in `A`, in the dyadic interval number `k` of level `n`. -/
def box (A : Set S) (j n k : ℕ) : Set (ℝ≥0 × ℝ × S) := {q | dy n q.1 = k ∧ 1 / ((j : ℝ) + 1) < q.2.1 ∧ q.2.2 ∈ A}

theorem measurableSet_box {A : Set S} (hA : MeasurableSet A) (j n k : ℕ) : MeasurableSet (box A j n k) :=
  (((measurable_dy n).comp measurable_fst) (measurableSet_singleton k)).inter
    ((measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter ((measurable_snd.comp measurable_snd) hA))

/-- The list `N` has a point at the time `v` with mark in `A`. -/
def Hit (A : Set S) (N : Measure (ℝ≥0 × ℝ × S)) (v : ℝ≥0) : Prop := ∃ j : ℕ, ∀ n : ℕ, 1 ≤ N (box A j n (dy n v))

theorem measurableSet_hit {A : Set S} (hA : MeasurableSet A) :
    MeasurableSet {q : Measure (ℝ≥0 × ℝ × S) × ℝ≥0 | Hit A q.1 q.2} := by
  have h : ∀ j n : ℕ, Measurable fun q : Measure (ℝ≥0 × ℝ × S) × ℝ≥0 => q.1 (box A j n (dy n q.2)) := fun j n => by
    have h : Measurable fun q : Measure (ℝ≥0 × ℝ × S) × ℕ => q.1 (box A j n q.2) :=
      measurable_from_prod_countable_left fun k => Measure.measurable_coe (measurableSet_box hA j n k)
    exact h.comp (measurable_fst.prodMk ((measurable_dy n).comp measurable_snd))
  have e : {q : Measure (ℝ≥0 × ℝ × S) × ℝ≥0 | Hit A q.1 q.2} = ⋃ j, ⋂ n, {q | 1 ≤ q.1 (box A j n (dy n q.2))} := by
    ext q
    simp only [Hit, mem_ofPred_eq, mem_iUnion, mem_iInter]
  rw [e]
  exact .iUnion fun j => .iInter fun n => measurableSet_le measurable_const (h j n)

theorem markMeasure_pos {J : Set ℝ≥0} {m : ℝ≥0 → S} {B : Set (ℝ≥0 × S)} (hB : MeasurableSet B) :
    1 ≤ markMeasure J m B ↔ ∃ u ∈ J, (u, m u) ∈ B := by
  rw [markMeasure, Measure.sum_apply _ hB]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have : ∑' u : J, Measure.dirac ((u : ℝ≥0), m u) B = 0 := ENNReal.tsum_eq_zero.2 fun u => by
      rw [Measure.dirac_apply' _ hB, indicator_of_notMem (hn u u.2)]
    rw [this] at h
    exact absurd h (by simp)
  · rintro ⟨u, hu, h⟩
    refine le_trans ?_ (ENNReal.le_tsum (⟨u, hu⟩ : J))
    rw [Measure.dirac_apply' _ hB, indicator_of_mem h, Pi.one_apply]

/-- For the list of the marked jumps of a path, `Hit` says what it should. -/
theorem hit_iff {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {m : ℝ≥0 → S} {v : ℝ≥0} (hv : v ∈ jumps x) {A : Set S} (hA : MeasurableSet A) :
    Hit A (markMeasure (jumps x) fun u => (jump x u, m u)) v ↔ m v ∈ A := by
  constructor
  · rintro ⟨j, h⟩
    have hε : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have hF := Pf.S27_F1.finite_jumps hx hε (v + 1)
    have h1 : ∀ n, ∃ u, (u ≤ v + 1 ∧ 1 / ((j : ℝ) + 1) < |jump x u|) ∧ dy n u = dy n v ∧ m u ∈ A := fun n => by
      obtain ⟨u, -, h2, h3, h4⟩ := (markMeasure_pos (measurableSet_box hA j n _)).1 (h n)
      refine ⟨u, ⟨?_, h3.trans_le (le_abs_self _)⟩, h2, h4⟩
      have h5 := lt_of_dy_eq h2
      have h6 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact_mod_cast (show (u : ℝ) ≤ v + 1 by linarith)
    by_contra hn
    have h2 : ∀ u ∈ {r : ℝ≥0 | r ≤ v + 1 ∧ 1 / ((j : ℝ) + 1) < |jump x r|}, ∀ᶠ n in atTop, ¬ (dy n u = dy n v ∧ m u ∈ A) := by
      intro u _
      by_contra hu
      have hu' : ∃ᶠ n in atTop, dy n u = dy n v ∧ m u ∈ A := hu
      have huv := eq_of_dy (hu'.mono fun _ h => h.1)
      exact hn (huv ▸ hu'.exists.choose_spec.2)
    obtain ⟨n, hn'⟩ := ((eventually_all_finite hF).2 h2).exists
    obtain ⟨u, h3, h4⟩ := h1 n
    exact hn' u h3 h4
  · intro h
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < jump x v from hv)
    exact ⟨j, fun n => (markMeasure_pos (measurableSet_box hA j n _)).2 ⟨v, hv, rfl, hj, h⟩⟩

/-! ## The two Borel facts, for functions of a parameter -/

theorem meas_jm {α : Type*} [MeasurableSpace α] {f : α → ℝ≥0 → ℝ} {w : α → ℝ≥0} (hf : Measurable f) (hw : Measurable w) :
    Measurable fun a => jm (f a) (w a) := by
  have h := measurable_jm.comp (hf.prodMk hw)
  exact h

theorem meas_hit {α : Type*} [MeasurableSpace α] {f : α → Measure (ℝ≥0 × ℝ × S)} {w : α → ℝ≥0} (hf : Measurable f) (hw : Measurable w)
    {A : Set S} (hA : MeasurableSet A) : MeasurableSet {a | Hit A (f a) (w a)} := by
  have h := (hf.prodMk hw) (measurableSet_hit hA)
  exact h

attribute [irreducible] jm Hit

end MoT.S33J2
