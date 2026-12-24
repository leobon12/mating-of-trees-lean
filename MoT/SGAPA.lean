import MoT.Pf.S27_F1a

/-!
# From scaling and upward jumps to the Laplace exponent, part A: paths, and walks with steps `≥ -1`

* `exists_mesh`: a càdlàg path without downward jumps loses less than `1` over short times; `exists_lower`: it is bounded below.
* `walk_bound`: a walk with independent steps of one law, all `≥ -1`, which goes below `-a` with probability at most `1/3` in `n`
  steps, has `E e^{-l S_n} ≤ 3`, where `e^{l(a+1)} = 3/2`. (Restart at the first passage, as an induction on the number of steps.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.SGAP

open MoT.Lev

/-! ## Paths -/

lemma exists_mesh {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (hj : ∀ t, 0 ≤ jump x t) (T : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ≥0, s ≤ T → s ≤ t → (t : ℝ) - s < δ → -1 < x t - x s := by
  choose d hd H using fun r => Pf.S27_F1.near hx r (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (s := Icc (0 : ℝ≥0) T) (c := fun r : ℝ≥0 => Metric.ball r (d r))
    isCompact_Icc (fun _ => Metric.isOpen_ball) fun r _ => mem_iUnion.2 ⟨r, Metric.mem_ball_self (hd r)⟩
  refine ⟨δ, hδ, fun s t hs hst hlt => ?_⟩
  obtain ⟨r, hr⟩ := h s ⟨zero_le, hs⟩
  have h1 : |(s : ℝ) - r| < d r := by
    simpa [NNReal.dist_eq] using hr (Metric.mem_ball_self hδ)
  have h2 : |(t : ℝ) - r| < d r := by
    have : t ∈ Metric.ball s δ := by
      rw [Metric.mem_ball, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))]; exact hlt
    simpa [NNReal.dist_eq] using hr this
  have hjr := hj r
  rw [jump] at hjr
  rcases lt_or_ge s r with a | a <;> rcases lt_or_ge t r with b | b
  · have := abs_lt.1 ((H r s h1).1 a); have := abs_lt.1 ((H r t h2).1 b); linarith
  · have := abs_lt.1 ((H r s h1).1 a); have := abs_lt.1 ((H r t h2).2 b); linarith
  · exact absurd (a.trans hst) (not_le.2 b)
  · have := abs_lt.1 ((H r s h1).2 a); have := abs_lt.1 ((H r t h2).2 b); linarith

lemma exists_lower {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (T : ℝ≥0) : ∃ B : ℕ, ∀ t ≤ T, -(B : ℝ) < x t := by
  have h : ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ≥0) T, B < x t := by
    refine IsCompact.induction_on (p := fun S : Set ℝ≥0 => ∃ B : ℝ, ∀ t ∈ S, B < x t) isCompact_Icc ⟨0, by simp⟩
      (fun s t hst ⟨B, hB⟩ => ⟨B, fun u hu => hB u (hst hu)⟩) (fun s t ⟨B, hB⟩ ⟨C, hC⟩ => ⟨min B C, fun u hu => ?_⟩) fun r _ => ?_
    · rcases hu with hu | hu
      · exact (min_le_left _ _).trans_lt (hB u hu)
      · exact (min_le_right _ _).trans_lt (hC u hu)
    · obtain ⟨d, hd, H⟩ := Pf.S27_F1.near hx r one_pos
      refine ⟨Metric.ball r d, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds r hd),
        min (Function.leftLim x r) (x r) - 1, fun q hq => ?_⟩
      have h1 : |(q : ℝ) - r| < d := by simpa [NNReal.dist_eq] using hq
      rcases lt_or_ge q r with a | a
      · have := abs_lt.1 ((H q h1).1 a); linarith [min_le_left (Function.leftLim x r) (x r)]
      · have := abs_lt.1 ((H q h1).2 a); linarith [min_le_right (Function.leftLim x r) (x r)]
  obtain ⟨B, hB⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_ge (-B)
  exact ⟨n, fun t ht => by linarith [hB t ⟨zero_le, ht⟩]⟩

/-! ## Walks -/

/-- The walk from `y` with the steps `v` is at some time at most `-a`. -/
def Hit (a : ℝ) : (n : ℕ) → (Fin n → ℝ) → ℝ → Prop
  | 0, _, y => y ≤ -a
  | n + 1, v, y => y ≤ -a ∨ Hit a n (fun i => v i.succ) (y + v 0)

lemma measurableSet_hit (a : ℝ) : ∀ n : ℕ, MeasurableSet {q : (Fin n → ℝ) × ℝ | Hit a n q.1 q.2}
  | 0 => measurableSet_le measurable_snd measurable_const
  | n + 1 => by
    have h : Measurable fun q : (Fin (n + 1) → ℝ) × ℝ => ((fun i : Fin n => q.1 i.succ), q.2 + q.1 0) := by fun_prop
    exact (measurableSet_le measurable_snd measurable_const).union (h (measurableSet_hit a n))

lemma exists_of_hit {a : ℝ} (w : ℕ → ℝ) : ∀ (n j : ℕ) (y : ℝ), Hit a n (fun i => w (j + i)) y →
    ∃ k ≤ n, y + ∑ i ∈ Finset.range k, w (j + i) ≤ -a
  | 0, _, y, h => ⟨0, le_rfl, by simpa [Hit] using h⟩
  | n + 1, j, y, h => by
    rcases h with h | h
    · exact ⟨0, Nat.zero_le _, by simpa using h⟩
    · have e : (fun i : Fin n => w (j + (i.succ : Fin (n + 1)))) = fun i : Fin n => w (j + 1 + i) := by
        funext i; congr 1; simp; ring
      rw [e] at h
      obtain ⟨k, hk, hs⟩ := exists_of_hit w n (j + 1) _ h
      refine ⟨k + 1, by omega, ?_⟩
      rw [Finset.sum_range_succ']
      have e2 : ∀ i, w (j + (i + 1)) = w (j + 1 + i) := fun i => by congr 1; ring
      simp only [e2]
      simp only [Fin.val_zero, add_zero] at hs ⊢
      linarith

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma pi_hit_succ (a : ℝ) (n : ℕ) {y : ℝ} (hy : ¬ y ≤ -a) :
    Measure.pi (fun _ : Fin (n + 1) => μ) {v | Hit a (n + 1) v y} = ∫⁻ z, Measure.pi (fun _ : Fin n => μ) {v | Hit a n v (y + z)} ∂μ := by
  have hm : MeasurableSet {q : ℝ × (Fin n → ℝ) | Hit a n q.2 (y + q.1)} := by
    have h : Measurable fun q : ℝ × (Fin n → ℝ) => (q.2, y + q.1) := by fun_prop
    exact h (measurableSet_hit a n)
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).measure_preimage hm.nullMeasurableSet
  rw [Measure.prod_apply hm] at h
  refine Eq.trans (congrArg _ ?_) h
  ext v
  show Hit a (n + 1) v y ↔ Hit a n (fun i => v ((0 : Fin (n + 1)).succAbove i)) (y + v 0)
  simp only [Hit, hy, false_or, Fin.succAbove_zero]

/-- `E e^{-lξ}` for one step. -/
def lap (μ : Measure ℝ) (l : ℝ) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (Real.exp (-(l * z))) ∂μ

lemma walk_aux {a l : ℝ} (hl : 0 ≤ l) (hμ : ∀ᵐ z ∂μ, -1 ≤ z) {n : ℕ} {C : ℝ≥0∞}
    (hC : ∀ k ≤ n, ENNReal.ofReal (Real.exp (l * (a + 1))) * lap μ l ^ k ≤ C) :
    ∀ m ≤ n, ∀ y : ℝ, -a - 1 ≤ y → ENNReal.ofReal (Real.exp (-(l * y))) * lap μ l ^ m ≤
      ENNReal.ofReal (Real.exp (l * a)) + C * Measure.pi (fun _ : Fin m => μ) {v | Hit a m v y} := by
  have hlow : ∀ m ≤ n, ∀ y : ℝ, -a - 1 ≤ y → y ≤ -a → ENNReal.ofReal (Real.exp (-(l * y))) * lap μ l ^ m ≤
      ENNReal.ofReal (Real.exp (l * a)) + C * Measure.pi (fun _ : Fin m => μ) {v | Hit a m v y} := by
    intro m hm y hy hya
    have : {v : Fin m → ℝ | Hit a m v y} = univ := by
      refine eq_univ_of_forall fun v => ?_
      cases m with
      | zero => exact hya
      | succ m => exact Or.inl hya
    rw [this, measure_univ, mul_one]
    refine le_trans ?_ (le_trans (hC m hm) le_add_self)
    gcongr
    nlinarith
  intro m
  induction m with
  | zero =>
    intro hm y hy
    by_cases hya : y ≤ -a
    · exact hlow 0 hm y hy hya
    rw [pow_zero, mul_one]
    refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) le_self_add
    nlinarith [not_le.1 hya]
  | succ m ih =>
    intro hm y hy
    by_cases hya : y ≤ -a
    · exact hlow (m + 1) hm y hy hya
    have hme : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (-(l * z))) := by fun_prop
    have hmh : Measurable fun z : ℝ => Measure.pi (fun _ : Fin m => μ) {v | Hit a m v (y + z)} := by
      have h : MeasurableSet {q : ℝ × (Fin m → ℝ) | Hit a m q.2 (y + q.1)} := by
        have h : Measurable fun q : ℝ × (Fin m → ℝ) => (q.2, y + q.1) := by fun_prop
        exact h (measurableSet_hit a m)
      exact measurable_measure_prodMk_left h
    calc ENNReal.ofReal (Real.exp (-(l * y))) * lap μ l ^ (m + 1)
        = ∫⁻ z, ENNReal.ofReal (Real.exp (-(l * (y + z)))) * lap μ l ^ m ∂μ := by
          have e : ∀ z, ENNReal.ofReal (Real.exp (-(l * (y + z)))) * lap μ l ^ m =
              ENNReal.ofReal (Real.exp (-(l * y))) * lap μ l ^ m * ENNReal.ofReal (Real.exp (-(l * z))) := fun z => by
            rw [show -(l * (y + z)) = -(l * y) + -(l * z) by ring, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
          simp_rw [e]
          rw [lintegral_const_mul _ hme, pow_succ, ← mul_assoc]; rfl
      _ ≤ ∫⁻ z, (ENNReal.ofReal (Real.exp (l * a)) + C * Measure.pi (fun _ : Fin m => μ) {v | Hit a m v (y + z)}) ∂μ := by
          refine lintegral_mono_ae (hμ.mono fun z hz => ih (by omega) _ ?_)
          linarith [not_le.1 hya]
      _ = _ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ hmh,
            pi_hit_succ a m hya]

/-- **The bound for walks with steps `≥ -1`.** -/
theorem walk_bound {a l : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hla : Real.exp (l * (a + 1)) = 3 / 2) (hμ : ∀ᵐ z ∂μ, -1 ≤ z) (n : ℕ)
    (h : Measure.pi (fun _ : Fin n => μ) {v | Hit a n v 0} ≤ ENNReal.ofReal (1 / 3)) : lap μ l ^ n ≤ 3 := by
  have hfin : lap μ l ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (Real.exp l)) ENNReal.ofReal_ne_top ?_
    refine (lintegral_mono_ae (hμ.mono fun z hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))).trans_eq
      (by rw [lintegral_const, measure_univ, mul_one])
    nlinarith
  set W : ℝ≥0∞ := max 1 (lap μ l ^ n) with hW
  have hWt : W ≠ ⊤ := (max_lt ENNReal.one_lt_top (ENNReal.pow_lt_top hfin.lt_top)).ne
  have hC : ∀ k ≤ n, ENNReal.ofReal (Real.exp (l * (a + 1))) * lap μ l ^ k ≤ ENNReal.ofReal (3 / 2) * W := fun k hk => by
    rw [hla]
    gcongr
    rcases le_total (lap μ l) 1 with h1 | h1
    · exact (pow_le_one' h1 k).trans (le_max_left _ _)
    · exact (pow_le_pow_right₀ h1 hk).trans (le_max_right _ _)
  have key := walk_aux hl hμ hC n le_rfl 0 (by linarith)
  simp only [mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] at key
  have h2 : lap μ l ^ n ≤ ENNReal.ofReal (3 / 2) + ENNReal.ofReal (3 / 2) * W * ENNReal.ofReal (1 / 3) := by
    refine key.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) (mul_le_mul_right h _))
    rw [← hla]; exact Real.exp_le_exp.2 (by nlinarith)
  rcases le_total (lap μ l ^ n) 1 with h1 | h1
  · exact h1.trans (by norm_num)
  have hWe : W = lap μ l ^ n := max_eq_right h1
  rw [← hWe] at h2 ⊢
  rw [← ENNReal.ofReal_toReal hWt, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  rw [← ENNReal.ofReal_toReal hWt, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end MoT.SGAP
