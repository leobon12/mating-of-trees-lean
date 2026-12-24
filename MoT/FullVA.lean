import Mathlib
import QuantumZipper.Proofs.Probability.BMExistence

/-!
# Càdlàg paths on the line, read at rational times

`good`: the Borel set of the rational values of càdlàg paths, by counting oscillations. `reg x`: always càdlàg, a measurable function of the values
of `x`, and equal to `x` if `x` is càdlàg.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace MoT.Full

/-! ## Counting oscillations -/

section Osc
variable {α : Type} [LinearOrder α] {x : α → ℝ} {ε : ℝ}

/-- There are `k` successive pairs of times in `[a,b]` with increments larger than `ε`. -/
def Osc (x : α → ℝ) (ε : ℝ) : ℕ → α → α → Prop
  | 0, _, _ => True
  | k + 1, a, b => ∃ p q, a ≤ p ∧ p < q ∧ q ≤ b ∧ ε < |x q - x p| ∧ Osc x ε k q b

theorem Osc.left {k : ℕ} {a a' b : α} (h : Osc x ε k a b) (ha : a' ≤ a) : Osc x ε k a' b := by
  cases k with
  | zero => trivial
  | succ k => obtain ⟨p, q, h1, h2⟩ := h; exact ⟨p, q, ha.trans h1, h2⟩

theorem Osc.right {k : ℕ} : ∀ {a b b' : α}, Osc x ε k a b → b ≤ b' → Osc x ε k a b' := by
  induction k with
  | zero => intros; trivial
  | succ k ih =>
    rintro a b b' ⟨p, q, h1, h2, h3, h4, h5⟩ hb
    exact ⟨p, q, h1, h2, h3.trans hb, h4, ih h5 hb⟩

theorem Osc.pred {k : ℕ} : ∀ {a b : α}, Osc x ε (k + 1) a b → Osc x ε k a b := by
  induction k with
  | zero => intros; trivial
  | succ k ih =>
    rintro a b ⟨p, q, h1, h2, h3, h4, h5⟩
    exact ⟨p, q, h1, h2, h3, h4, ih h5⟩

theorem Osc.le {k l : ℕ} {a b : α} (h : Osc x ε k a b) (hl : l ≤ k) : Osc x ε l a b := by
  induction hl with
  | refl => exact h
  | step _ ih => exact ih h.pred

/-- One more pair at the end. -/
theorem Osc.append {k : ℕ} : ∀ {a b p q c : α}, Osc x ε k a b → a ≤ b → b ≤ p → p < q → q ≤ c → ε < |x q - x p| → Osc x ε (k + 1) a c := by
  induction k with
  | zero => intro a b p q c _ hab hb hpq hc h; exact ⟨p, q, hab.trans hb, hpq, hc, h, trivial⟩
  | succ k ih =>
    rintro a b p q c ⟨p', q', h1, h2, h3, h4, h5⟩ _ hb hpq hc h
    exact ⟨p', q', h1, h2, h3.trans (hb.trans (hpq.le.trans hc)), h4, ih h5 h3 hb hpq hc h⟩

/-- Bounds on two adjacent intervals add up. -/
theorem osc_add {k l : ℕ} : ∀ {a b c : α}, ¬ Osc x ε k a b → ¬ Osc x ε l b c → ¬ Osc x ε (k + l) a c := by
  induction k with
  | zero => intro a b c h; exact absurd trivial h
  | succ k ih =>
    intro a b c h1 h2 h
    rw [show k + 1 + l = (k + l) + 1 by omega] at h
    obtain ⟨p, q, e1, e2, e3, e4, e5⟩ := h
    rcases le_total q b with hq | hq
    · exact ih (fun h => h1 ⟨p, q, e1, e2, hq, e4, h⟩) h2 e5
    · exact h2 ((e5.left hq).le (by omega))

end Osc

theorem Osc.real {x : ℝ → ℝ} {ε : ℝ} {k : ℕ} : ∀ {a b : ℚ}, Osc (fun q : ℚ => x q) ε k a b → Osc x ε k (a : ℝ) b := by
  induction k with
  | zero => intros; trivial
  | succ k ih =>
    rintro a b ⟨p, q, h1, h2, h3, h4, h5⟩
    exact ⟨p, q, Rat.cast_le.2 h1, Rat.cast_lt.2 h2, Rat.cast_le.2 h3, h4, ih h5⟩

/-! ## A càdlàg path has finitely many large oscillations -/

theorem near {f : ℝ → ℝ} {l t : ℝ} {s : Set ℝ} (h : Tendsto f (𝓝[s] t) (𝓝 l)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u ∈ s, |u - t| < δ → ∀ v ∈ s, |v - t| < δ → |f u - f v| ≤ ε := by
  obtain ⟨δ, h1, h2⟩ := Metric.tendsto_nhdsWithin_nhds.1 h (ε / 2) (half_pos hε)
  refine ⟨δ, h1, fun u hu hu' v hv hv' => ?_⟩
  have h3 := h2 hu hu'
  have h4 := h2 hv hv'
  have h5 := dist_triangle_right (f u) (f v) l
  rw [Real.dist_eq] at h5
  linarith

theorem osc_local {x : ℝ → ℝ} (hx : IsCadlag x) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    ∃ δ > 0, ∀ a b, t - δ < a → b < t + δ → ¬ Osc x ε 3 a b := by
  obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT t
  obtain ⟨δ₁, h1, h2⟩ := near hl hε
  have hr : Tendsto x (𝓝[>] t) (𝓝 (x t)) := (hx.isRightContinuous t).tendsto
  have hr' : Tendsto x (𝓝[≥] t) (𝓝 (x t)) := by
    rw [← Ioi_insert, nhdsWithin_insert]; exact tendsto_sup.2 ⟨tendsto_pure_nhds _ _, hr⟩
  obtain ⟨δ₂, h3, h4⟩ := near hr' hε
  refine ⟨min δ₁ δ₂, lt_min h1 h3, fun a b ha hb h => ?_⟩
  have g1 := min_le_left δ₁ δ₂
  have g2 := min_le_right δ₁ δ₂
  have right : ∀ {k : ℕ} {a}, t ≤ a → ¬ Osc x ε (k + 1) a b := by
    rintro k a ha ⟨p, q, e1, e2, e3, e4, -⟩
    refine not_le.2 e4 (h4 q (ha.trans (e1.trans e2.le)) ?_ p (ha.trans e1) ?_) <;> rw [abs_of_nonneg (by linarith)] <;> linarith
  obtain ⟨p, q, e1, e2, e3, e4, e5⟩ := h
  rcases lt_or_ge q t with hq | hq
  · refine not_le.2 e4 (h2 q hq ?_ p (e2.trans hq) ?_) <;> rw [abs_of_neg (by linarith)] <;> linarith
  · exact right hq e5

theorem osc_finite {x : ℝ → ℝ} (hx : IsCadlag x) {ε : ℝ} (hε : 0 < ε) (a b : ℝ) : ∃ k, ¬ Osc x ε k a b := by
  choose δ h1 h2 using osc_local hx hε
  obtain ⟨η, hη, h3⟩ := lebesgue_number_lemma_of_metric (s := Icc a b) (c := fun t => Ioo (t - δ t) (t + δ t)) isCompact_Icc (fun _ => isOpen_Ioo)
    fun t _ => mem_iUnion.2 ⟨t, by linarith [h1 t], by linarith [h1 t]⟩
  have step : ∀ c ∈ Icc a b, ¬ Osc x ε 3 c (c + η / 2) := fun c hc => by
    obtain ⟨t, ht⟩ := h3 c hc
    have m1 := ht (Metric.mem_ball_self hη)
    have m2 : c + η / 2 ∈ Ioo (t - δ t) (t + δ t) := ht (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos] <;> linarith)
    exact h2 t _ _ m1.1 m2.2
  have key : ∀ n : ℕ, ∃ k, ¬ Osc x ε k a (min b (a + n * (η / 2))) := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, ?_⟩
      rintro ⟨p, q, e1, e2, e3, -⟩
      have := e3.trans (min_le_right _ _)
      simp only [Nat.cast_zero, zero_mul, add_zero] at this
      exact absurd (e1.trans_lt e2) (not_lt.2 this)
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      by_cases hc : a + n * (η / 2) ≤ b
      · rw [min_eq_right hc] at hk
        have h0 : 0 ≤ (n : ℝ) * (η / 2) := by positivity
        refine ⟨k + 3, osc_add hk fun h => step _ ⟨by linarith, hc⟩ (h.right ((min_le_right _ _).trans (le_of_eq ?_)))⟩
        push_cast; ring
      · refine ⟨k, fun h => hk (h.right ?_)⟩
        rw [min_eq_left (not_le.1 hc).le]; exact min_le_left _ _
  obtain ⟨n, hn⟩ := exists_nat_ge ((b - a) / (η / 2))
  obtain ⟨k, hk⟩ := key n
  rw [div_le_iff₀ (half_pos hη)] at hn
  rw [min_eq_left (by linarith)] at hk
  exact ⟨k, hk⟩

/-! ## The Borel set -/

/-- The rational values of the càdlàg paths: finitely many oscillations in bounded intervals, and right continuity at rational times. -/
def good : Set (ℚ → ℝ) := {y | (∀ N m : ℕ, ∃ k, ¬ Osc y (1 / (m + 1)) k (-(N : ℚ)) N) ∧
  ∀ q : ℚ, Tendsto (fun n : ℕ => y (q + 1 / (n + 1))) atTop (𝓝 (y q))}

theorem measurableSet_osc (ε : ℝ) (k : ℕ) : ∀ a b : ℚ, MeasurableSet {y : ℚ → ℝ | Osc y ε k a b} := by
  induction k with
  | zero => intro a b; exact MeasurableSet.const _
  | succ k ih =>
    intro a b
    have e : {y : ℚ → ℝ | Osc y ε (k + 1) a b} = ⋃ p : ℚ, ⋃ q : ℚ, {y | a ≤ p ∧ p < q ∧ q ≤ b ∧ ε < |y q - y p| ∧ Osc y ε k q b} := by
      ext y; simp only [mem_iUnion]; rfl
    rw [e]
    refine .iUnion fun p => .iUnion fun q => (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter (.inter ?_ (ih q b))))
    exact measurableSet_lt measurable_const (((measurable_pi_apply q).sub (measurable_pi_apply p)).abs)

theorem measurableSet_good : MeasurableSet good := by
  have e : good = (⋂ N : ℕ, ⋂ m : ℕ, ⋃ k : ℕ, {y : ℚ → ℝ | Osc y (1 / (m + 1)) k (-(N : ℚ)) N}ᶜ) ∩
      ⋂ q : ℚ, {y | Tendsto (fun n : ℕ => y (q + 1 / (n + 1)) - y q) atTop (𝓝 0)} := by
    ext y
    simp only [good, mem_inter_iff, mem_iInter, mem_iUnion, mem_compl_iff, mem_ofPred_eq, tendsto_sub_nhds_zero_iff]
  rw [e]
  refine (MeasurableSet.iInter fun N => .iInter fun m => .iUnion fun k => (measurableSet_osc _ _ _ _).compl).inter (.iInter fun q => ?_)
  exact measurableSet_tendsto (𝓝 0) fun n => (measurable_pi_apply (q + 1 / ((n : ℚ) + 1))).sub (measurable_pi_apply q)

theorem good_of_cadlag {x : ℝ → ℝ} (hx : IsCadlag x) : (fun q : ℚ => x q) ∈ good := by
  refine ⟨fun N m => ?_, fun q => ?_⟩
  · obtain ⟨k, hk⟩ := osc_finite hx (ε := 1 / (m + 1)) (by positivity) (((-(N : ℚ) : ℚ)) : ℝ) ((N : ℚ) : ℝ)
    exact ⟨k, fun h => hk h.real⟩
  · have hr : Tendsto x (𝓝[>] (q : ℝ)) (𝓝 (x q)) := (hx.isRightContinuous q).tendsto
    refine (hr.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩ : Tendsto (fun n : ℕ => ((q + 1 / (n + 1) : ℚ) : ℝ)) atTop _))
    · have := (tendsto_const_nhds (x := (q : ℝ))).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using this
    · have h0 : (0 : ℚ) < 1 / ((n : ℚ) + 1) := by positivity
      have h1 : q < q + 1 / ((n : ℚ) + 1) := lt_add_of_pos_right _ h0
      show (q : ℝ) < ((q + 1 / ((n : ℚ) + 1) : ℚ) : ℝ)
      exact_mod_cast h1

/-! ## The path from its rational values -/

theorem exists_max {p : ℕ → Prop} (h0 : p 0) {K : ℕ} (hK : ∀ k, p k → k < K) : ∃ k, p k ∧ ¬ p (k + 1) := by
  by_contra h
  push Not at h
  have : ∀ k, p k := fun k => Nat.rec h0 h k
  exact lt_irrefl _ (hK K (this K))

theorem flat_right {y : ℚ → ℝ} (hy : y ∈ good) (t : ℝ) (m : ℕ) : ∃ u : ℚ, t < u ∧ ∀ p q : ℚ, t < p → t < q → p < u → q < u →
    |y q - y p| ≤ 1 / (m + 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt |t|
  obtain ⟨h1, h2⟩ := abs_lt.1 hN
  obtain ⟨K, hK⟩ := hy.1 N m
  have hN' : ∀ {u : ℚ}, t < u → -(N : ℚ) ≤ u := fun {u} h => by
    have : (((-(N : ℚ)) : ℚ) : ℝ) < (u : ℝ) := by push_cast; exact h1.trans h
    exact (Rat.cast_lt.1 this).le
  obtain ⟨k, ⟨u, a1, a2⟩, hk⟩ := exists_max (p := fun k => ∃ u : ℚ, t < u ∧ Osc y (1 / (m + 1)) k u N) (K := K)
    ⟨N, by exact_mod_cast h2, trivial⟩ fun k ⟨u, a1, a2⟩ => by
      by_contra h; exact hK ((a2.left (hN' a1)).le (not_lt.1 h))
  obtain ⟨v, b1, b2⟩ := exists_rat_btwn (lt_min a1 h2)
  have bu : v ≤ u := by exact_mod_cast (b2.le.trans (min_le_left _ _))
  have bN : v ≤ N := by exact_mod_cast (b2.le.trans (min_le_right _ _))
  have key : ∀ p q : ℚ, t < p → p < q → q < v → |y q - y p| ≤ 1 / (m + 1) := fun p q hp hpq hq => by
    by_contra h
    exact hk ⟨p, hp, p, q, le_rfl, hpq, hq.le.trans bN, not_le.1 h, a2.left (hq.le.trans bu)⟩
  refine ⟨v, b1, fun p q hp hq hp' hq' => ?_⟩
  rcases lt_trichotomy p q with h | rfl | h
  · exact key p q hp h hq'
  · rw [sub_self, abs_zero]; positivity
  · rw [abs_sub_comm]; exact key q p hq h hp'

theorem flat_left {y : ℚ → ℝ} (hy : y ∈ good) (t : ℝ) (m : ℕ) : ∃ u : ℚ, u < t ∧ ∀ p q : ℚ, p < t → q < t → u < p → u < q →
    |y q - y p| ≤ 1 / (m + 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt |t|
  obtain ⟨h1, h2⟩ := abs_lt.1 hN
  obtain ⟨K, hK⟩ := hy.1 N m
  have hN' : ∀ {u : ℚ}, (u : ℝ) < t → u ≤ (N : ℚ) := fun {u} h => by
    have : (u : ℝ) < ((N : ℚ) : ℝ) := by push_cast; exact h.trans h2
    exact (Rat.cast_lt.1 this).le
  obtain ⟨k, ⟨u, a1, a0, a2⟩, hk⟩ := exists_max (p := fun k => ∃ u : ℚ, (u : ℝ) < t ∧ -(N : ℚ) ≤ u ∧ Osc y (1 / (m + 1)) k (-(N : ℚ)) u) (K := K)
    ⟨-(N : ℚ), by push_cast; exact h1, le_rfl, trivial⟩ fun k ⟨u, a1, _, a2⟩ => by
      by_contra h; exact hK ((a2.right (hN' a1)).le (not_lt.1 h))
  have key : ∀ p q : ℚ, u < p → p < q → (q : ℝ) < t → |y q - y p| ≤ 1 / (m + 1) := fun p q hp hpq hq => by
    by_contra h
    exact hk ⟨q, hq, a0.trans (hp.trans hpq).le, a2.append a0 hp.le hpq le_rfl (not_le.1 h)⟩
  refine ⟨u, a1, fun p q hp hq hp' hq' => ?_⟩
  rcases lt_trichotomy p q with h | rfl | h
  · exact key p q hp' h hq
  · rw [sub_self, abs_zero]; positivity
  · rw [abs_sub_comm]; exact key q p hq' h hp

/-- A rational time shortly after `t`. -/
def after (t : ℝ) (n : ℕ) : ℚ := (exists_rat_btwn (lt_add_of_pos_right t (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))).choose

theorem after_spec (t : ℝ) (n : ℕ) : t < after t n ∧ (after t n : ℝ) < t + 1 / (n + 1) :=
  (exists_rat_btwn (lt_add_of_pos_right t (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))).choose_spec

theorem tendsto_after (t : ℝ) : Tendsto (fun n => (after t n : ℝ)) atTop (𝓝[>] t) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (after_spec t n).1⟩
  have h := (tendsto_const_nhds (x := t)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => (after_spec t n).1.le) fun n => (after_spec t n).2.le

/-- The right continuous path with the given rational values. -/
def fromRat (y : ℚ → ℝ) (t : ℝ) : ℝ := limUnder atTop fun n => y (after t n)

theorem measurable_fromRat (t : ℝ) : Measurable fun y => fromRat y t :=
  (StronglyMeasurable.limUnder (l := atTop) (f := fun (n : ℕ) (y : ℚ → ℝ) => y (after t n)) fun _ => (measurable_pi_apply _).stronglyMeasurable).measurable

theorem fromRat_eq {x : ℝ → ℝ} (hx : IsCadlag x) : fromRat (fun q => x q) = x := funext fun t =>
  Tendsto.limUnder_eq (((hx.isRightContinuous t).tendsto : Tendsto x (𝓝[>] t) (𝓝 (x t))).comp (tendsto_after t))

theorem exists_small {ε : ℝ} (hε : 0 < ε) : ∃ m : ℕ, 1 / ((m : ℝ) + 1) ≤ ε := (exists_nat_one_div_lt hε).imp fun _ h => h.le

theorem fromRat_tendsto {y : ℚ → ℝ} (hy : y ∈ good) (t : ℝ) : Tendsto (fun n => y (after t n)) atTop (𝓝 (fromRat y t)) := by
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨m, hm⟩ := exists_small (half_pos hε)
  obtain ⟨u, h1, h2⟩ := flat_right hy t m
  have h3 := (tendsto_after t).eventually (Ioo_mem_nhdsGT h1)
  obtain ⟨n, hn⟩ := eventually_atTop.1 h3
  refine ⟨n, fun k hk => ?_⟩
  rw [Real.dist_eq]
  have := h2 (after t n) (after t k) (hn n le_rfl).1 (hn k hk).1 (by exact_mod_cast (hn n le_rfl).2) (by exact_mod_cast (hn k hk).2)
  linarith

/-- Values of the path are limits of nearby rational values. -/
theorem fromRat_close {y : ℚ → ℝ} (hy : y ∈ good) {I : Set ℝ} {c : ℝ} (hI : ∀ p q : ℚ, (p : ℝ) ∈ I → (q : ℝ) ∈ I → |y q - y p| ≤ c) {s t : ℝ}
    (hs : I ∈ 𝓝[>] s) (ht : I ∈ 𝓝[>] t) : |fromRat y t - fromRat y s| ≤ c := by
  refine le_of_tendsto ((fromRat_tendsto hy t).sub (fromRat_tendsto hy s)).abs ?_
  filter_upwards [(tendsto_after s).eventually hs, (tendsto_after t).eventually ht] with n h1 h2 using hI _ _ h1 h2

theorem fromRat_cadlag {y : ℚ → ℝ} (hy : y ∈ good) : IsCadlag (fromRat y) := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨m, hm⟩ := exists_small (half_pos hε)
    obtain ⟨u, h1, h2⟩ := flat_right hy t m
    filter_upwards [Ioo_mem_nhdsGT h1] with s hs
    rw [Real.dist_eq]
    have := fromRat_close hy (I := Ioo t u) (fun p q hp hq => h2 p q hp.1 hq.1 (by exact_mod_cast hp.2) (by exact_mod_cast hq.2)) (Ioo_mem_nhdsGT h1)
      (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hs.1 hs.2))
    linarith
  · refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
    obtain ⟨m, hm⟩ := exists_small (half_pos hε)
    obtain ⟨u, h1, h2⟩ := flat_left hy t m
    refine ⟨_, image_mem_map (Ioo_mem_nhdsLT h1), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨r, hr, rfl⟩
    rw [Real.dist_eq]
    have := fromRat_close hy (I := Ioo (u : ℝ) t) (fun p q hp hq => h2 p q hp.2 hq.2 (by exact_mod_cast hp.1) (by exact_mod_cast hq.1))
      (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hr.1 hr.2)) (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hs.1 hs.2))
    linarith

/-- **The càdlàg reading of a path**: the right continuous path with the rational values of `x`, or `0`. -/
def reg (x : ℝ → ℝ) : ℝ → ℝ := if (fun q : ℚ => x q) ∈ good then fromRat fun q => x q else 0

theorem reg_cadlag (x : ℝ → ℝ) : IsCadlag (reg x) := by
  unfold reg
  split_ifs with h
  · exact fromRat_cadlag h
  · exact continuous_const.isCadlag

theorem reg_eq {x : ℝ → ℝ} (hx : IsCadlag x) : reg x = x := by
  unfold reg; rw [ite_eq_left (good_of_cadlag hx), fromRat_eq hx]

theorem measurable_reg : Measurable reg := by
  have h : Measurable fun (x : ℝ → ℝ) (q : ℚ) => x q := measurable_pi_iff.2 fun q => measurable_pi_apply _
  exact Measurable.ite (h measurableSet_good) (measurable_pi_iff.2 fun t => (measurable_fromRat t).comp h) measurable_const

end MoT.Full
