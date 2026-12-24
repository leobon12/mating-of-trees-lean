import Mathlib

/-!
# Helpers for 22.C2: a variable `D ≥ 1` with `E[1/(1+sD)] = 1 - (s/(s+1))^β`

The moments of `G = 1/D` are `∏_{k<n} (k+β)/(k+1)` (those of the Beta law of parameters `β`, `1-β`), and these give
`P(D ≤ 1+ε)` of order `ε^{1-β}`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace MoT.Pf.S22_C2

/-- The moments `(β)_n / n!`. -/
noncomputable def mom (β : ℝ) (n : ℕ) : ℝ := ∏ k ∈ Finset.range n, ((k : ℝ) + β) / ((k : ℝ) + 1)

lemma mom_succ (β : ℝ) (n : ℕ) : mom β (n + 1) = mom β n * (((n : ℝ) + β) / ((n : ℝ) + 1)) :=
  Finset.prod_range_succ _ _

lemma mom_nonneg {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : 0 ≤ mom β n :=
  Finset.prod_nonneg fun k _ => by positivity

lemma mom_le_one {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) (n : ℕ) : mom β n ≤ 1 := by
  have h0 := hβ.1.le
  refine Finset.prod_le_one₀ (fun k _ => by positivity) fun k _ => ?_
  rw [div_le_one (by positivity)]
  linarith [hβ.2]

lemma mom_le {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) (n : ℕ) : mom β n ≤ ((n : ℝ) + 1) ^ (β - 1) := by
  induction n with
  | zero => simp [mom]
  | succ n ih =>
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set x : ℝ := 1 / ((n : ℝ) + 1) with hx
    have hx0 : 0 < x := by positivity
    have h1 : ((n : ℝ) + β) / ((n : ℝ) + 1) = 1 - (1 - β) * x := by rw [hx]; field_simp; ring
    have h2 : ((n : ℝ) + 1 + 1) ^ (β - 1) = ((n : ℝ) + 1) ^ (β - 1) * (1 + x) ^ (β - 1) := by
      rw [← Real.mul_rpow hn.le (by positivity)]
      congr 1; rw [hx]; field_simp
    have h3 : (1 + x) ^ (1 - β) ≤ 1 + (1 - β) * x :=
      rpow_one_add_le_one_add_mul_self (by linarith) (by linarith [hβ.2]) (by linarith [hβ.1])
    have h4 : 1 - (1 - β) * x ≤ (1 + x) ^ (β - 1) := by
      have hp : 0 < (1 + x) ^ (1 - β) := Real.rpow_pos_of_pos (by linarith) _
      rw [show β - 1 = -(1 - β) by ring, Real.rpow_neg (by linarith), ← one_div, le_div_iff₀ hp]
      rcases le_or_gt (1 - (1 - β) * x) 0 with h | h
      · exact (mul_nonpos_of_nonpos_of_nonneg h hp.le).trans zero_le_one
      · refine (mul_le_mul_of_nonneg_left h3 h.le).trans ?_
        nlinarith [sq_nonneg ((1 - β) * x)]
    rw [mom_succ, Nat.cast_succ, h2, h1]
    refine mul_le_mul ih h4 ?_ (by positivity)
    rw [← h1]
    have := hβ.1.le
    positivity

lemma le_mom {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) (n : ℕ) (hn : 1 ≤ n) : β * (n : ℝ) ^ (β - 1) ≤ mom β n := by
  induction n, hn using Nat.le_induction with
  | base => simp [mom]
  | succ n hn ih =>
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set x : ℝ := 1 / ((n : ℝ) + 1) with hx
    have hx0 : 0 < x := by positivity
    have hx1 : x < 1 := by rw [hx, div_lt_one hn1]; linarith
    have h1 : ((n : ℝ) + β) / ((n : ℝ) + 1) = 1 - (1 - β) * x := by rw [hx]; field_simp; ring
    have h3 : (1 - x) ^ (1 - β) ≤ 1 - (1 - β) * x := by
      have := rpow_one_add_le_one_add_mul_self (s := -x) (p := 1 - β) (by linarith) (by linarith [hβ.2])
        (by linarith [hβ.1])
      simpa [sub_eq_add_neg] using this
    have h2 : (n : ℝ) ^ (β - 1) * (1 - x) ^ (1 - β) = ((n : ℝ) + 1) ^ (β - 1) := by
      have e : 1 - x = (n : ℝ) / ((n : ℝ) + 1) := by rw [hx]; field_simp; ring
      rw [e, Real.div_rpow hn0.le hn1.le, ← mul_div_assoc, ← Real.rpow_add hn0,
        show β - 1 + (1 - β) = 0 by ring, Real.rpow_zero, one_div, ← Real.rpow_neg hn1.le, neg_sub]
    rw [mom_succ, Nat.cast_succ, h1, ← h2, ← mul_assoc]
    exact mul_le_mul ih h3 (Real.rpow_nonneg (by linarith) _) (mom_nonneg hβ.1.le _)

/-! ## The binomial series -/

lemma choose_neg_eq (β : ℝ) (n : ℕ) : Ring.choose (-β) n = (-1) ^ n * mom β n := by
  have key : ∀ n : ℕ, (n.factorial : ℝ) * Ring.choose (-β) n = (descPochhammer ℝ n).eval (-β) := fun n => by
    rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose, ← Polynomial.aeval_eq_smeval,
      ← descPochhammer_map (algebraMap ℤ ℝ), Polynomial.eval_map, Polynomial.aeval_def]
  have prod : ∀ n : ℕ, (descPochhammer ℝ n).eval (-β) = (-1) ^ n * mom β n * n.factorial := fun n => by
    induction n with
    | zero => simp [mom]
    | succ n ih =>
      rw [descPochhammer_succ_eval, ih, mom_succ, Nat.factorial_succ]
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
  have h := (key n).trans (prod n)
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  exact mul_left_cancel₀ this (h.trans (mul_comm _ _))

lemma hasSum_binom (β : ℝ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n => mom β n * (-z) ^ n) ((1 + z) ^ (-β)) := by
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -β)).hasSum (y := z)
    (by simpa [Metric.mem_eball, edist_dist, Real.dist_eq] using hz)
  simp only [zero_add, binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at h
  refine h.congr_fun fun n => ?_
  rw [choose_neg_eq, neg_pow]
  ring

/-- A bounded power series which vanishes on `(0,1)` has no coefficient. -/
lemma coeff_eq_zero {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1)
    (h : ∀ z : ℝ, 0 < z → z < 1 → HasSum (fun n => c n * z ^ n) 0) : ∀ n, c n = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have bound : ∀ t : ℝ, 0 < t → |c k| ≤ t := by
      intro t ht
      set z : ℝ := t / (1 + t) with hz
      have hz0 : 0 < z := by positivity
      have hz1 : z < 1 := by rw [hz, div_lt_one (by positivity)]; linarith
      have h0 : HasSum (fun n => c (n + k) * z ^ (n + k)) 0 := by
        have := (hasSum_nat_add_iff' k).2 (h z hz0 hz1)
        rwa [Finset.sum_eq_zero (fun i hi => by rw [ih i (Finset.mem_range.1 hi), zero_mul]), sub_zero] at this
      have h1 : HasSum (fun n => c (n + k) * z ^ n) 0 := by
        have := h0.mul_right (z ^ k)⁻¹
        rw [zero_mul] at this
        refine this.congr_fun fun n => ?_
        rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz0.ne'), mul_one]
      have h2 : HasSum (fun n => c (n + 1 + k) * z ^ (n + 1)) (-(c k)) := by
        have := (hasSum_nat_add_iff' 1).2 h1
        simpa using this
      have h3 : HasSum (fun n => z * z ^ n) (z * (1 - z)⁻¹) := (hasSum_geometric_of_lt_one hz0.le hz1).mul_left z
      have h4 : ‖-(c k)‖ ≤ z * (1 - z)⁻¹ := by
        rw [← h2.tsum_eq]
        refine tsum_of_norm_bounded h3 fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0, pow_succ']
        exact mul_le_of_le_one_left (by positivity) (hc _)
      have e : z * (1 - z)⁻¹ = t := by
        have : 1 - z = (1 + t)⁻¹ := by rw [hz]; field_simp; ring
        rw [this, inv_inv, hz]; field_simp
      rwa [norm_neg, Real.norm_eq_abs, e] at h4
    by_contra hk
    have hpos : 0 < |c k| := abs_pos.2 hk
    linarith [bound (|c k| / 2) (by positivity)]

/-! ## The moments of `G` -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {G : Ω → ℝ} {β : ℝ}

lemma integrable_pow (mG : Measurable G) (hG : ∀ ω, G ω ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    Integrable (fun ω => G ω ^ n) μ := by
  refine Integrable.of_bound (mG.pow_const n).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (hG ω).1]
  exact pow_le_one₀ (hG ω).1 (hG ω).2

lemma moments (hβ : β ∈ Ioo (0 : ℝ) 1) (mG : Measurable G) (hG : ∀ ω, G ω ∈ Icc (0 : ℝ) 1)
    (h : ∀ z : ℝ, 0 < z → z < 1 → ∫ ω, (1 + G ω * z)⁻¹ ∂μ = (1 + z) ^ (-β)) (n : ℕ) :
    ∫ ω, G ω ^ n ∂μ = mom β n := by
  have m0 : ∀ n, 0 ≤ ∫ ω, G ω ^ n ∂μ := fun n => integral_nonneg fun ω => pow_nonneg (hG ω).1 n
  have m1 : ∀ n, ∫ ω, G ω ^ n ∂μ ≤ 1 := fun n => by
    refine (integral_mono (integrable_pow mG hG n) (integrable_const (1 : ℝ))
      fun ω => pow_le_one₀ (hG ω).1 (hG ω).2).trans_eq (by simp)
  set c : ℕ → ℝ := fun n => (-1) ^ n * ((∫ ω, G ω ^ n ∂μ) - mom β n) with hc
  have hc1 : ∀ n, |c n| ≤ 1 := fun n => by
    simp only [hc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [abs_le]
    constructor <;> linarith [m0 n, m1 n, mom_nonneg hβ.1.le n, mom_le_one hβ n]
  have hs : ∀ z : ℝ, 0 < z → z < 1 → HasSum (fun n => c n * z ^ n) 0 := by
    intro z hz0 hz1
    have s1 : HasSum (fun n => ∫ ω, (-(G ω * z)) ^ n ∂μ) (∫ ω, (1 + G ω * z)⁻¹ ∂μ) := by
      refine hasSum_integral_of_dominated_convergence (fun n _ => z ^ n)
        (fun n => ((mG.mul_const z).neg.pow_const n).aestronglyMeasurable) (fun n => ae_of_all _ fun ω => ?_)
        (ae_of_all _ fun _ => summable_geometric_of_lt_one hz0.le hz1) (integrable_const _)
        (ae_of_all _ fun ω => ?_)
      · rw [Real.norm_eq_abs, abs_pow, abs_neg, abs_of_nonneg (mul_nonneg (hG ω).1 hz0.le)]
        exact pow_le_pow_left₀ (mul_nonneg (hG ω).1 hz0.le) (mul_le_of_le_one_left hz0.le (hG ω).2) n
      · have : ‖-(G ω * z)‖ < 1 := by
          rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG ω).1 hz0.le)]
          exact (mul_le_of_le_one_left hz0.le (hG ω).2).trans_lt hz1
        simpa [sub_neg_eq_add] using hasSum_geometric_of_norm_lt_one this
    have s2 := hasSum_binom β (z := z) (by rwa [abs_of_pos hz0])
    rw [h z hz0 hz1] at s1
    have := s1.sub s2
    rw [sub_self] at this
    refine this.congr_fun fun n => ?_
    have e : ∫ ω, (-(G ω * z)) ^ n ∂μ = (∫ ω, G ω ^ n ∂μ) * (-z) ^ n := by
      rw [← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun ω => by simp only; rw [← mul_pow, mul_neg])
    rw [e, neg_pow z]
    simp only [hc]
    ring
  have := coeff_eq_zero hc1 hs n
  simp only [hc, mul_eq_zero, pow_eq_zero_iff', neg_eq_zero, one_ne_zero, false_and, false_or] at this
  linarith

/-! ## The tail at `1` -/

lemma tail_le (hβ : β ∈ Ioo (0 : ℝ) 1) (mG : Measurable G) (hG : ∀ ω, G ω ∈ Icc (0 : ℝ) 1)
    (h : ∀ n, ∫ ω, G ω ^ n ∂μ = mom β n) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | 1 - δ ≤ G ω} ≤ 4 * δ ^ (1 - β) := by
  have h1β : 0 < 1 - β := by linarith [hβ.2]
  rcases le_or_gt δ (1 / 2) with hδ2 | hδ2
  swap
  · have : (1 / 2 : ℝ) ≤ δ ^ (1 - β) := by
      have a := Real.rpow_le_rpow (by norm_num) hδ2.le h1β.le
      have b := Real.rpow_le_rpow_of_exponent_ge (x := 1 / 2) (by norm_num) (by norm_num)
        (show 1 - β ≤ 1 by linarith [hβ.1])
      rw [Real.rpow_one] at b
      exact b.trans a
    exact measureReal_le_one.trans (by linarith)
  set n : ℕ := ⌊1 / δ⌋₊ with hn
  have hn1 : (n : ℝ) ≤ 1 / δ := Nat.floor_le (by positivity)
  have hn2 : 1 / δ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have ms : MeasurableSet {ω | 1 - δ ≤ G ω} := measurableSet_le measurable_const mG
  have a : (1 - δ) ^ n * μ.real {ω | 1 - δ ≤ G ω} ≤ mom β n := by
    rw [← h n, mul_comm, ← smul_eq_mul, ← integral_indicator_const _ ms]
    refine integral_mono ((integrable_const _).indicator ms) (integrable_pow mG hG n) fun ω => ?_
    by_cases hω : ω ∈ {ω | 1 - δ ≤ G ω}
    · rw [indicator_of_mem hω]
      exact pow_le_pow_left₀ (by linarith) hω n
    · rw [indicator_of_notMem hω]
      exact pow_nonneg (hG ω).1 n
  have b : mom β n ≤ δ ^ (1 - β) := by
    refine (mom_le hβ n).trans ?_
    have := Real.rpow_le_rpow_of_nonpos (z := β - 1) (by positivity) hn2.le (by linarith)
    refine this.trans_eq ?_
    rw [one_div, Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le, neg_sub]
  have c : (1 / 4 : ℝ) ≤ (1 - δ) ^ n := by
    have c1 : (1 / 4 : ℝ) ^ δ ≤ 1 - δ := by
      have e : (1 / 4 : ℝ) ^ δ = (1 + -(1 / 2 : ℝ)) ^ (2 * δ) := by
        rw [Real.rpow_mul (by norm_num), show (1 + -(1 / 2 : ℝ)) ^ (2 : ℝ) = 1 / 4 by
          rw [Real.rpow_two]; norm_num]
      rw [e]
      refine (rpow_one_add_le_one_add_mul_self (by norm_num) (by positivity) (by linarith)).trans_eq ?_
      ring
    have c2 : (1 / 4 : ℝ) ^ (1 : ℝ) ≤ (1 / 4 : ℝ) ^ (δ * n) := by
      refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
      rw [le_div_iff₀ hδ] at hn1
      linarith
    rw [Real.rpow_one] at c2
    refine c2.trans ?_
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) c1 n
  have d := (mul_le_mul_of_nonneg_right c measureReal_nonneg).trans (a.trans b)
  linarith

lemma le_tail (hβ : β ∈ Ioo (0 : ℝ) 1) (mG : Measurable G) (hG : ∀ ω, G ω ∈ Icc (0 : ℝ) 1)
    (h : ∀ n, ∫ ω, G ω ^ n ∂μ = mom β n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    β ^ 2 / 512 * δ ^ (1 - β) ≤ μ.real {ω | 1 - δ ≤ G ω} := by
  have h1β : 0 < 1 - β := by linarith [hβ.2]
  have hβ0 := hβ.1
  set K : ℝ := 128 / β with hK
  have hK1 : 1 ≤ K := by rw [hK, le_div_iff₀ hβ0]; linarith [hβ.2]
  have hK0 : 0 < K := by positivity
  set d : ℝ := δ / K with hd
  have hd0 : 0 < d := by positivity
  have hd1 : d ≤ 1 := by rw [hd, div_le_one hK0]; linarith
  have hKd : K * d = δ := by rw [hd]; field_simp
  set n : ℕ := ⌈1 / d⌉₊ with hn
  have hn1 : 1 / d ≤ (n : ℝ) := Nat.le_ceil _
  have hn2 : (n : ℝ) ≤ 2 / d := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 1 / d by positivity)).le
    refine this.trans ?_
    rw [show 2 / d = 1 / d + 1 / d by ring]
    have : 1 ≤ 1 / d := by rwa [le_div_iff₀ hd0, one_mul]
    linarith
  have hn0 : 1 ≤ n := Nat.one_le_ceil_iff.2 (by positivity)
  have hdn : 1 ≤ d * n := by rw [div_le_iff₀ hd0] at hn1; linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 < (2 : ℝ) ^ N * δ := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 / δ) (one_lt_two (α := ℝ))
    exact ⟨N, by rwa [div_lt_iff₀ hδ] at hN⟩
  set S : ℕ → Set Ω := fun k => {ω | 1 - 2 ^ (k + 1) * δ ≤ G ω} with hS
  have mS : ∀ k, MeasurableSet (S k) := fun k => measurableSet_le measurable_const mG
  have ms : MeasurableSet {ω | 1 - δ ≤ G ω} := measurableSet_le measurable_const mG
  set w : ℕ → ℝ := fun k => Real.exp (-(2 ^ k * K)) with hw
  have pw : ∀ ω, G ω ^ n ≤ {ω | 1 - δ ≤ G ω}.indicator (fun _ => (1 : ℝ)) ω
      + ∑ k ∈ Finset.range N, (S k).indicator (fun _ => w k) ω := by
    intro ω
    have hs0 : 0 ≤ ∑ k ∈ Finset.range N, (S k).indicator (fun _ => w k) ω :=
      Finset.sum_nonneg fun k _ => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
    by_cases hω : 1 - δ ≤ G ω
    · rw [indicator_of_mem (show ω ∈ {ω | 1 - δ ≤ G ω} from hω)]
      linarith [pow_le_one₀ (n := n) (hG ω).1 (hG ω).2]
    rw [indicator_of_notMem (show ω ∉ {ω | 1 - δ ≤ G ω} from hω), zero_add]
    have hgap : δ < 1 - G ω := by linarith [not_le.1 hω]
    have ex : ∃ k, 1 - G ω ≤ 2 ^ (k + 1) * δ := by
      refine ⟨N, ?_⟩
      have : (2 : ℝ) ^ N * δ ≤ 2 ^ (N + 1) * δ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two N.le_succ) hδ.le
      linarith [(hG ω).1]
    classical
    set k := Nat.find ex with hk
    have k1 : 1 - G ω ≤ 2 ^ (k + 1) * δ := Nat.find_spec ex
    have k2 : 2 ^ k * δ < 1 - G ω := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, pow_zero, one_mul]; exact hgap
      · have := Nat.find_min ex (show k - 1 < Nat.find ex by omega)
        rw [show k - 1 + 1 = k by omega] at this
        exact not_le.1 this
    have kN : k < N := by
      by_contra hc
      have : (2 : ℝ) ^ N * δ ≤ 2 ^ k * δ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (not_lt.1 hc)) hδ.le
      linarith [(hG ω).1]
    refine le_trans ?_ (Finset.single_le_sum
      (fun j _ => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _) (Finset.mem_range.2 kN))
    rw [indicator_of_mem (show ω ∈ S k by show 1 - 2 ^ (k + 1) * δ ≤ G ω; linarith)]
    have g1 : G ω ≤ Real.exp (-(2 ^ k * δ)) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      linarith
    refine (pow_le_pow_left₀ (hG ω).1 g1 n).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have : 2 ^ k * K ≤ (n : ℝ) * (2 ^ k * δ) := by
      rw [← hKd]
      have := mul_le_mul_of_nonneg_left hdn (show (0 : ℝ) ≤ 2 ^ k * K by positivity)
      linarith
    linarith
  have int : mom β n ≤ μ.real {ω | 1 - δ ≤ G ω} + ∑ k ∈ Finset.range N, μ.real (S k) * w k := by
    have i1 : Integrable ({ω | 1 - δ ≤ G ω}.indicator fun _ => (1 : ℝ)) μ := (integrable_const _).indicator ms
    have i2 : ∀ k ∈ Finset.range N, Integrable ((S k).indicator fun _ => w k) μ :=
      fun k _ => (integrable_const _).indicator (mS k)
    have i3 : Integrable (fun ω => ∑ k ∈ Finset.range N, (S k).indicator (fun _ => w k) ω) μ :=
      integrable_finsetSum _ i2
    have := integral_mono (integrable_pow mG hG n) (i1.add i3) pw
    rw [h n] at this
    refine this.trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add i1 i3, integral_finsetSum _ i2, integral_indicator_const _ ms]
    simp only [integral_indicator_const _ (mS _), smul_eq_mul, mul_one]
  -- the dyadic terms are small
  have term : ∀ k, μ.real (S k) * w k ≤ 16 / K * d ^ (1 - β) * (1 / 2) ^ k := by
    intro k
    have a := tail_le (μ := μ) hβ mG hG h (δ := 2 ^ (k + 1) * δ) (by positivity)
    have e : (2 : ℝ) ^ (k + 1) * δ = (2 ^ (k + 1) * K) * d := by rw [← hKd]; ring
    have b : ((2 : ℝ) ^ (k + 1) * δ) ^ (1 - β) ≤ (2 ^ (k + 1) * K) * d ^ (1 - β) := by
      rw [e, Real.mul_rpow (by positivity) hd0.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd0.le _)
      have : (1 : ℝ) ≤ 2 ^ (k + 1) * K := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hK1
      refine (Real.rpow_le_rpow_of_exponent_le this (show 1 - β ≤ 1 by linarith)).trans_eq (Real.rpow_one _)
    have c : w k ≤ 2 / (2 ^ k * K) ^ 2 := by
      have y0 : (0 : ℝ) < 2 ^ k * K := by positivity
      have := Real.pow_div_factorial_le_exp (2 ^ k * K) y0.le 2
      simp only [hw, Real.exp_neg]
      rw [show (2 : ℝ) / (2 ^ k * K) ^ 2 = ((2 ^ k * K) ^ 2 / (Nat.factorial 2 : ℕ))⁻¹ by
        rw [inv_div]; norm_num [Nat.factorial]]
      exact inv_anti₀ (by positivity) this
    have dn : 0 ≤ d ^ (1 - β) := Real.rpow_nonneg hd0.le _
    refine (mul_le_mul (a.trans (mul_le_mul_of_nonneg_left b (by norm_num))) c (Real.exp_pos _).le
      (by positivity)).trans_eq ?_
    rw [pow_succ, one_div, inv_pow]
    field_simp
    ring
  have sum : ∑ k ∈ Finset.range N, μ.real (S k) * w k ≤ β / 4 * d ^ (1 - β) := by
    refine (Finset.sum_le_sum fun k _ => term k).trans ?_
    rw [← Finset.mul_sum]
    have dn : 0 ≤ d ^ (1 - β) := Real.rpow_nonneg hd0.le _
    refine (mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (by positivity)).trans_eq ?_
    rw [hK]; field_simp; ring
  have low : β / 2 * d ^ (1 - β) ≤ mom β n := by
    refine le_trans ?_ (le_mom hβ n hn0)
    have a := Real.rpow_le_rpow_of_nonpos (z := β - 1) (x := (n : ℝ)) (by exact_mod_cast hn0) hn2 (by linarith)
    have b : (2 / d) ^ (β - 1) = (2 : ℝ) ^ (β - 1) * d ^ (1 - β) := by
      rw [Real.div_rpow (by norm_num) hd0.le, div_eq_mul_inv, ← Real.rpow_neg hd0.le, neg_sub]
    have c : (1 / 2 : ℝ) ≤ 2 ^ (β - 1) := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 2) one_le_two (show (-1 : ℝ) ≤ β - 1 by linarith)
      rwa [Real.rpow_neg_one, ← one_div] at this
    have dn : 0 ≤ d ^ (1 - β) := Real.rpow_nonneg hd0.le _
    have := (mul_le_mul_of_nonneg_right c dn).trans (b ▸ a)
    have := mul_le_mul_of_nonneg_left this hβ0.le
    linarith
  have fin : δ ^ (1 - β) / K ≤ d ^ (1 - β) := by
    rw [hd, Real.div_rpow hδ.le hK0.le]
    refine div_le_div_of_nonneg_left (Real.rpow_nonneg hδ.le _) (Real.rpow_pos_of_pos hK0 _) ?_
    exact (Real.rpow_le_rpow_of_exponent_le hK1 (show 1 - β ≤ 1 by linarith)).trans_eq (Real.rpow_one _)
  have e : β ^ 2 / 512 * δ ^ (1 - β) = β / 4 * (δ ^ (1 - β) / K) := by rw [hK]; field_simp; ring
  have := mul_le_mul_of_nonneg_left fin (show 0 ≤ β / 4 by positivity)
  rw [e]
  linarith

/-! ## The bound for `D` -/

theorem bounds (hβ : β ∈ Ioo (0 : ℝ) 1) {D : Ω → ℝ} (mD : Measurable D) (hD : ∀ ω, 1 ≤ D ω)
    (h : ∀ s : ℝ, 0 < s → ∫ ω, (1 + s * D ω)⁻¹ ∂μ = 1 - (s / (s + 1)) ^ β)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    β ^ 2 / 1024 * ε ^ (1 - β) ≤ μ.real {ω | D ω ≤ 1 + ε} ∧ μ.real {ω | D ω ≤ 1 + ε} ≤ 5 * ε ^ (1 - β) := by
  have h1β : 0 < 1 - β := by linarith [hβ.2]
  set G : Ω → ℝ := fun ω => (D ω)⁻¹ with hGd
  have mG : Measurable G := mD.inv
  have D0 : ∀ ω, 0 < D ω := fun ω => lt_of_lt_of_le one_pos (hD ω)
  have hG : ∀ ω, G ω ∈ Icc (0 : ℝ) 1 := fun ω =>
    ⟨(inv_pos.2 (D0 ω)).le, inv_le_one_of_one_le₀ (hD ω)⟩
  have hz : ∀ z : ℝ, 0 < z → z < 1 → ∫ ω, (1 + G ω * z)⁻¹ ∂μ = (1 + z) ^ (-β) := by
    intro z hz0 _
    have i : Integrable (fun ω => (1 + z⁻¹ * D ω)⁻¹) μ := by
      refine Integrable.of_bound ((mD.const_mul z⁻¹).const_add 1).inv.aestronglyMeasurable 1
        (ae_of_all _ fun ω => ?_)
      have : 1 ≤ 1 + z⁻¹ * D ω := by
        have := D0 ω
        have : 0 ≤ z⁻¹ * D ω := by positivity
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (zero_le_one.trans this))]
      exact inv_le_one_of_one_le₀ this
    have e : ∀ ω, (1 + G ω * z)⁻¹ = 1 - (1 + z⁻¹ * D ω)⁻¹ := fun ω => by
      have d0 := D0 ω
      have a : D ω + z ≠ 0 := by positivity
      have b : z + D ω ≠ 0 := by positivity
      simp only [hGd]
      field_simp
      ring
    rw [integral_congr_ae (ae_of_all _ e), integral_sub (integrable_const _) i, h z⁻¹ (inv_pos.2 hz0)]
    have e2 : z⁻¹ / (z⁻¹ + 1) = (1 + z)⁻¹ := by field_simp
    rw [e2, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    simp
  have hm := moments hβ mG hG hz
  set δ : ℝ := ε / (1 + ε) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : δ ≤ ε := by rw [hδ]; exact div_le_self hε.le (by linarith)
  have hεδ : ε / 2 ≤ δ := by
    rw [hδ]; exact div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)
  have es : {ω | D ω ≤ 1 + ε} = {ω | 1 - δ ≤ G ω} := by
    ext ω
    have e : 1 - δ = (1 + ε)⁻¹ := by rw [hδ]; field_simp; ring
    simp only [mem_ofPred_eq, e, hGd]
    exact (inv_le_inv₀ (by positivity) (D0 ω)).symm
  rw [es]
  constructor
  · refine le_trans ?_ (le_tail (μ := μ) hβ mG hG hm hδ0 (by linarith))
    have a : ε ^ (1 - β) / 2 ≤ δ ^ (1 - β) := by
      refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hεδ h1β.le)
      rw [Real.div_rpow hε.le zero_le_two]
      refine div_le_div_of_nonneg_left (Real.rpow_nonneg hε.le _) (Real.rpow_pos_of_pos two_pos _) ?_
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two (show 1 - β ≤ 1 by linarith [hβ.1])).trans_eq
        (Real.rpow_one _)
    have := mul_le_mul_of_nonneg_left a (show 0 ≤ β ^ 2 / 512 by positivity)
    linarith
  · refine (tail_le (μ := μ) hβ mG hG hm hδ0).trans ?_
    have := Real.rpow_le_rpow hδ0.le hδε h1β.le
    have := Real.rpow_nonneg hε.le (1 - β)
    linarith

end MoT.Pf.S22_C2
