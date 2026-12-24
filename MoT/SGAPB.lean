import Mathlib
import QuantumZipper.Proofs.Probability.BMExistence

/-!
# From scaling and upward jumps to the Laplace exponent, part B: two facts of calculus

* `exists_exponent`: a multiplicative function on `[0,∞)`, never `0`, finite somewhere and bounded on `[0,1]`, is `e^{ct}`.
* `exponent_pos`: if `E e^{-lY} = e^{c l^p}` for all `l ≥ 0`, `p > 1`, and `Y` is not zero almost surely, then `c > 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.SGAP

lemma additive_linear {d : ℝ≥0 → ℝ} (h : ∀ s t, d (s + t) = d s + d t) (h1 : d 1 = 0) {K : ℝ} (hK : ∀ t ≤ 1, |d t| ≤ K)
    (t : ℝ≥0) : d t = 0 := by
  have hn : ∀ (n : ℕ) (t : ℝ≥0), d (n * t) = n * d t := by
    intro n t
    induction n with
    | zero => have := h 0 0; simp only [add_zero] at this; simp; linarith
    | succ n ih => push_cast; rw [add_mul, one_mul, h, ih]; ring
  have hb : ∀ t, |d t| ≤ K := fun t => by
    have e : t = ((⌊t⌋₊ : ℕ) : ℝ≥0) * 1 + (t - ⌊t⌋₊) := by rw [mul_one, add_tsub_cancel_of_le (Nat.floor_le zero_le)]
    rw [e, h, hn, h1, mul_zero, zero_add]
    exact hK _ (tsub_le_iff_left.2 (Nat.lt_floor_add_one t).le)
  by_contra hne
  obtain ⟨n, hn'⟩ := exists_nat_gt (K / |d t|)
  have h2 := hb (n * t)
  rw [hn, abs_mul, Nat.abs_cast] at h2
  exact absurd h2 (not_le.2 ((div_lt_iff₀ (abs_pos.2 hne)).1 hn'))

theorem exists_exponent {g : ℝ≥0 → ℝ≥0∞} (hg : ∀ s t, g (s + t) = g s * g t) (h0 : ∀ t, g t ≠ 0) {t₀ : ℝ≥0} (ht₀ : 0 < t₀)
    (hf : g t₀ ≠ ⊤) (hb : ∀ t ≤ 1, g t ≤ 1 + g 1) :
    ∃ c : ℝ, ∀ t, g t = ENNReal.ofReal (Real.exp (c * t)) := by
  have hz : g 0 ≠ ⊤ := fun h => hf (by rw [← zero_add t₀, hg, h, ENNReal.top_mul (h0 _)])
  have hmul : ∀ n : ℕ, g (n * t₀) ≠ ⊤ := fun n => by
    induction n with
    | zero => simpa using hz
    | succ n ih => push_cast; rw [add_mul, one_mul, hg]; exact ENNReal.mul_ne_top ih hf
  have hfin : ∀ t, g t ≠ ⊤ := fun t ht => by
    obtain ⟨n, hn⟩ := exists_nat_ge (t / t₀)
    have h1 : t ≤ n * t₀ := (div_le_iff₀ ht₀).1 hn
    apply hmul n
    rw [← add_tsub_cancel_of_le h1, hg, ht, ENNReal.top_mul (h0 _)]
  have hpos : ∀ t, 0 < (g t).toReal := fun t => ENNReal.toReal_pos (h0 t) (hfin t)
  set k : ℝ≥0 → ℝ := fun t => Real.log (g t).toReal with hk
  have hadd : ∀ s t, k (s + t) = k s + k t := fun s t => by
    simp only [hk]; rw [hg, ENNReal.toReal_mul, Real.log_mul (hpos s).ne' (hpos t).ne']
  have hup : ∀ t ≤ 1, k t ≤ Real.log (1 + (g 1).toReal) := fun t ht => by
    refine Real.log_le_log (hpos t) ?_
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hfin 1⟩) (hb t ht)
    rwa [ENNReal.toReal_add ENNReal.one_ne_top (hfin 1), ENNReal.toReal_one] at this
  set B := Real.log (1 + (g 1).toReal) with hB
  have hB0 : 0 ≤ B := Real.log_nonneg (by linarith [(hpos 1).le])
  have key := additive_linear (d := fun t => k t - t * k 1) (fun s t => by simp only [hadd]; push_cast; ring) (by simp)
    (K := B + 2 * |k 1|) (fun t ht => by
      have h1 := hup t ht
      have h2 := hup (1 - t) tsub_le_self
      have h3 := hadd t (1 - t)
      rw [add_tsub_cancel_of_le ht] at h3
      have h4 : |(t : ℝ) * k 1| ≤ |k 1| := by
        rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg t)]
        exact mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast ht)
      have h5 := abs_le.1 h4
      have h6 := neg_abs_le (k 1)
      have h7 := le_abs_self (k 1)
      exact abs_le.2 ⟨by linarith, by linarith⟩)
  refine ⟨k 1, fun t => ?_⟩
  have h1 : Real.log (g t).toReal = k 1 * t := by have := key t; simp only [hk] at this ⊢; linarith
  rw [← h1, Real.exp_log (hpos t), ENNReal.ofReal_toReal (hfin t)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem exponent_pos {Y : Ω → ℝ} {c p : ℝ} (hp : 1 < p)
    (hL : ∀ l : ℝ, 0 ≤ l → ∫ ω, Real.exp (-l * Y ω) ∂P = Real.exp (c * l ^ p)) (hne : ¬ ∀ᵐ ω ∂P, Y ω = 0) : 0 < c := by
  by_contra hc
  rw [not_lt] at hc
  have hi : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω => Real.exp (-l * Y ω)) P := fun l hl => by
    by_contra h
    have h1 := hL l hl
    rw [integral_undef h] at h1
    exact (Real.exp_pos _).ne h1
  -- `Y ≥ 0`
  have h0 : ∀ᵐ ω ∂P, 0 ≤ Y ω := by
    have h1 : ∀ k : ℕ, ∀ᵐ ω ∂P, -(1 / ((k : ℝ) + 1)) < Y ω := fun k => by
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
      have h2 : ∀ n : ℕ, P.real {ω | Y ω ≤ -(1 / ((k : ℝ) + 1))} ≤ Real.exp (-(n * (1 / ((k : ℝ) + 1)))) := fun n => by
        have h3 := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => (Real.exp_pos (-(n : ℝ) * Y ω)).le)
          (hi n n.cast_nonneg) (Real.exp (n * (1 / ((k : ℝ) + 1))))
        rw [hL n n.cast_nonneg] at h3
        have h4 : Real.exp (c * (n : ℝ) ^ p) ≤ 1 :=
          Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg n.cast_nonneg _))
        have h5 : P.real {ω | Y ω ≤ -(1 / ((k : ℝ) + 1))} ≤
            P.real {ω | Real.exp (n * (1 / ((k : ℝ) + 1))) ≤ Real.exp (-(n : ℝ) * Y ω)} :=
          measureReal_mono fun ω hω => Real.exp_le_exp.2 (by
            have hω' : Y ω ≤ -(1 / ((k : ℝ) + 1)) := hω
            nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
        rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
        exact (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le).trans (h3.trans h4)
      have h6 : Tendsto (fun n : ℕ => Real.exp (-(n * (1 / ((k : ℝ) + 1))))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hk)
      have h7 : P.real {ω | Y ω ≤ -(1 / ((k : ℝ) + 1))} = 0 := le_antisymm (ge_of_tendsto' h6 h2) measureReal_nonneg
      rw [ae_iff]
      simpa only [not_lt] using (measureReal_eq_zero_iff).1 h7
    filter_upwards [ae_all_iff.2 h1] with ω h
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    linarith [h k]
  -- `c = 0`
  have hc0 : 0 ≤ c := by
    have h1 : ∀ l : ℝ, 0 < l → l ≤ 1 → 1 - Real.exp c ≤ -c * l ^ (p - 1) := fun l hl hl1 => by
      have h2 : ∫ ω, Real.exp (-l * Y ω) ∂P ≤ ∫ ω, ((1 - l) + l * Real.exp (-1 * Y ω)) ∂P := by
        refine integral_mono (hi l hl.le) ((integrable_const _).add ((hi 1 zero_le_one).const_mul _)) fun ω => ?_
        have := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-1 * Y ω)) (sub_nonneg.2 hl1) hl.le (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
        rwa [show l * (-1 * Y ω) = -l * Y ω by ring] at this
      rw [integral_add (integrable_const _) ((hi 1 zero_le_one).const_mul _), integral_const_mul, hL l hl.le, hL 1 zero_le_one] at h2
      simp only [integral_const, probReal_univ, one_smul, Real.one_rpow, mul_one] at h2
      have h3 := Real.add_one_le_exp (c * l ^ p)
      have h4 : l ^ p = l * l ^ (p - 1) := by rw [Real.rpow_sub_one hl.ne']; field_simp
      rw [h4] at h3 h2
      have h5 : l * (1 - Real.exp c) ≤ l * (-c * l ^ (p - 1)) := by linarith
      exact le_of_mul_le_mul_left h5 hl
    have h2 : Tendsto (fun l : ℝ => -c * l ^ (p - 1)) (𝓝[>] 0) (𝓝 0) := by
      have h3 := ((Real.continuousAt_rpow_const 0 (p - 1) (Or.inr (by linarith))).tendsto.const_mul (-c))
      rw [Real.zero_rpow (by linarith), mul_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h3 : 1 - Real.exp c ≤ 0 := by
      refine ge_of_tendsto h2 ?_
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with l hl using h1 l hl.1 hl.2
    exact Real.exp_le_exp.1 (by rw [Real.exp_zero]; linarith)
  have hcz : c = 0 := le_antisymm hc hc0
  -- `Y = 0`
  apply hne
  have h1 : ∫ ω, (1 - Real.exp (-1 * Y ω)) ∂P = 0 := by
    rw [integral_sub (integrable_const _) (hi 1 zero_le_one), hL 1 zero_le_one, hcz]; simp
  have h2 := (integral_eq_zero_iff_of_nonneg_ae (h0.mono fun ω hω => sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)))
    ((integrable_const _).sub (hi 1 zero_le_one))).1 h1
  filter_upwards [h2] with ω hω
  have h3 : Real.exp (-1 * Y ω) = 1 := (sub_eq_zero.1 hω).symm
  linarith [(Real.exp_eq_one_iff _).1 h3]

end MoT.SGAP
