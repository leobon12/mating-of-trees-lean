import MoT.Pf.S27_F1e

/-!
# 27.F2, part C: three facts on the law of the stable process at fixed times

`X_1 > 0` with positive probability, the scaling of `X_u`, and the exponential bound of the lower tail. They are used in part D: for fixed
`t > 0`, almost surely for every `a < t` there is `s ∈ [a,t)` with `X_s < X_t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S27F2

open MoT.Lev MoT.Pf.S27_F1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- `X_1` is positive with positive probability. -/
lemma pos_one (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) : P {ω | 0 < X 1 ω} ≠ 0 := by
  intro h0
  have hle : ∀ᵐ ω ∂P, X 1 ω ≤ 0 := by
    rw [ae_iff]; simpa only [not_le] using h0
  have hi := fun l hl => integrable_laplace hX 1 l hl
  have hlap := fun l hl => hX.laplace 1 l hl
  simp only [one_mul, NNReal.coe_one] at hlap
  -- `-l X_1 ≤ e^{-l X_1} - 1`
  have hint : Integrable (X 1) P := by
    refine (hi 1 zero_le_one).mono' (hX.meas 1).aestronglyMeasurable (hle.mono fun ω h => ?_)
    rw [Real.norm_eq_abs, abs_of_nonpos h]
    have := Real.add_one_le_exp (-1 * X 1 ω)
    linarith
  have hb : ∀ l : ℝ, 0 < l → ∫ ω, -X 1 ω ∂P ≤ (Real.exp (l ^ p) - 1) / l := by
    intro l hl
    rw [le_div_iff₀ hl, mul_comm, ← integral_const_mul]
    have h1 : ∫ ω, l * -X 1 ω ∂P ≤ ∫ ω, (Real.exp (-l * X 1 ω) - 1) ∂P := by
      refine integral_mono (hint.neg.const_mul l) ((hi l hl.le).sub (integrable_const 1)) fun ω => ?_
      have := Real.add_one_le_exp (-l * X 1 ω)
      dsimp only
      linarith
    rw [integral_sub (hi l hl.le) (integrable_const 1), hlap l hl.le] at h1
    simpa using h1
  have hlim : Tendsto (fun l : ℝ => (Real.exp (l ^ p) - 1) / l) (𝓝[>] 0) (𝓝 0) := by
    have hu : Tendsto (fun l : ℝ => 2 * l ^ (p - 1)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun l : ℝ => l ^ (p - 1)) (𝓝 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const (0 : ℝ) (p - 1) (.inr (by linarith [hp.1]))).tendsto
        rwa [Real.zero_rpow (by linarith [hp.1])] at this
      simpa using (h1.mono_left nhdsWithin_le_nhds).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with l hl
      have hl' : (0 : ℝ) < l := hl
      exact div_nonneg (by linarith [Real.add_one_le_exp (l ^ p), Real.rpow_nonneg hl'.le p]) hl'.le
    · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with l hl hl1
      have hl' : (0 : ℝ) < l := hl
      have h2 : l ^ p ≤ 1 := Real.rpow_le_one hl'.le hl1.2.le (by linarith [hp.1])
      have h3 : Real.exp (l ^ p) - 1 ≤ 2 * l ^ p := by
        have h4 := Real.abs_exp_sub_one_le (x := l ^ p) (by rwa [abs_of_nonneg (Real.rpow_nonneg hl'.le p)])
        rw [abs_of_nonneg (Real.rpow_nonneg hl'.le p)] at h4
        exact (le_abs_self _).trans h4
      rw [div_le_iff₀ hl', mul_assoc, ← Real.rpow_add_one hl'.ne', sub_add_cancel]
      exact h3
  have hzero : ∫ ω, -X 1 ω ∂P ≤ 0 := ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with l hl using hb l hl)
  have hae : (fun ω => -X 1 ω) =ᵐ[P] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae (hle.mono fun ω h => by simpa using h) hint.neg).1 (le_antisymm hzero ?_)
    exact integral_nonneg_of_ae (hle.mono fun ω h => by simpa using h)
  have h1 := hlap 1 zero_le_one
  rw [integral_congr_ae (g := fun _ => (1 : ℝ)) (hae.mono fun ω h => by
    have h' : X 1 ω = 0 := by simpa using h
    simp [h'])] at h1
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, Real.one_rpow] at h1
  exact absurd h1 (Real.one_lt_exp_iff.2 one_pos).ne

/-- Scaling, from the Laplace transform. -/
lemma scaling (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {u : ℝ≥0} (hu : 0 < u) :
    IdentDistrib (X u) (fun ω => (u : ℝ) ^ (1 / p) * X 1 ω) P P := by
  have hu' : (0 : ℝ) < u := hu
  have hr : 0 ≤ (u : ℝ) ^ (1 / p) := Real.rpow_nonneg hu'.le _
  have hp0 : p ≠ 0 := by linarith [hp.1]
  have hform : ∀ l : ℝ, (fun ω => Real.exp (-l * ((u : ℝ) ^ (1 / p) * X 1 ω))) = fun ω => Real.exp (-(l * (u : ℝ) ^ (1 / p)) * X 1 ω) :=
    fun l => funext fun ω => by ring_nf
  refine identDistrib_of_laplace (hX.meas u) ((hX.meas 1).const_mul _) (integrable_laplace hX u) (fun l hl => ?_) fun l hl => ?_
  · rw [hform]
    exact integrable_laplace hX 1 _ (mul_nonneg hl hr)
  · rw [hX.laplace u l hl, hform, hX.laplace 1 _ (mul_nonneg hl hr), Real.mul_rpow hl hr, ← Real.rpow_mul hu'.le,
      one_div_mul_cancel hp0, Real.rpow_one]
    congr 1
    push_cast
    ring

/-- The lower tail, by exponential moments. -/
lemma lower_tail (hX : IsPosStable p 1 X P) (u : ℝ≥0) {l : ℝ} (hl : 0 ≤ l) (x : ℝ) :
    P {ω | X u ω ≤ -x} ≤ ENNReal.ofReal (Real.exp (u * l ^ p - l * x)) := by
  have h1 := measure_le_le_exp_mul_mgf (μ := P) (X := X u) (-x) (t := -l) (by linarith) (integrable_laplace hX u l hl)
  rw [mgf, hX.laplace u l hl, ← Real.exp_add] at h1
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (h1.trans_eq ?_)
  congr 1
  ring

end MoT.S27F2
