import MoT.Num.N30_PlaneIntegral
import MoT.Num.N30_Covering

/-!
# The sum over the scales at one point, with the probabilities of the visits

`pt_sum`: at each point `w` the moments of the areas times the bounds of the one-point estimate, summed over the scales, are at most `λ^{-q}` times an integrable function of
`w`. Near the real line a moment of an order between `1/2` and `q` is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.N30

open MoT.S03A5

/-- The bound for the chord far away. -/
def PA (C δ : ℝ) (w : ℂ) : ℝ≥0∞ := ENNReal.ofReal (C * Real.exp (-(δ * (‖w‖ / 3) ^ 2)))

/-- The bound for the chord near `w`. -/
def PB (k C δ : ℝ) (w : ℂ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (C * (r / w.im) ^ (1 - 2 / k) * (w.im / ‖w‖) ^ (k / 2 - 1) * Real.exp (-(δ * ‖w‖ ^ 2)))

/-- The probability that the scale `n` at `w` is used. -/
def pw (k c₁ C₁ δ₁ C₂ δ₂ : ℝ) (n : ℤ) (w : ℂ) : ℝ≥0∞ :=
  (if c₁ * w.im < 201 * rn n then PA C₂ δ₂ w else 0) + if 130 * rn n ≤ c₁ * w.im then PB k C₁ δ₁ w (130 * rn n) else 0

/-- One term. -/
def term (k c₁ C₁ δ₁ C₂ δ₂ C τ : ℝ) (n : ℤ) (w : ℂ) : ℝ≥0∞ :=
  if 62 * rn n ≤ w.im then ex (-2 * ell n) * pw k c₁ C₁ δ₁ C₂ δ₂ n w *
    Gam (τ + C + k / 2 * Real.log ‖w‖ + (2 + k / 2) * ell n) (k * (-Real.log w.im + 4 * Real.posLog ‖w‖ - ell n)).toNNReal else 0

theorem exp_ell (n : ℤ) : Real.exp (ell n) = 2 * rn n := by
  have h2 : (0 : ℝ) < 2 := two_pos
  unfold ell rn
  rw [add_mul, one_mul, Real.exp_add, Real.exp_log h2, mul_comm (n : ℝ), ← Real.rpow_def_of_pos h2, Real.rpow_intCast, mul_comm]

theorem ell_eq (n : ℤ) : ell n = Real.log (2 * rn n) := by rw [← exp_ell, Real.log_exp]

theorem le_ex_log {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.exp (Real.log (x + 1)) := by rw [Real.exp_log (by linarith)]; linarith

theorem pt_sum {k c₁ C₁ δ₁ C₂ δ₂ : ℝ} (hk2 : 2 < k) (hk4 : k < 4) (hc0 : 0 < c₁) (hc1 : c₁ ≤ 1) (hC1 : 0 ≤ C₁) (hδ1 : 0 < δ₁) (hC2 : 0 ≤ C₂) (hδ2 : 0 < δ₂) (C : ℝ) :
    ∃ J : ℂ → ℝ≥0∞, ∫⁻ w in {w : ℂ | 0 < w.im}, J w < ⊤ ∧ ∀ τ : ℝ, 0 ≤ τ → ∀ w : ℂ, 0 < w.im →
      ∑' n, term k c₁ C₁ δ₁ C₂ δ₂ C τ n w ≤ ex (2 / k * τ) * J w := by
  have hk : 0 < k := by linarith
  set q := 2 / k with hq
  have hkq : k * q = 2 := by rw [hq]; field_simp
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one hk]; exact hk2
  have hq2 : 1 / 2 < q := by rw [hq, div_lt_div_iff₀ two_pos hk]; linarith
  set s := (1 / 2 + q) / 2 with hs
  have hs1 : 1 / 2 < s := by rw [hs]; linarith
  have hsq : s < q := by rw [hs]; linarith
  obtain ⟨Cr, hB⟩ := sumB hk2
  set c₃ := Real.log (201 / (2 * c₁)) with hc3
  have hc30 : 0 ≤ c₃ := Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  set m := s * (2 + k / 2) - k * s ^ 2 / 2 - 2 with hm
  set α := 1 - q with hα
  set β := k / 2 - 1 with hβ
  have hα0 : 0 < α := by rw [hα]; linarith
  set MA : ℝ := s * C + Real.log (C₂ + 1) + |m| * c₃ + c₃ with hMA
  set MB : ℝ := q * C + (Real.log (C₁ + 1) + α * Real.log 65) with hMB
  set JA : ℂ → ℝ≥0∞ := polyGauss (m - s ^ 2 * k / 2) (s * k / 2) (2 * s ^ 2 * k) (δ₂ / 9) with hJA
  set JB : ℂ → ℝ≥0∞ := polyGauss (β - 1) (1 - β) (4 * q) δ₁ with hJB
  have finA : ∫⁻ w in {w : ℂ | 0 < w.im}, JA w < ⊤ := by
    refine polyGauss_fin ?_ (by positivity) (by positivity) (by positivity)
    have h1 : 0 < k * (s - 1 / 2) * (q - s) := mul_pos (mul_pos hk (by linarith)) (by linarith)
    have h2 : m - s ^ 2 * k / 2 = -1 + k * (s - 1 / 2) * (q - s) := by
      calc _ = 2 * s + k * s / 2 - k * s ^ 2 - 2 := by rw [hm]; ring
        _ = -1 + (k * q) * s - k * s ^ 2 - (k * q) / 2 + k * s / 2 := by rw [hkq]; ring
        _ = _ := by ring
    linarith
  have finB : ∫⁻ w in {w : ℂ | 0 < w.im}, JB w < ⊤ := polyGauss_fin (by rw [hβ]; linarith) (by rw [hβ]; linarith) (by positivity) hδ1
  have hmJ : Measurable fun w : ℂ => 2 * ex MA * JA w := by
    refine Measurable.const_mul ?_ _
    rw [hJA]; unfold polyGauss ex
    exact (Real.measurable_exp.comp ((((measurable_const.mul (Real.measurable_log.comp Complex.measurable_im)).add
      (measurable_const.mul (Real.measurable_log.comp measurable_norm))).add (measurable_const.mul (Real.continuous_posLog.measurable.comp measurable_norm))).sub
        (measurable_const.mul (measurable_norm.pow_const 2)))).ennreal_ofReal
  refine ⟨fun w => 2 * ex MA * JA w + ex MB * Cr * JB w, ?_, fun τ hτ w hw => ?_⟩
  · rw [lintegral_add_left hmJ, lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) (ex_ne_top _)), lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ex_ne_top _) ENNReal.coe_ne_top)]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (ex_ne_top _).lt_top) finA,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top (ex_ne_top _).lt_top ENNReal.coe_lt_top) finB⟩
  have hR := (le_abs_self _).trans (Complex.abs_im_le_norm w)
  have hR0 : 0 < ‖w‖ := hw.trans_le hR
  set Y := Real.log w.im with hY
  set L := Real.log ‖w‖ with hL
  set P := Real.posLog ‖w‖ with hP
  set t := -Y + 4 * P with ht
  have hYL : Y ≤ L := Real.log_le_log hw hR
  have hLP : L ≤ P := by rw [hP, Real.posLog_def]; exact le_max_right _ _
  have hP0 : 0 ≤ P := Real.posLog_nonneg
  have hYt : Y ≤ t := by rw [ht]; linarith
  set BA : ℝ := Real.log (C₂ + 1) - δ₂ * (‖w‖ / 3) ^ 2 with hBA
  set BB : ℝ := Real.log (C₁ + 1) + α * Real.log 65 + β * (Y - L) - δ₁ * ‖w‖ ^ 2 with hBB
  set gm : ℤ → ℝ≥0∞ := fun n => Gam (τ + C + k / 2 * L + (2 + k / 2) * ell n) (k * (t - ell n)).toNNReal with hgm
  have key : ∀ n, term k c₁ C₁ δ₁ C₂ δ₂ C τ n w ≤ {n | ell n ≤ Y ∧ Y ≤ ell n + c₃}.indicator (fun n => ex (-2 * ell n) * ex BA * gm n) n +
      {n | ell n ≤ t}.indicator (fun n => ex (-2 * ell n) * ex (BB + (1 - 2 / k) * (ell n - Y)) * gm n) n := by
    intro n
    have hr := rn_pos n
    unfold term
    by_cases h62 : 62 * rn n ≤ w.im
    swap
    · rw [ite_eq_right h62]; exact zero_le
    rw [ite_eq_left h62]
    have hlY : ell n ≤ Y := by rw [ell_eq]; exact Real.log_le_log (by positivity) (by linarith)
    have eA : (if c₁ * w.im < 201 * rn n then PA C₂ δ₂ w else 0) ≤ {n | ell n ≤ Y ∧ Y ≤ ell n + c₃}.indicator (fun _ => ex BA) n := by
      by_cases h : c₁ * w.im < 201 * rn n
      · rw [ite_eq_left h, indicator_of_mem]
        · unfold PA ex
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hBA, sub_eq_add_neg, Real.exp_add]
          exact mul_le_mul_of_nonneg_right (le_ex_log hC2) (Real.exp_pos _).le
        · refine ⟨hlY, ?_⟩
          rw [ell_eq, hc3, ← Real.log_mul (by positivity) (by positivity)]
          refine Real.log_le_log hw ?_
          have e : 2 * rn n * (201 / (2 * c₁)) = 201 * rn n / c₁ := by field_simp
          rw [e, le_div_iff₀ hc0]; linarith
      · rw [ite_eq_right h]; exact zero_le
    have eB : (if 130 * rn n ≤ c₁ * w.im then PB k C₁ δ₁ w (130 * rn n) else 0) ≤ ex (BB + (1 - 2 / k) * (ell n - Y)) := by
      by_cases h : 130 * rn n ≤ c₁ * w.im
      swap
      · rw [ite_eq_right h]; exact zero_le
      rw [ite_eq_left h]
      unfold PB ex
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 : (130 * rn n / w.im) ^ (1 - 2 / k) = Real.exp (α * (Real.log 65 + ell n - Y)) := by
        rw [Real.rpow_def_of_pos (by positivity), show (130 : ℝ) * rn n / w.im = 65 * (2 * rn n) / w.im by ring, Real.log_div (by positivity) hw.ne',
          Real.log_mul (by norm_num) (by positivity), ← ell_eq, mul_comm]
      have e2 : (w.im / ‖w‖) ^ (k / 2 - 1) = Real.exp (β * (Y - L)) := by
        rw [Real.rpow_def_of_pos (by positivity), Real.log_div hw.ne' hR0.ne', mul_comm]
      rw [e1, e2]
      have e3 : BB + (1 - 2 / k) * (ell n - Y) = Real.log (C₁ + 1) + (α * (Real.log 65 + ell n - Y) + β * (Y - L) + -(δ₁ * ‖w‖ ^ 2)) := by
        rw [hBB, hα, hq]; ring
      rw [e3, Real.exp_add, Real.exp_add, Real.exp_add, ← mul_assoc, ← mul_assoc]
      gcongr
      exact le_ex_log hC1
    have hsum := mul_le_mul' (mul_le_mul' (le_refl (ex (-2 * ell n))) (add_le_add eA eB)) (le_refl (gm n))
    refine hsum.trans (le_of_eq ?_)
    rw [mul_add, add_mul, indicator_of_mem (show n ∈ {n | ell n ≤ t} from hlY.trans hYt)]
    congr 1
    by_cases h : n ∈ {n | ell n ≤ Y ∧ Y ≤ ell n + c₃}
    · rw [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h]; simp
  refine (ENNReal.tsum_le_tsum key).trans ?_
  rw [ENNReal.tsum_add, mul_add]
  refine add_le_add ?_ ?_
  · refine (sumA (s := s) hk (by linarith) (by linarith) hc30 τ C BA Y L t hYt).trans ?_
    rw [hJA]
    unfold polyGauss
    rw [mul_left_comm, mul_assoc, ← ex_add, ← ex_add]
    refine mul_le_mul' le_rfl (ex_mono ?_)
    have h1 : s * τ ≤ q * τ := mul_le_mul_of_nonneg_right hsq.le hτ
    rw [← hm, hMA, hBA, ht]
    have h2 : δ₂ * (‖w‖ / 3) ^ 2 = δ₂ / 9 * ‖w‖ ^ 2 := by ring
    rw [h2]
    linarith
  · refine (hB τ C BB Y L t).trans (le_of_eq ?_)
    rw [hJB]
    unfold polyGauss
    rw [mul_right_comm (ex MB), mul_comm _ (Cr : ℝ≥0∞), mul_comm _ (Cr : ℝ≥0∞), mul_left_comm, ← ex_add, ← ex_add]
    congr 2
    rw [hMB, hBB, ht, hα, ← hq]; ring

end MoT.N30
