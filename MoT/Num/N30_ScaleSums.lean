import MoT.Num.N30_Renewal

/-!
# The sum over the scales at one point

Moments of the areas of balls `B(w,r)`, summed over the dyadic `r`: the Gaussian sum of the text (eq:gausssum). In the names `Y = log Im w`, `L = log |w|`, `P = log⁺ |w|`, `ℓ` is the
logarithm of the radius, `k = γ²` and `q = 2/k`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.N30

open MoT.S03A5

theorem tilt (q : ℝ) (V : ℝ≥0) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ex (q * x) * f x ∂gaussianReal 0 V = ex (q ^ 2 * V / 2) * ∫⁻ x, f x ∂gaussianReal (q * V) V := by
  rcases eq_or_ne V 0 with rfl | hV
  · simp [gaussianReal_zero_var, lintegral_dirac' _ hf, ex_zero, lintegral_dirac' _ (show Measurable fun x => ex (q * x) * f x from
      (by unfold ex; fun_prop : Measurable fun x : ℝ => ex (q * x)).mul hf)]
  have hm : Measurable fun x : ℝ => ex (q * x) * f x := (by unfold ex; fun_prop : Measurable fun x : ℝ => ex (q * x)).mul hf
  rw [gaussianReal_of_var_ne_zero _ hV, gaussianReal_of_var_ne_zero _ hV, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hm,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf, ← lintegral_const_mul _ ((measurable_gaussianPDF _ _).mul hf)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  unfold gaussianPDF ex gaussianPDFReal
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  have hV' : (V : ℝ) ≠ 0 := by exact_mod_cast hV
  rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  congr 2
  field_simp; ring

/-- `E G(e^{A + X})`, `X` of variance `V`. -/
def Gam (A : ℝ) (V : ℝ≥0) : ℝ≥0∞ := ∫⁻ x, G (ex (A + x)) ∂gaussianReal 0 V

theorem meas_rh (κ a : ℝ) : Measurable fun x => ENNReal.ofReal (rh κ (a + x)) :=
  ((rh_cont κ).comp (continuous_const.add continuous_id)).measurable.ennreal_ofReal

/-- The moment of order `s`. -/
theorem Gam_mom {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (A : ℝ) (V : ℝ≥0) : Gam A V ≤ ex (s * A + s ^ 2 * V / 2) := by
  have h : ∀ z, G (ex z) ≤ ex (s * z) := fun z => by
    rcases le_total 0 z with hz | hz
    · exact (G_le_one _).trans (by rw [← ex_zero]; exact ex_mono (by positivity))
    · exact (G_le _).trans (ex_mono (by nlinarith))
  calc Gam A V ≤ ∫⁻ x, ex (s * A) * (ex (s * x) * 1) ∂gaussianReal 0 V := lintegral_mono fun x => by
        rw [mul_one, ← ex_add, ← mul_add]; exact h _
    _ = ex (s * A) * (ex (s ^ 2 * V / 2) * 1) := by
        rw [lintegral_const_mul _ (by unfold ex; fun_prop), tilt s V measurable_const]; simp
    _ = _ := by rw [mul_one, ← ex_add]

/-- The sharp order `q`: a factor which is large only near one point. -/
theorem Gam_tilt {q κ : ℝ} (hκ : κ ≤ q) (hκ1 : κ ≤ 1 - q) (A : ℝ) (V : ℝ≥0) :
    Gam A V ≤ ex (q * A + q ^ 2 * V / 2) * ∫⁻ x, ENNReal.ofReal (rh κ (A + q * V + V / 2 + x)) ∂gaussianReal (-(V / 2)) V := by
  have h : ∀ z, G (ex z) ≤ ex (q * z) * ENNReal.ofReal (rh κ z) := fun z => by
    rw [show ex (q * z) * ENNReal.ofReal (rh κ z) = ex (q * z + -(κ * |z|)) from (ex_add _ _).symm]
    rcases le_total 0 z with hz | hz
    · refine (G_le_one _).trans ?_
      rw [← ex_zero, abs_of_nonneg hz]; exact ex_mono (by nlinarith)
    · refine (G_le _).trans (ex_mono ?_)
      rw [abs_of_nonpos hz]; nlinarith
  have e : gaussianReal (q * V) V = (gaussianReal (-(V / 2)) V).map ((q * V + V / 2) + ·) := by
    rw [gaussianReal_map_const_add]; congr 1; ring
  have hm : Measurable fun x : ℝ => ex (q * x) * ENNReal.ofReal (rh κ (A + x)) :=
    (by unfold ex; fun_prop : Measurable fun x : ℝ => ex (q * x)).mul (meas_rh κ A)
  calc Gam A V ≤ ∫⁻ x, ex (q * A) * (ex (q * x) * ENNReal.ofReal (rh κ (A + x))) ∂gaussianReal 0 V := lintegral_mono fun x => by
        rw [← mul_assoc, ← ex_add, ← mul_add]; exact h _
    _ = ex (q * A) * (ex (q ^ 2 * V / 2) * ∫⁻ x, ENNReal.ofReal (rh κ (A + x)) ∂gaussianReal (q * V) V) := by
        rw [lintegral_const_mul _ hm, tilt q V (meas_rh κ A)]
    _ = _ := by
        rw [← mul_assoc, ← ex_add, e, lintegral_map (meas_rh κ A) (measurable_const_add _)]
        simp only [add_assoc]

/-! ## Sums over the scales -/

/-- The logarithm of the radius `2 · 2^n`. -/
def ell (n : ℤ) : ℝ := (n + 1) * Real.log 2

/-- A sum over the scales below a bound. -/
theorem sum_below (f : ℤ → ℝ≥0∞) (N : ℤ) : ∑' n, (Iic N).indicator f n = ∑' j : ℕ, f (N - j) := by
  have hinj : Function.Injective fun j : ℕ => N - (j : ℤ) := fun a b h => by simpa using h
  rw [← hinj.tsum_eq (f := (Iic N).indicator f)]
  · refine tsum_congr fun j => indicator_of_mem (show N - (j : ℤ) ∈ Iic N by simp) _
  · intro n hn
    have hn' : n ∈ Iic N := by by_contra h; exact hn (indicator_of_notMem h _)
    exact ⟨(N - n).toNat, by have := mem_Iic.1 hn'; simp only; omega⟩

theorem below_iff (t : ℝ) (n : ℤ) : ell n ≤ t ↔ n ∈ Iic (⌊t / Real.log 2⌋ - 1) := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [mem_Iic, le_sub_iff_add_le, Int.le_floor, le_div_iff₀ h2]
  push_cast; rfl

/-- Case B: the renewal sum. -/
theorem sum_ren {k κ : ℝ} (hk : 0 < k) (hκ : 0 < κ) : ∃ C : ℝ≥0, ∀ a t : ℝ,
    ∑' n : ℤ, {n | ell n ≤ t}.indicator (fun n => ∫⁻ x, ENNReal.ofReal (rh κ (a + x)) ∂gaussianReal (-((k * (t - ell n)).toNNReal / 2)) (k * (t - ell n)).toNNReal) n ≤ C := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨C, hC⟩ := renewal (δ := (k * Real.log 2).toNNReal) (Real.toNNReal_pos.2 (by positivity)) hκ
  refine ⟨C, fun a t => ?_⟩
  have e : {n | ell n ≤ t} = Iic (⌊t / Real.log 2⌋ - 1) := by ext n; exact below_iff t n
  rw [e, sum_below]
  set N := ⌊t / Real.log 2⌋ - 1 with hN
  have hNt : ell N ≤ t := (below_iff t N).2 self_mem_Iic
  refine le_trans (le_of_eq (tsum_congr fun j => ?_)) (hC a (k * (t - ell N)).toNNReal)
  have e2 : (k * (t - ell (N - j))).toNNReal = (k * (t - ell N)).toNNReal + j * (k * Real.log 2).toNNReal := by
    rw [← Real.toNNReal_natCast, ← Real.toNNReal_mul (Nat.cast_nonneg _), ← Real.toNNReal_add (mul_nonneg hk.le (by linarith)) (by positivity)]
    congr 1
    unfold ell; push_cast; ring
  rw [e2]

/-- Case A: a geometric sum. -/
theorem sum_geo (t : ℝ) : ∑' n : ℤ, {n | ell n ≤ t}.indicator (fun n => ex (ell n)) n ≤ 2 * ex t := by
  have e : {n | ell n ≤ t} = Iic (⌊t / Real.log 2⌋ - 1) := by ext n; exact below_iff t n
  rw [e, sum_below]
  set N := ⌊t / Real.log 2⌋ - 1 with hN
  have hNt : ell N ≤ t := (below_iff t N).2 self_mem_Iic
  have h : ∀ j : ℕ, ex (ell (N - j)) = ex (ell N) * (2⁻¹ : ℝ≥0∞) ^ j := fun j => by
    have e1 : ell (N - j) = ell N + -(j * Real.log 2) := by unfold ell; push_cast; ring
    rw [e1, ex_add]
    congr 1
    unfold ex
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow two_pos.le, ENNReal.inv_pow]
    simp
  simp only [h]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, mul_comm]
  exact mul_le_mul' le_rfl (ex_mono hNt)

/-- **Case B**, near the chord. -/
theorem sumB {k : ℝ} (hk2 : 2 < k) : ∃ Cr : ℝ≥0, ∀ τ C B Y L t : ℝ,
    ∑' n : ℤ, {n | ell n ≤ t}.indicator (fun n => ex (-2 * ell n) * ex (B + (1 - 2 / k) * (ell n - Y)) *
      Gam (τ + C + k / 2 * L + (2 + k / 2) * ell n) (k * (t - ell n)).toNNReal) n ≤
    ex (2 / k * (τ + C) + B + L + 2 / k * t - (1 - 2 / k) * Y) * Cr := by
  have hk : 0 < k := by linarith
  set q := 2 / k with hq
  have hkq : k * q = 2 := by rw [hq]; field_simp
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one hk]; exact hk2
  obtain ⟨Cr, hC⟩ := sum_ren hk (κ := min q (1 - q)) (lt_min hq0 (by linarith))
  refine ⟨Cr, fun τ C B Y L t => ?_⟩
  refine le_trans ?_ (mul_le_mul' (le_refl (ex (q * (τ + C) + B + L + q * t - (1 - q) * Y))) (hC (τ + C + k / 2 * L + (2 + k / 2) * t) t))
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  by_cases hn : n ∈ {n | ell n ≤ t}
  swap
  · rw [indicator_of_notMem hn]; exact zero_le
  rw [indicator_of_mem hn, indicator_of_mem hn]
  have hn : ell n ≤ t := hn
  have hV : ((k * (t - ell n)).toNNReal : ℝ) = k * (t - ell n) := Real.coe_toNNReal _ (mul_nonneg hk.le (by linarith))
  refine (mul_le_mul' le_rfl (Gam_tilt (q := q) (κ := min q (1 - q)) (min_le_left _ _) (min_le_right _ _) _ _)).trans_eq ?_
  rw [← mul_assoc, ← ex_add, ← ex_add, hV]
  congr 2
  · have e1 : q ^ 2 * (k * (t - ell n)) / 2 = q * (t - ell n) := by
      calc _ = q * (k * q) * (t - ell n) / 2 := by ring
        _ = _ := by rw [hkq]; ring
    have e2 : q * (τ + C + k / 2 * L + (2 + k / 2) * ell n) = q * (τ + C) + (k * q) / 2 * L + (2 * q + (k * q) / 2) * ell n := by ring
    rw [e1, e2, hkq]; ring
  · have e3 : τ + C + k / 2 * L + (2 + k / 2) * ell n + q * (k * (t - ell n)) + k * (t - ell n) / 2 = τ + C + k / 2 * L + (2 + k / 2) * t := by
      calc _ = τ + C + k / 2 * L + (2 + k / 2) * ell n + (k * q) * (t - ell n) + k * (t - ell n) / 2 := by ring
        _ = _ := by rw [hkq]; ring
    rw [e3]

/-- **Case A**, near the line. -/
theorem sumA {k s : ℝ} (hk : 0 < k) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {c₃ : ℝ} (hc : 0 ≤ c₃) (τ C B Y L t : ℝ) (hYt : Y ≤ t) :
    ∑' n : ℤ, {n | ell n ≤ Y ∧ Y ≤ ell n + c₃}.indicator (fun n => ex (-2 * ell n) * ex B *
      Gam (τ + C + k / 2 * L + (2 + k / 2) * ell n) (k * (t - ell n)).toNNReal) n ≤
    2 * ex (s * (τ + C) + B + s * k / 2 * L + s ^ 2 * k / 2 * t + (s * (2 + k / 2) - k * s ^ 2 / 2 - 2) * Y + |s * (2 + k / 2) - k * s ^ 2 / 2 - 2| * c₃ + c₃) := by
  set m := s * (2 + k / 2) - k * s ^ 2 / 2 - 2 with hm
  set E := s * (τ + C) + B + s * k / 2 * L + s ^ 2 * k / 2 * t + m * Y + |m| * c₃ + c₃ with hE
  have h1 := mul_le_mul' (le_refl (ex (E - Y))) (sum_geo Y)
  have h2 : ex (E - Y) * (2 * ex Y) = 2 * ex E := by
    rw [mul_left_comm, ← ex_add, sub_add_cancel]
  rw [h2] at h1
  refine le_trans ?_ h1
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  by_cases hn : n ∈ {n | ell n ≤ Y ∧ Y ≤ ell n + c₃}
  swap
  · rw [indicator_of_notMem hn]; exact zero_le
  rw [indicator_of_mem hn, indicator_of_mem (show n ∈ {n | ell n ≤ Y} from hn.1)]
  obtain ⟨n1, n2⟩ := hn
  have hV : ((k * (t - ell n)).toNNReal : ℝ) = k * (t - ell n) := Real.coe_toNNReal _ (mul_nonneg hk.le (by linarith))
  refine (mul_le_mul' le_rfl (Gam_mom hs0 hs1 _ _)).trans ?_
  rw [← ex_add, ← ex_add, ← ex_add, hV]
  refine ex_mono ?_
  have h3 : m * (ell n - Y) ≤ |m| * c₃ := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _))
  have h4 : -2 * ell n + B + (s * (τ + C + k / 2 * L + (2 + k / 2) * ell n) + s ^ 2 * (k * (t - ell n)) / 2) =
      s * (τ + C) + B + s * k / 2 * L + s ^ 2 * k / 2 * t + m * ell n := by rw [hm]; ring
  rw [h4, hE]
  linarith

end MoT.N30
