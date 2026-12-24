import MoT.S03F3C

/-!
# 22.G8, part P: the modes of the lateral field on a band are bounded by `const · n^{-1/4}`, uniformly in the place of the band
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S22G8
open S03F3

/-- The path exceeds the level `b` somewhere on `[T-R, T+R]`. -/
def ovr (b T R : ℝ) : Set C(ℝ, ℝ) := {X | ∃ x ∈ Icc (T - R) (T + R), b < |X x|}

theorem measurableSet_over (b T R : ℝ) : MeasurableSet (ovr b T R) := by
  have h : IsClosed (ovr b T R)ᶜ := by
    have e : (ovr b T R)ᶜ = ⋂ x ∈ Icc (T - R) (T + R), {X : C(ℝ, ℝ) | |X x| ≤ b} := by ext X; simp [ovr]
    rw [e]
    exact isClosed_biInter fun x _ => isClosed_le (continuous_eval_const x).abs continuous_const
  exact h.measurableSet.of_compl

/-- `S03F3.mode_tail` with any level. -/
theorem mode_tail_level {v : ℝ} (hv : 0 ≤ v) {n : ℕ} (hn : 0 < n) (R : ℕ) (l : ℝ) :
    modeLaw v n (ovr (√v * Real.exp 1 * l / √n) 0 R) ≤ ENNReal.ofReal ((2 * n * R + 1) * (tailK * Real.exp (-l))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  unfold modeLaw
  rw [Measure.map_apply (measurable_modePath v n) (measurableSet_over _ _ _)]
  let T : ℤ → ℝ≥0 := fun k => (Real.exp (2 * ((k : ℝ) + 1))).toNNReal
  have hTc : ∀ k, ((T k : ℝ≥0) : ℝ) = Real.exp (2 * ((k : ℝ) + 1)) := fun k => Real.coe_toNNReal _ (Real.exp_pos _).le
  have hTs : ∀ k, √(T k : ℝ) = Real.exp ((k : ℝ) + 1) := fun k => by
    rw [hTc, show 2 * ((k : ℝ) + 1) = ((k : ℝ) + 1) + ((k : ℝ) + 1) by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  have hTp : ∀ k, 0 < T k := fun k => Real.toNNReal_pos.2 (Real.exp_pos _)
  have hsub : modePath v n ⁻¹' ovr (√v * Real.exp 1 * l / √n) 0 R ⊆
      ⋃ k ∈ Finset.Icc (-((n * R : ℕ) : ℤ)) ((n * R : ℕ) : ℤ), {w | ∃ t ≤ T k, l * √(T k) < |w t|} := by
    rintro w ⟨x, hx, hl⟩
    replace hx : |x| ≤ R := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    change √v * Real.exp 1 * l / √n < |√(v / n) * (Real.exp (-(n * x)) * w (Real.exp (2 * (n * x))).toNNReal)| at hl
    set s : ℝ := n * x with hsdef
    have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
    have h1 : Real.exp 1 * l < Real.exp (-s) * |w (Real.exp (2 * s)).toNNReal| := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sqrt_div hv, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hsn, mul_assoc] at hl
      exact lt_of_mul_lt_mul_left hl (Real.sqrt_nonneg v)
    have hk1 := Int.floor_le s
    have hk2 := (Int.lt_floor_add_one s).le
    have hs : |s| ≤ ((n * R : ℕ) : ℝ) := by
      rw [hsdef, abs_mul, abs_of_pos hn']; push_cast; gcongr
    rw [abs_le] at hs
    refine mem_iUnion₂.2 ⟨⌊s⌋, Finset.mem_Icc.2 ⟨Int.le_floor.2 (by push_cast at hs ⊢; exact hs.1),
      Int.floor_le_iff.2 (by push_cast at hs ⊢; linarith [hs.2])⟩, (Real.exp (2 * s)).toNNReal, ?_, ?_⟩
    · exact Real.toNNReal_le_toNNReal (Real.exp_le_exp.2 (by linarith))
    · rw [hTs]
      have h2 : Real.exp s * (Real.exp 1 * l) < |w (Real.exp (2 * s)).toNNReal| := by
        have := mul_lt_mul_of_pos_left h1 (Real.exp_pos s)
        rwa [← mul_assoc (Real.exp s) (Real.exp (-s)), ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
      rcases le_total l 0 with hl0 | hl0
      · rcases hl0.lt_or_eq with h3 | h3
        · exact (mul_neg_of_neg_of_pos h3 (Real.exp_pos _)).trans_le (abs_nonneg _)
        · rw [h3, zero_mul]; rwa [h3, mul_zero, mul_zero] at h2
      · refine lt_of_le_of_lt ?_ h2
        rw [← mul_assoc, ← Real.exp_add, mul_comm]
        gcongr
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun k _ => wiener_tail (hTp k) l).trans (le_of_eq ?_)
  rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, ENNReal.ofReal_mul (p := (2 * n * R + 1 : ℝ)) (by positivity)]
  congr 1
  rw [show ((n * R : ℕ) : ℤ) + 1 - -((n * R : ℕ) : ℤ) = ((2 * n * R + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast, ← ENNReal.ofReal_natCast]
  congr 1; push_cast; ring

/-- The place of the band does not matter. -/
theorem mode_over {v : ℝ} (hv : 0 ≤ v) {n : ℕ} (hn : 0 < n) (b T R : ℝ) : modeLaw v n (ovr b T R) = modeLaw v n (ovr b 0 R) := by
  have hm : Measurable fun X : C(ℝ, ℝ) => X.comp ⟨fun x => x + T, by fun_prop⟩ := (ContinuousMap.continuous_precomp _).measurable
  conv_rhs => rw [← mode_shift hv hn T, Measure.map_apply hm (measurableSet_over _ _ _)]
  congr 1; ext X
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨x - T, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
    show b < |X (x - T + T)|
    rwa [sub_add_cancel]
  · rintro ⟨x, hx, h⟩
    exact ⟨x + T, ⟨by linarith [hx.1], by linarith [hx.2]⟩, h⟩

/-- The bound of the `n`-th mode (frequency `n + 1`). -/
def bd (L : ℝ) (n : ℕ) : ℝ := √2 * Real.exp 1 * (L * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) / √((n + 1 : ℕ) : ℝ)

theorem bd_nonneg {L : ℝ} (hL : 0 ≤ L) (n : ℕ) : 0 ≤ bd L n := by unfold bd; positivity

theorem summable_bd (L : ℝ) : Summable fun n => bd L n / ((n : ℝ) + 1) := by
  have h : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(5 / 4) : ℝ) := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num))
  refine (h.mul_left (√2 * Real.exp 1 * L)).congr fun n => ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold bd
  push_cast
  have e : ((n : ℝ) + 1) ^ (-(5 / 4) : ℝ) = ((n : ℝ) + 1) ^ (1 / 4 : ℝ) / √((n : ℝ) + 1) / ((n : ℝ) + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn, ← Real.rpow_sub_one hn.ne']; congr 1; norm_num
  rw [e]; ring

/-- **Tightness of the modes on a band**: the bounds `A` do not depend on the place `T`. -/
theorem modes_tight (R : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℕ → ℝ, (∀ n, 0 ≤ A n) ∧ (Summable fun n => A n / ((n : ℝ) + 1)) ∧
    ∀ T : ℝ, Measure.infinitePi (fun n : ℕ => modeLaw 2 (n + 1)) (⋃ n, {a | a n ∈ ovr (A n) T R}) ≤ ENNReal.ofReal ε := by
  have hs : Summable fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ)) ^ 2 := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  set S := ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℝ)) ^ 2 with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun n => by positivity
  have hK := tailK_nonneg
  set K : ℝ := (2 * R + 1) * (tailK * (Nat.factorial 12)) with hKdef
  have hK0 : 0 ≤ K := by positivity
  set L : ℝ := max 1 (K * S / ε) with hL
  have hL1 : 1 ≤ L := le_max_left _ _
  refine ⟨bd L, bd_nonneg (by linarith), summable_bd L, fun T => (measure_iUnion_le _).trans ?_⟩
  have h1 : ∀ n : ℕ, Measure.infinitePi (fun n : ℕ => modeLaw 2 (n + 1)) {a | a n ∈ ovr (bd L n) T R} ≤
      ENNReal.ofReal (K / L * (1 / (((n + 1 : ℕ) : ℝ)) ^ 2)) := fun n => by
    have h2 := (measurePreserving_eval_infinitePi (fun n : ℕ => modeLaw 2 (n + 1)) n).measure_preimage (measurableSet_over (bd L n) T R).nullMeasurableSet
    refine h2.le.trans ?_
    rw [mode_over zero_le_two n.succ_pos]
    refine (mode_tail_level zero_le_two n.succ_pos R _).trans (ENNReal.ofReal_le_ofReal ?_)
    set x : ℝ := ((n + 1 : ℕ) : ℝ) with hx
    have hx1 : 1 ≤ x := by rw [hx]; push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hx' : (n : ℝ) + 1 = x := by rw [hx]; push_cast; rfl
    rw [hx']
    set l := L * x ^ (1 / 4 : ℝ) with hl
    have hl0 : 0 < l := by positivity
    have h3 := Real.pow_div_factorial_le_exp l hl0.le 12
    have h4 : l ^ 12 = L ^ 12 * x ^ 3 := by
      rw [hl, mul_pow, ← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 12, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast x 3]; norm_num
    have h5 : L ≤ L ^ 12 := le_self_pow₀ hL1 (by norm_num)
    have h6 : Real.exp (-l) ≤ Nat.factorial 12 / (L * x ^ 3) := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      refine le_trans ?_ h3
      rw [h4]; gcongr
    have h7 : 2 * x * R + 1 ≤ (2 * R + 1) * x := by nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
    calc _ ≤ (2 * R + 1) * x * (tailK * (Nat.factorial 12 / (L * x ^ 3))) := by gcongr
      _ = K / L * (1 / x ^ 2) := by rw [hKdef]; field_simp
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hs.mul_left _), tsum_mul_left]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  have := le_max_right 1 (K * S / ε)
  rw [div_le_iff₀ hε] at this
  linarith [mul_comm ε L]

end MoT.S22G8
