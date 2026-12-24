import Mathlib

/-!
# 24.N13, part C: Hölder's inequality for one band (no fields)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal

namespace MoT.S24N13

/-- Hölder with the weight `q` for one function and `(1-q)/4` for four others. -/
theorem holder5 {A : Type} [MeasurableSpace A] {μ : Measure A} {f₀ f₁ f₂ f₃ f₄ : A → ℝ≥0∞} (h₀ : AEMeasurable f₀ μ) (h₁ : AEMeasurable f₁ μ)
    (h₂ : AEMeasurable f₂ μ) (h₃ : AEMeasurable f₃ μ) (h₄ : AEMeasurable f₄ μ) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (h : 4 * r + q = 1) :
    ∫⁻ a, f₀ a ^ r * f₁ a ^ r * f₂ a ^ r * f₃ a ^ r * f₄ a ^ q ∂μ ≤
      (∫⁻ a, f₀ a ∂μ) ^ r * (∫⁻ a, f₁ a ∂μ) ^ r * (∫⁻ a, f₂ a ∂μ) ^ r * (∫⁻ a, f₃ a ∂μ) ^ r * (∫⁻ a, f₄ a ∂μ) ^ q := by
  have H := ENNReal.lintegral_prod_norm_pow_le (μ := μ) (Finset.univ : Finset (Fin 5)) (f := ![f₀, f₁, f₂, f₃, f₄]) (p := ![r, r, r, r, q])
    (by intro i _; fin_cases i <;> assumption) (by simp [Fin.sum_univ_succ]; linarith) (by intro i _; fin_cases i <;> assumption)
  simpa [Fin.prod_univ_succ, mul_assoc] using H

/-- The algebra of one band. `R` is the length on the band of the tag, `x` the whole length of the other bank, `s`, `t` the lateral lengths, `w` and `o` the
size and the oscillation of the radial factor. -/
theorem alg {R x w o s t K₁ E K₂ : ℝ≥0∞} {q σ l : ℝ} (hσ : 0 < σ) (hσq : σ < q) (hl : 0 < l) (h1 : R ≤ K₁ * E * w * t)
    (h2 : R * s ≤ K₂ * o * t * x) (hs : s ≠ 0) (hs' : s ≠ ⊤) (hx : x ≠ 0) :
    R ^ q * x ^ (-(l + q)) ≤
      K₁ ^ σ * E ^ σ * K₂ ^ (q - σ) * (x ^ (-(l + σ)) * w ^ σ * o ^ (q - σ) * s ^ (-(q - σ)) * t ^ q) := by
  have hd : 0 < q - σ := sub_pos.2 hσq
  by_cases hxt : x = ⊤
  · rw [hxt, ENNReal.top_rpow_of_neg (by linarith), mul_zero]; exact zero_le
  have e1 : R ^ q = R ^ σ * R ^ (q - σ) := by rw [← ENNReal.rpow_add_of_nonneg _ _ hσ.le hd.le]; congr 1; ring
  have e2 : t ^ q = t ^ σ * t ^ (q - σ) := by rw [← ENNReal.rpow_add_of_nonneg _ _ hσ.le hd.le]; congr 1; ring
  have e3 : x ^ (-(l + σ)) = x ^ (q - σ) * x ^ (-(l + q)) := by rw [← ENNReal.rpow_add _ _ hx hxt]; congr 1; ring
  have h3 : R ≤ K₂ * o * t * x * s⁻¹ := by
    rw [← div_eq_mul_inv]; exact (ENNReal.le_div_iff_mul_le (Or.inl hs) (Or.inl hs')).2 h2
  have h4 := ENNReal.rpow_le_rpow h1 hσ.le
  have h5 := ENNReal.rpow_le_rpow h3 hd.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hσ.le, ENNReal.mul_rpow_of_nonneg _ _ hσ.le, ENNReal.mul_rpow_of_nonneg _ _ hσ.le] at h4
  rw [ENNReal.mul_rpow_of_nonneg _ _ hd.le, ENNReal.mul_rpow_of_nonneg _ _ hd.le, ENNReal.mul_rpow_of_nonneg _ _ hd.le,
    ENNReal.mul_rpow_of_nonneg _ _ hd.le, ENNReal.inv_rpow, ← ENNReal.rpow_neg] at h5
  rw [e1, e2, e3]
  refine (mul_le_mul' (mul_le_mul' h4 h5) le_rfl).trans (le_of_eq ?_)
  ring

/-- `x^a = (x^{a/r})^r`. -/
theorem split_rpow (x : ℝ≥0∞) (a : ℝ) {r : ℝ} (hr : r ≠ 0) : x ^ a = (x ^ (a / r)) ^ r := by
  rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hr]

/-- The sum over the bands. -/
theorem tsum_exp_lt {θ : ℝ} (hθ : 0 < θ) : ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(θ * n))) < ⊤ := by
  have h1 : Summable fun n : ℕ => Real.exp (-(θ * n)) := by
    have := Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 hθ)
    refine this.congr fun n => ?_
    congr 1; ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (Real.exp_pos _).le) h1]
  exact ENNReal.ofReal_lt_top

/-- Subadditivity of `x^q`, `q ≤ 1`, for a countable cover. -/
theorem tsum_rpow {ι : Type} [Countable ι] (f : ι → ℝ≥0∞) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1) : (∑' i, f i) ^ q ≤ ∑' i, f i ^ q := by
  have h1 : ∀ s : Finset ι, (∑ i ∈ s, f i) ^ q ≤ ∑' i, f i ^ q := fun s =>
    (Finset.le_sum_of_subadditive (fun x : ℝ≥0∞ => x ^ q) (ENNReal.zero_rpow_of_pos hq).le
      (fun x y => ENNReal.rpow_add_le_add_rpow x y hq.le hq') s f).trans (ENNReal.sum_le_tsum s)
  rw [← ENNReal.le_rpow_inv_iff hq, ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun s => (ENNReal.le_rpow_inv_iff hq).2 (h1 s)

end MoT.S24N13
