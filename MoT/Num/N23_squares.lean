import MoT.Num.N23_image

/-! # 23.5: the dyadic squares and the second moment of the content on one of them -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

theorem mem_square (n : ℕ) (j : ℤ) (k : ℕ) (z : ℂ) :
    z ∈ dyadicSquare (n : ℤ) j k ↔
      ((j : ℝ) ≤ z.re * 2 ^ n ∧ z.re * 2 ^ n < j + 1) ∧ ((k : ℝ) ≤ z.im * 2 ^ n ∧ z.im * 2 ^ n < k + 1) := by
  have h : (0 : ℝ) < 2 ^ n := by positivity
  simp only [dyadicSquare, mem_setOf_eq, mem_Ico, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
    div_le_iff₀ h, lt_div_iff₀ h]

theorem measurableSet_square (n j : ℤ) (k : ℕ) : MeasurableSet (dyadicSquare n j k) :=
  (Complex.measurable_re measurableSet_Ico).inter (Complex.measurable_im measurableSet_Ico)

theorem volume_square (n j : ℤ) (k : ℕ) :
    volume (dyadicSquare n j k) = ENNReal.ofReal (((2 : ℝ) ^ (-n)) ^ 2) := by
  have h : dyadicSquare n j k = Complex.measurableEquivRealProd ⁻¹'
      (Ico ((j : ℝ) * (2 : ℝ) ^ (-n)) (((j : ℝ) + 1) * (2 : ℝ) ^ (-n)) ×ˢ
        Ico ((k : ℝ) * (2 : ℝ) ^ (-n)) (((k : ℝ) + 1) * (2 : ℝ) ^ (-n))) := rfl
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, sq, ENNReal.ofReal_mul (by positivity)]
  ring_nf

theorem green_le {γ δ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (hδ : 0 < δ) {z : ℂ} (hz : δ ≤ z.im) :
    green γ z ≤ δ ^ (dim γ - 2) := by
  have h0 : (0 : ℝ) < z.im := hδ.trans_le hz
  have hγ2 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hd : dim γ - 2 ≤ 0 := by unfold dim; linarith
  have ha : (0 : ℝ) ≤ 8 / γ ^ 2 - 1 := by
    have : (1 : ℝ) ≤ 8 / γ ^ 2 := by
      rw [le_div_iff₀ (pow_pos hγ.1 2)]; linarith
    linarith
  have h1 : z.im / ‖z‖ ≤ 1 :=
    div_le_one_of_le₀ ((le_abs_self _).trans (Complex.abs_im_le_norm z)) (norm_nonneg _)
  unfold green
  have h2 : (z.im / ‖z‖) ^ (8 / γ ^ 2 - 1) ≤ 1 :=
    Real.rpow_le_one (div_nonneg h0.le (norm_nonneg _)) h1 ha
  calc z.im ^ (dim γ - 2) * (z.im / ‖z‖) ^ (8 / γ ^ 2 - 1)
      ≤ z.im ^ (dim γ - 2) * 1 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg h0.le _)
    _ ≤ δ ^ (dim γ - 2) := by
      rw [mul_one]; exact Real.rpow_le_rpow_of_nonpos hδ hz hd

/-- The second moment on a square which stays above the height `δ`. -/
theorem moment_le {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {ρ : Curve → Measure ℂ} {C : ℝ≥0}
    (hC : ∀ (n j : ℤ) (k : ℕ), 0 < k →
      ∫⁻ A, (ρ A (dyadicSquare n j k)) ^ 2 ∂adjLaw (γ ^ 2) 0 0 ≤
        C * ENNReal.ofReal ((2 : ℝ) ^ (-(dim γ) * (n : ℝ))) *
          ∫⁻ z in dyadicSquare n j k, ENNReal.ofReal (green γ z))
    (n j : ℤ) (k : ℕ) (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ) (h : ∀ z ∈ dyadicSquare n j k, δ ≤ z.im) :
    ∫⁻ A, (ρ A (dyadicSquare n j k)) ^ 2 ∂adjLaw (γ ^ 2) 0 0 ≤
      C * ENNReal.ofReal ((2 : ℝ) ^ (-(dim γ) * (n : ℝ))) *
        (ENNReal.ofReal (δ ^ (dim γ - 2)) * ENNReal.ofReal (((2 : ℝ) ^ (-n)) ^ 2)) := by
  refine (hC n j k hk).trans (mul_le_mul_right ?_ _)
  refine (setLIntegral_mono measurable_const fun z hz =>
    ENNReal.ofReal_le_ofReal (green_le hγ hδ (h z hz))).trans_eq ?_
  rw [setLIntegral_const, volume_square]

/-- The second moment bound for a measurable version of the image measure. -/
theorem content_version {γ : ℝ} {m : Curve → Measure ℝ} (hm : IsChordContent γ m) :
    ∃ (ρ : Curve → Measure ℂ) (C : ℝ≥0), Measurable ρ ∧
      (∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ρ A = (m A).map (point A)) ∧
      ∀ (n j : ℤ) (k : ℕ), 0 < k →
        ∫⁻ A, (ρ A (dyadicSquare n j k)) ^ 2 ∂adjLaw (γ ^ 2) 0 0 ≤
          C * ENNReal.ofReal ((2 : ℝ) ^ (-(dim γ) * (n : ℝ))) *
            ∫⁻ z in dyadicSquare n j k, ENNReal.ofReal (green γ z) := by
  obtain ⟨hmm, hcont, C, hC⟩ := hm
  obtain ⟨ρ, hρ, hρm⟩ := measurable_content_image γ m hmm hcont
  refine ⟨ρ, C, hρ, hρm, fun n j k hk => le_of_eq_of_le (lintegral_congr_ae ?_) (hC n j k hk)⟩
  filter_upwards [hρm] with A hA
  rw [hA]

end MoT.N23.Piece
