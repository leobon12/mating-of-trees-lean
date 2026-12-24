import MoT.S24N13C
import MoT.S24N13D
import MoT.Pf.S22_G3

/-!
# 24.N13, part E: the moment of one band

`E [R^q x₀^{-(λ_* + q)}] ≤ K e^{-θ n}` for the length `R` of the band at distance `n`, with `u = 0`. One use of Hölder's inequality: `R^q = R^σ R^{q-σ}`, `σ` small.
In `R^σ` the drift `-c n` wins against the variance; in `R^{q-σ}` the size of the field cancels against `x₀`, and only the oscillation on the band is left.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S24N13

open MoT.Anc MoT.S03F3 MoT.Sk24t
open S04L6 (wS wS_rpow measurable_wS bankLen_side)

variable {γ : ℝ}

theorem range_mem (hγ : Zip.Range γ) : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩

theorem prob_rad : IsProbabilityMeasure (radLaw 2) := S04L6.prob_rad zero_le_two

/-- A function of the lateral field, on the sample space. -/
theorem int_Y {F : HField → ℝ≥0∞} (hF : Measurable F) : ∫⁻ q, F q.2 ∂(radLaw 2).prod (gaussField hWin latH) = ∫⁻ Y, F Y ∂gaussField hWin latH := by
  have := prob_rad
  exact (measurePreserving_snd (μ := radLaw 2) (ν := gaussField hWin latH)).lintegral_comp hF

theorem int_X {F : C(ℝ, ℝ) → ℝ≥0∞} (hF : Measurable F) : ∫⁻ q, F q.1 ∂(radLaw 2).prod (gaussField hWin latH) = ∫⁻ X, F X ∂radLaw 2 := by
  exact (measurePreserving_fst (μ := radLaw 2) (ν := gaussField hWin latH)).lintegral_comp hF

theorem band_int (hγ : Zip.Range γ) (hx : ∀ p : ℝ, 0 < p → ∫⁻ G, x0 γ G ^ (-p) ∂freeH < ⊤) {q : ℝ} (hq : q ∈ Ioo (lamS γ) 1) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∃ θ : ℝ, 0 < θ ∧ ∀ e n,
      ∫⁻ G, RR γ e n G ^ q * x0 γ G ^ (-(lamS γ + q)) ∂freeH ≤ K * ENNReal.ofReal (Real.exp (-(θ * n))) := by
  have hγ' := range_mem hγ
  have h0 : 0 < γ := hγ'.1
  have hl := (lamS_mem hγ).1
  have hq0 : 0 < q := hl.trans hq.1
  have hc := cDr_pos hγ
  have := prob_rad
  set c := cDr γ with hcdef
  set l := lamS γ with hldef
  set b := γ / 2 with hb
  have hb0 : 0 < b := half_pos h0
  set r := (1 - q) / 4 with hr
  have hr0 : 0 < r := div_pos (sub_pos.2 hq.2) (by norm_num)
  set σ := min (q / 2) (r * c / (2 * b)) with hσ
  have hσ0 : 0 < σ := lt_min (half_pos hq0) (by positivity)
  have hσq : σ < q := (min_le_left _ _).trans_lt (half_lt_self hq0)
  have hσc : σ * b / r ≤ c / 2 := by
    have h1 : σ ≤ r * c / (2 * b) := min_le_right _ _
    rw [div_le_iff₀ hr0]
    calc σ * b ≤ r * c / (2 * b) * b := mul_le_mul_of_nonneg_right h1 hb0.le
      _ = c / 2 * r := by field_simp
  have hd : 0 < q - σ := sub_pos.2 hσq
  obtain ⟨C, hC, hW⟩ := lintegral_wS' (σ / r * b)
  obtain ⟨Ko, hKo, hO⟩ := lintegral_oS 2 ((q - σ) / r * b)
  obtain ⟨Ks, hKs, hS⟩ := Pf.S22_G3.n22_G3 (u := (q - σ) / r) hγ' (div_pos hd hr0)
  obtain ⟨Kt, hKt, hT⟩ := (S03A6B.band_moments hγ').2.2
  set A₀ := ∫⁻ G, x0 γ G ^ (-((l + σ) / r)) ∂freeH with hA₀
  have hA : A₀ < ⊤ := hx _ (div_pos (add_pos hl hσ0) hr0)
  set K₁ := ENNReal.ofReal (Real.exp (b * kap γ)) with hK₁
  set K₂ := ENNReal.ofReal (Real.exp (b * (2 * kap γ + c))) with hK₂
  have fin : ∀ {x : ℝ≥0∞} {a : ℝ}, 0 ≤ a → x < ⊤ → x ^ a < ⊤ := fun ha hx => ENNReal.rpow_lt_top_of_nonneg ha hx.ne
  refine ⟨K₁ ^ σ * K₂ ^ (q - σ) * (A₀ ^ r * ENNReal.ofReal C ^ r * Ko ^ r * Ks ^ r * Kt ^ q), ?_, σ * b * c / 2, by positivity, fun e n => ?_⟩
  · have f1 := fin hσ0.le (show K₁ < ⊤ from ENNReal.ofReal_lt_top)
    have f2 := fin hd.le (show K₂ < ⊤ from ENNReal.ofReal_lt_top)
    have f3 := fin hr0.le (show ENNReal.ofReal C < ⊤ from ENNReal.ofReal_lt_top)
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top f1 f2) (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (fin hr0.le hA) f3) (fin hr0.le hKo)) (fin hr0.le hKs)) (fin hq0.le hKt))
  set P := (radLaw 2).prod (gaussField hWin latH) with hP
  set E := ENNReal.ofReal (Real.exp (-(b * c * n))) with hE
  -- the four other functions
  let f₀ : C(ℝ, ℝ) × HField → ℝ≥0∞ := fun p => x0 γ (fr p) ^ (-((l + σ) / r))
  let f₁ : C(ℝ, ℝ) × HField → ℝ≥0∞ := fun p => wS (σ / r * b) (pos e n) p.1
  let f₂ : C(ℝ, ℝ) × HField → ℝ≥0∞ := fun p => oS ((q - σ) / r * b) (pos e n) p.1
  let f₃ : C(ℝ, ℝ) × HField → ℝ≥0∞ := fun p => lat γ .left e n p.2 ^ (-((q - σ) / r))
  let f₄ : C(ℝ, ℝ) × HField → ℝ≥0∞ := fun p => lat γ .right e n p.2
  have mx : Measurable fun G : HField => x0 γ G ^ (-((l + σ) / r)) := (measurable_x0 γ).pow_const _
  have ms : Measurable fun Y : HField => lat γ .left e n Y ^ (-((q - σ) / r)) := (measurable_lat γ _ _ _).pow_const _
  have m₀ : AEMeasurable f₀ P := mx.comp_aemeasurable fr_law.1
  have m₁ : AEMeasurable f₁ P := ((measurable_wS _ _).comp measurable_fst).aemeasurable
  have m₂ : AEMeasurable f₂ P := ((measurable_oS _ _).comp measurable_fst).aemeasurable
  have m₃ : AEMeasurable f₃ P := (ms.comp measurable_snd).aemeasurable
  have m₄ : AEMeasurable f₄ P := ((measurable_lat γ _ _ _).comp measurable_snd).aemeasurable
  have i₀ : ∫⁻ p, f₀ p ∂P = A₀ := by
    rw [hA₀, ← fr_law.2, lintegral_map' mx.aemeasurable fr_law.1]
  have i₁ : ∫⁻ p, f₁ p ∂P ≤ ENNReal.ofReal (C * Real.exp ((σ / r * b) ^ 2 * n)) := (int_X (measurable_wS _ _)).trans_le (hW e n)
  have i₂ : ∫⁻ p, f₂ p ∂P ≤ Ko := (int_X (measurable_oS _ _)).trans_le (hO e n)
  have i₃' : ∫⁻ Y, lat γ .left e n Y ^ (-((q - σ) / r)) ∂gaussField hWin latH ≤ Ks := by
    have h := hS .left (pos e n)
    simp only [bankLen_side] at h
    exact h
  have i₄' : ∫⁻ Y, lat γ .right e n Y ∂gaussField hWin latH ≤ Kt := by
    have h := hT .right (pos e n)
    simp only [bankLen_side] at h
    exact h
  have i₃ : ∫⁻ p, f₃ p ∂P ≤ Ks := (int_Y ms).trans_le i₃'
  have i₄ : ∫⁻ p, f₄ p ∂P ≤ Kt := (int_Y (measurable_lat γ _ _ _)).trans_le i₄'
  -- almost surely nothing is zero or infinite
  have a₀ : ∀ᵐ p ∂P, x0 γ (fr p) ≠ 0 := by
    filter_upwards [ae_lt_top' m₀ (by rw [i₀]; exact hA.ne)] with p hp h
    refine hp.ne ?_
    show x0 γ (fr p) ^ (-((l + σ) / r)) = ⊤
    rw [h, ENNReal.zero_rpow_of_neg (neg_neg_of_pos (div_pos (add_pos hl hσ0) hr0))]
  have a₃ : ∀ᵐ p ∂P, lat γ .left e n p.2 ≠ 0 := by
    filter_upwards [ae_lt_top' m₃ (i₃.trans_lt hKs).ne] with p hp h
    refine hp.ne ?_
    show lat γ .left e n p.2 ^ (-((q - σ) / r)) = ⊤
    rw [h, ENNReal.zero_rpow_of_neg (neg_neg_of_pos (div_pos hd hr0))]
  have a₃' : ∀ᵐ p ∂P, lat γ .left e n p.2 ≠ ⊤ := by
    have h : ∀ᵐ Y ∂gaussField hWin latH, lat γ .left e n Y < ⊤ := by
      refine ae_lt_top (measurable_lat γ _ _ _) (ne_top_of_le_ne_top hKt.ne ?_)
      have h := hT .left (pos e n)
      simp only [bankLen_side] at h
      exact h
    exact (Measure.quasiMeasurePreserving_snd.ae h).mono fun p hp => hp.ne
  have a₅ := Measure.quasiMeasurePreserving_snd (μ := radLaw 2) (ν := gaussField hWin latH) |>.ae (len_tag hγ')
  -- the bound of one sample
  have key : ∀ᵐ p ∂P, RR γ e n (fr p) ^ q * x0 γ (fr p) ^ (-(l + q)) ≤
      K₁ ^ σ * E ^ σ * K₂ ^ (q - σ) * (f₀ p ^ r * f₁ p ^ r * f₂ p ^ r * f₃ p ^ r * f₄ p ^ q) := by
    filter_upwards [a₀, a₃, a₃', a₅] with p h1 h2 h3 h4
    obtain ⟨u1, u2⟩ := two_bounds hγ h0 e n (h4 p.1) h1
    refine (alg hσ0 hσq hl u1 u2 h2 h3 h1).trans (mul_le_mul' le_rfl ?_)
    refine mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (le_of_eq ?_) ?_) ?_) (le_of_eq ?_)) le_rfl
    · rw [split_rpow _ (-(l + σ)) hr0.ne', neg_div]
    · rw [split_rpow _ σ hr0.ne']
      exact ENNReal.rpow_le_rpow (wS_rpow (div_pos hσ0 hr0) _ _) hr0.le
    · rw [split_rpow _ (q - σ) hr0.ne']
      exact ENNReal.rpow_le_rpow (oS_rpow (div_pos hd hr0) _ _) hr0.le
    · rw [split_rpow _ (-(q - σ)) hr0.ne', neg_div]
  have kfin : K₁ ^ σ * E ^ σ * K₂ ^ (q - σ) ≠ ⊤ :=
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (fin hσ0.le ENNReal.ofReal_lt_top) (fin hσ0.le ENNReal.ofReal_lt_top)) (fin hd.le ENNReal.ofReal_lt_top)).ne
  -- the exponents
  have ex : E ^ σ * ENNReal.ofReal (C * Real.exp ((σ / r * b) ^ 2 * n)) ^ r ≤
      ENNReal.ofReal C ^ r * ENNReal.ofReal (Real.exp (-(σ * b * c / 2 * n))) := by
    rw [ENNReal.ofReal_mul hC, ENNReal.mul_rpow_of_nonneg _ _ hr0.le, mul_left_comm, hE, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, ← Real.exp_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have e1 : (σ / r * b) ^ 2 * n * r = σ * b * n * (σ * b / r) := by field_simp
    rw [e1]
    have h2 : 0 ≤ σ * b * n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hσc h2]
  have F : Measurable fun G => RR γ e n G ^ q * x0 γ G ^ (-(l + q)) := ((measurable_RR γ e n).pow_const _).mul ((measurable_x0 γ).pow_const _)
  calc ∫⁻ G, RR γ e n G ^ q * x0 γ G ^ (-(l + q)) ∂freeH
      = ∫⁻ p, RR γ e n (fr p) ^ q * x0 γ (fr p) ^ (-(l + q)) ∂P := by rw [← fr_law.2, lintegral_map' F.aemeasurable fr_law.1]
    _ ≤ ∫⁻ p, K₁ ^ σ * E ^ σ * K₂ ^ (q - σ) * (f₀ p ^ r * f₁ p ^ r * f₂ p ^ r * f₃ p ^ r * f₄ p ^ q) ∂P := lintegral_mono_ae key
    _ = K₁ ^ σ * E ^ σ * K₂ ^ (q - σ) * ∫⁻ p, f₀ p ^ r * f₁ p ^ r * f₂ p ^ r * f₃ p ^ r * f₄ p ^ q ∂P := lintegral_const_mul' _ _ kfin
    _ ≤ K₁ ^ σ * E ^ σ * K₂ ^ (q - σ) * (A₀ ^ r * ENNReal.ofReal (C * Real.exp ((σ / r * b) ^ 2 * n)) ^ r * Ko ^ r * Ks ^ r * Kt ^ q) := by
        refine mul_le_mul' le_rfl ((holder5 m₀ m₁ m₂ m₃ m₄ hq0.le hr0.le (by rw [hr]; ring)).trans ?_)
        rw [i₀]
        have mm := fun {x y : ℝ≥0∞} (h : x ≤ y) => ENNReal.rpow_le_rpow h hr0.le
        exact mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (mm i₁)) (mm i₂)) (mm i₃)) (ENNReal.rpow_le_rpow i₄ hq0.le)
    _ = K₁ ^ σ * K₂ ^ (q - σ) * (A₀ ^ r * (E ^ σ * ENNReal.ofReal (C * Real.exp ((σ / r * b) ^ 2 * n)) ^ r) * Ko ^ r * Ks ^ r * Kt ^ q) := by ring
    _ ≤ K₁ ^ σ * K₂ ^ (q - σ) * (A₀ ^ r * (ENNReal.ofReal C ^ r * ENNReal.ofReal (Real.exp (-(σ * b * c / 2 * n)))) * Ko ^ r * Ks ^ r * Kt ^ q) := by
        gcongr
    _ = _ := by ring

end MoT.S24N13
