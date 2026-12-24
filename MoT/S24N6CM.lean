import MoT.S24N6CI
import MoT.S04L3C

/-!
# 24.N6b1, part M: `Φ < ∞`, and the mean length of a remaining chain

* `rate_ne_top`: `Φ = n(1 - e^{-x})` is finite, because the left length of a prefix is finite (Laplace functional); 4.C1 is not needed.
* `mean_kap`: the right length has a finite integral against `kap`, by Campbell's formula and `∫ a e^{-Φa} da < ∞`.
* `rest_len`: the right length of the prefix without the tagged bead is that of the two remaining chains.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N6C

open MoT.Lev MoT.Sk24 MoT.POIA MoT.Pf.S24_N6a

variable (γ : ℝ) (n : Measure (Dec hWin 1)) [SigmaFinite n]

theorem rate_ne_top {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {r : Ω → Lst} (hN : IsPoisson (fun x => pts (r x)) (leb.prod n) P)
    (hfin : ∀ᵐ x ∂P, ∫⁻ p in {p : ℝ≥0 × Dec hWin 1 | p.1 < 1}, (leftLen γ p.2 : ℝ≥0∞) ∂pts (r x) < ⊤) : tiltRate n (leftLen γ) ≠ ⊤ := by
  have : IsProbabilityMeasure P := POIA.isProbabilityMeasure hN
  have hS : MeasurableSet {p : ℝ≥0 × Dec hWin 1 | p.1 < 1} := measurableSet_lab 1
  have m1 : Measurable fun p : ℝ≥0 × Dec hWin 1 => (leftLen γ p.2 : ℝ≥0∞) := ((measurable_leftLen γ).comp measurable_snd).coe_nnreal_ennreal
  have hf := m1.indicator hS
  have h1 := POIA.laplace hN hf
  have e1 : ∫⁻ p, (1 - nexp ({p : ℝ≥0 × Dec hWin 1 | p.1 < 1}.indicator (fun p => (leftLen γ p.2 : ℝ≥0∞)) p)) ∂leb.prod n = tiltRate n (leftLen γ) := by
    have e2 : ∀ p : ℝ≥0 × Dec hWin 1, 1 - nexp ({p : ℝ≥0 × Dec hWin 1 | p.1 < 1}.indicator (fun p => (leftLen γ p.2 : ℝ≥0∞)) p) =
        (Iio (1 : ℝ≥0)).indicator 1 p.1 * (1 - nexp (leftLen γ p.2)) := fun p => by
      by_cases h : p.1 < 1 <;> simp [h, Set.indicator]
    rw [lintegral_congr e2, lintegral_prod_mul (f := (Iio (1 : ℝ≥0)).indicator 1) (g := fun b => 1 - nexp (leftLen γ b))
      (measurable_one.indicator measurableSet_Iio).aemeasurable (measurable_const.sub (measurable_wt γ)).aemeasurable,
      lintegral_indicator_one measurableSet_Iio, leb_Iio]
    simp [tiltRate]
  rw [e1] at h1
  intro h0
  rw [h0, nexp_top] at h1
  have m2 : AEMeasurable (fun x => nexp (∫⁻ p, {p : ℝ≥0 × Dec hWin 1 | p.1 < 1}.indicator (fun p => (leftLen γ p.2 : ℝ≥0∞)) p ∂pts (r x))) P :=
    POIA.measurable_nexp.comp_aemeasurable (POIA.aemeasurable_lintegral hN hf)
  have h2 := (lintegral_eq_zero_iff' m2).1 h1
  obtain ⟨x, hx, hx'⟩ := (h2.and hfin).exists
  rw [← lintegral_indicator hS] at hx'
  have h3 : nexp (∫⁻ p, {p : ℝ≥0 × Dec hWin 1 | p.1 < 1}.indicator (fun p => (leftLen γ p.2 : ℝ≥0∞)) p ∂pts (r x)) = 0 := hx
  rw [nexp_of_ne_top hx'.ne, ENNReal.ofReal_eq_zero] at h3
  exact absurd (Real.exp_pos _) (not_lt.2 h3)

/-! ## The length of a remaining chain -/

theorem measurable_rightLen : Measurable (rightLen γ) := Measure.measurable_lintegral ((measurable_bank γ .right).comp measurable_snd.fst)

theorem rightLen_part (r : Lst) (a b : ℝ) : rightLen γ (part r a b) = ∑' m, if occ r m ∧ a < lab r m ∧ lab r m < b then len γ .right r m else 0 := by
  have hm : Measurable fun p : ℝ × Dec hWin 1 => bankTotal γ p.2.1 .right := (measurable_bank γ .right).comp measurable_snd.fst
  rw [rightLen, part, S04C2B.lintegral_pointMeasure _ hm]
  refine tsum_congr fun m => ?_
  unfold between
  cases h : r m with
  | none => simp [occ, h]
  | some p => by_cases h2 : a < p.1 ∧ p.1 < b <;> simp [occ, h, lab, len, entry, h2]

/-- Campbell's formula for the tilted chain. -/
theorem mean_pre (a : ℝ≥0) : ∫⁻ r, rightLen γ (part r 0 a) ∂Pt γ n = a * ∫⁻ b, bankTotal γ b.1 .right ∂tn γ n := by
  have hm : Measurable fun b : Dec hWin 1 => bankTotal γ b.1 .right := (measurable_bank γ .right).comp measurable_fst
  have hf : Measurable fun p : ℝ≥0 × Dec hWin 1 => (Iio a).indicator (1 : ℝ≥0 → ℝ≥0∞) p.1 * bankTotal γ p.2.1 .right :=
    ((measurable_one.indicator measurableSet_Iio).comp measurable_fst).mul (hm.comp measurable_snd)
  have hsf : SigmaFinite (n.withDensity fun b => nexp (leftLen γ b)) := by change SigmaFinite (tn γ n); infer_instance
  have hf' : Measurable fun p : ℝ≥0 × Dec hWin 1 => bankTotal γ p.2.1 .right := hm.comp measurable_snd
  have h1 := POIA.lintegral_lintegral (poisson_Pt γ n) hf
  have h2 : ∫⁻ p, (Iio a).indicator (1 : ℝ≥0 → ℝ≥0∞) p.1 * bankTotal γ p.2.1 .right ∂leb.prod (n.withDensity fun b => nexp (leftLen γ b)) =
      a * ∫⁻ b, bankTotal γ b.1 .right ∂tn γ n := by
    rw [lintegral_prod_mul (f := (Iio a).indicator 1) (g := fun b : Dec hWin 1 => bankTotal γ b.1 .right)
      (measurable_one.indicator measurableSet_Iio).aemeasurable hm.aemeasurable, lintegral_indicator_one measurableSet_Iio, leb_Iio]
    rfl
  rw [← h2, ← h1]
  refine lintegral_congr_ae ?_
  filter_upwards [pos_Pt γ n] with r hr
  have e : ∀ p : ℝ≥0 × Dec hWin 1, (Iio a).indicator (1 : ℝ≥0 → ℝ≥0∞) p.1 * bankTotal γ p.2.1 .right =
      {p : ℝ≥0 × Dec hWin 1 | p.1 < a}.indicator (fun p => bankTotal γ p.2.1 .right) p := fun p => by by_cases h : p.1 < a <;> simp [h, Set.indicator]
  rw [lintegral_congr e, lintegral_indicator (measurableSet_lab a), lintegral_pts hr a hf', rightLen_part]
  refine tsum_congr fun m => ?_
  by_cases h : inPre r a m
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, hr m h.1, h.2⟩]; rfl
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.1, h'.2.2⟩]

theorem gamma_mean {φ : ℝ} (hφ : 0 < φ) : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x * Real.exp (-(φ * x))) < ⊤ := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (by norm_num) one_pos hφ
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) h.2
  have e : (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-φ * x ^ (1 : ℝ))) x = x * Real.exp (-(φ * x)) := by simp only [Real.rpow_one, neg_mul]
  rw [e, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- **A remaining chain has a right length of finite mean.** -/
theorem mean_kap {Φ : ℝ≥0∞} (hΦ : Φ ≠ ⊤) (hk : kap γ n Φ univ ≠ ⊤) (hm : ∫⁻ b, bankTotal γ b.1 .right ∂tn γ n ≠ ⊤) :
    ∫⁻ m, rightLen γ m ∂kap γ n Φ < ⊤ := by
  have hΦ0 : Φ ≠ 0 := by
    rintro rfl
    refine hk ?_
    have h1 := lintegral_kap γ n 0 (g := fun _ => 1) measurable_const
    rw [lintegral_one] at h1
    simp only [zero_mul, nexp_zero, one_mul, lintegral_one, measure_univ] at h1
    rw [h1]
    have h2 := S04L3.lintegral_leb (f := fun _ => 1) measurable_const
    simpa using h2
  have hφ : 0 < Φ.toReal := ENNReal.toReal_pos hΦ0 hΦ
  set M := ∫⁻ b, bankTotal γ b.1 .right ∂tn γ n with hM
  have e : ∫⁻ m, rightLen γ m ∂kap γ n Φ = M * ∫⁻ a : ℝ≥0, ENNReal.ofReal ((a : ℝ) * Real.exp (-(Φ.toReal * a))) ∂leb := by
    rw [lintegral_kap γ n Φ (measurable_rightLen γ), ← lintegral_const_mul' _ _ hm]
    refine lintegral_congr fun a => ?_
    rw [mean_pre, ← hM, nexp_of_ne_top (ENNReal.mul_ne_top hΦ ENNReal.coe_ne_top), ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    ring
  rw [e]
  refine ENNReal.mul_lt_top hm.lt_top ?_
  rw [S04L3.lintegral_leb (f := fun a : ℝ => ENNReal.ofReal (a * Real.exp (-(Φ.toReal * a)))) (by fun_prop)]
  exact gamma_mean hφ

/-! ## The length without the tagged bead -/

variable {γ}

theorem rest_len {r : Lst} {s : ℝ≥0} {m : ℕ} (hl : ∀ n m, occ r n → occ r m → lab r n = lab r m → n = m) (hp : ∀ n, occ r n → 0 < lab r n)
    (hs : ∀ m, lab r m ≠ s) (hm : occ r m) (hf : len γ .right r m ≠ ⊤) :
    ENNReal.ofReal ((tot γ .right r s).toReal - (len γ .right r m).toReal) ≤ rightLen γ (part r 0 (lab r m)) + rightLen γ (part r (lab r m) s) := by
  rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf, tsub_le_iff_right]
  refine ENNReal.ofReal_toReal_le.trans ?_
  have e : len γ .right r m = ∑' j, if j = m then len γ .right r m else 0 := (tsum_ite_eq m fun _ => len γ .right r m).symm
  rw [rightLen_part, rightLen_part, e, ← ENNReal.tsum_add, ← ENNReal.tsum_add, tot, upto_eq_below hs, below]
  refine ENNReal.tsum_le_tsum fun j => ?_
  by_cases hj : occ r j ∧ lab r j < s
  · rw [ite_eq_left hj]
    rcases lt_trichotomy (lab r j) (lab r m) with h | h | h
    · rw [ite_eq_left (show occ r j ∧ 0 < lab r j ∧ lab r j < lab r m from ⟨hj.1, hp j hj.1, h⟩), add_assoc]; exact le_self_add
    · have := hl j m hj.1 hm h
      subst this
      rw [ite_eq_left (show j = j from rfl)]; exact le_add_self
    · rw [ite_eq_left (show occ r j ∧ lab r m < lab r j ∧ lab r j < s from ⟨hj.1, h, hj.2⟩)]; exact le_add_self.trans le_self_add
  · rw [ite_eq_right hj]; exact zero_le

end MoT.S24N6C
