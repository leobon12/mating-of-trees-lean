import MoT.S35S1E

/-!
# 35.S1, part F: the two-sided process of the text is a two-sided stable process
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S1

open MoT.Lev MoT.Sk35 MoT.Pf.S27_F1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ}

theorem jump_neg_fun {y : ℝ≥0 → ℝ} (hy : IsCadlag y) (t : ℝ≥0) : jump (fun s => -y s) t = -jump y t := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [jump_zero_nn, jump_zero_nn, neg_zero]
  · rw [jump_of_tendsto (ne_bot_nn (pos_of_ne_zero ht)) (tl hy t).neg, jump]
    ring

theorem cadlag_of_neg {y : ℝ≥0 → ℝ} (hy : IsCadlag fun s => -y s) : IsCadlag y := by
  have h := hy.continuous_comp continuous_neg
  rwa [show ((fun a : ℝ => -a) ∘ fun s => -y s) = y from funext fun s => neg_neg _] at h

section
variable [IsProbabilityMeasure P] {Y Xm : ℝ≥0 → Ω → ℝ}

/-- The values at a fixed time. -/
theorem val_ae (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (hX : IsPosStable p 1 Xm P) (t : ℝ) :
    ∀ᵐ ω ∂P, twoPath (path Y ω) (path Xm ω) t = Y t.toNNReal ω + Xm (-t).toNNReal ω := by
  filter_upwards [hY.zero, hX.zero, jump_ae_zero hp hX (-t).toNNReal] with ω h1 h2 h3
  rcases le_or_gt 0 t with h | h
  · rw [twoPath, ite_eq_left h, Real.toNNReal_of_nonpos (neg_nonpos.2 h), h2, add_zero]
    rfl
  · rw [twoPath, ite_eq_right (not_le.2 h), Real.toNNReal_of_nonpos h.le, neg_eq_zero.1 h1, zero_add]
    exact (sub_eq_zero.1 h3).symm

/-- **`Y` after zero and `X^-` before zero form a two-sided stable process.** -/
theorem twoStable_twoPath (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (hX : IsPosStable p 1 Xm P)
    (hind : IndepFun (path Y) (path Xm) P) : TwoStable p (fun ω => twoPath (path Y ω) (path Xm ω)) P := by
  have hYm : ∀ t, AEMeasurable (Y t) P := fun t =>
    (hY.meas t).neg.congr (Eventually.of_forall fun ω => neg_neg (Y t ω))
  have hv := val_ae hp hY hX
  have hSm : ∀ t, AEMeasurable (fun ω => twoPath (path Y ω) (path Xm ω) t) P := fun t =>
    ((hYm _).add (hX.meas _)).congr ((hv t).mono fun ω h => h.symm)
  have hcad : ∀ᵐ ω ∂P, IsCadlag (path Y ω) ∧ IsCadlag (path Xm ω) ∧ path Y ω 0 = path Xm ω 0 := by
    filter_upwards [hY.cadlag, hX.cadlag, hY.zero, hX.zero] with ω h1 h2 h3 h4
    exact ⟨cadlag_of_neg h1, h2, (neg_eq_zero.1 h3).trans h4.symm⟩
  have hYi : HasIndepIncrements Y P := fun n t ht => by
    have := (hY.indep n t ht).comp (fun _ x => -x) fun _ => measurable_neg
    convert this using 2 with i
    funext ω
    simp only [Function.comp_apply]
    ring
  have hpos : ∀ s t : ℝ, s ≤ t → s.toNNReal ≤ t.toNNReal := fun s t h => Real.toNNReal_le_toNNReal h
  have hneg : ∀ s t : ℝ, s ≤ t → (-t).toNNReal ≤ (-s).toNNReal := fun s t h => Real.toNNReal_le_toNNReal (neg_le_neg h)
  -- the law of an increment
  have hinc : ∀ s t : ℝ, s ≤ t → ∀ l : ℝ, 0 ≤ l →
      Integrable (fun ω => Real.exp (-l * -(twoPath (path Y ω) (path Xm ω) t - twoPath (path Y ω) (path Xm ω) s))) P ∧
      ∫ ω, Real.exp (-l * -(twoPath (path Y ω) (path Xm ω) t - twoPath (path Y ω) (path Xm ω) s)) ∂P = Real.exp ((t - s) * l ^ p) := by
    intro s t hst l hl
    set a : Ω → ℝ := fun ω => Real.exp (-l * (-Y t.toNNReal ω - -Y s.toNNReal ω)) with ha
    set b : Ω → ℝ := fun ω => Real.exp (-l * (Xm (-s).toNNReal ω - Xm (-t).toNNReal ω)) with hb
    have hu : Measurable fun x : ℝ => Real.exp (-l * x) := by fun_prop
    have ha1 := (hY.stat _ _ (hpos s t hst)).comp hu
    have hb1 := (hX.stat _ _ (hneg s t hst)).comp hu
    have hai : Integrable a P := ha1.integrable_iff.2 (integrable_laplace hY _ l hl)
    have hbi : Integrable b P := hb1.integrable_iff.2 (integrable_laplace hX _ l hl)
    have hae : ∫ ω, a ω ∂P = Real.exp (1 * (t.toNNReal - s.toNNReal : ℝ≥0) * l ^ p) := ha1.integral_eq.trans (hY.laplace _ l hl)
    have hbe : ∫ ω, b ω ∂P = Real.exp (1 * ((-s).toNNReal - (-t).toNNReal : ℝ≥0) * l ^ p) := hb1.integral_eq.trans (hX.laplace _ l hl)
    have hab : IndepFun a b P := hind.comp (φ := fun x : ℝ≥0 → ℝ => Real.exp (-l * (-x t.toNNReal - -x s.toNNReal)))
      (ψ := fun x : ℝ≥0 → ℝ => Real.exp (-l * (x (-s).toNNReal - x (-t).toNNReal))) (by fun_prop) (by fun_prop)
    have heq : (fun ω => Real.exp (-l * -(twoPath (path Y ω) (path Xm ω) t - twoPath (path Y ω) (path Xm ω) s))) =ᵐ[P] a * b := by
      filter_upwards [hv s, hv t] with ω h1 h2
      rw [h1, h2, Pi.mul_apply, ha, hb, ← Real.exp_add]
      congr 1
      ring
    refine ⟨(hab.integrable_mul hai hbi).congr heq.symm, ?_⟩
    rw [integral_congr_ae heq]
    refine (hab.integral_mul_eq_mul_integral hai.aestronglyMeasurable hbi.aestronglyMeasurable).trans ?_
    rw [hae, hbe, ← Real.exp_add, NNReal.coe_sub (hpos s t hst), NNReal.coe_sub (hneg s t hst)]
    congr 1
    simp only [Real.coe_toNNReal']
    have h1 : max t 0 - max (-t) 0 = t := by rcases le_total 0 t with h | h <;> simp [h]
    have h2 : max s 0 - max (-s) 0 = s := by rcases le_total 0 s with h | h <;> simp [h]
    linear_combination (h1 - h2) * l ^ p
  have hzero : ∀ᵐ ω ∂P, twoPath (path Y ω) (path Xm ω) 0 = 0 := by
    filter_upwards [hY.zero] with ω h1
    rw [twoPath, ite_eq_left le_rfl, Real.toNNReal_zero]
    exact neg_eq_zero.1 h1
  refine ⟨⟨hSm, hzero, fun n t ht => ?_, fun s t hst => ?_, ?_⟩, fun t => ?_, fun t l hl => ?_⟩
  · have h1 := hYi n (fun i => (t i).toNNReal) fun i j h => hpos _ _ (ht h)
    have h2 := indep_antitone hX.indep (fun i => (-t i).toNNReal) fun i j h => hneg _ _ (ht h)
    have h3 := iIndepFun_add (fun i => (hYm _).sub (hYm _)) (fun i => (hX.meas _).sub (hX.meas _)) h1 h2
      (hind.comp (φ := fun (x : ℝ≥0 → ℝ) (i : Fin n) => x (t i.succ).toNNReal - x (t i.castSucc).toNNReal)
        (ψ := fun (x : ℝ≥0 → ℝ) (i : Fin n) => x (-t i.succ).toNNReal - x (-t i.castSucc).toNNReal) (by fun_prop) (by fun_prop))
    refine h3.congr fun i => ?_
    filter_upwards [hv (t i.succ), hv (t i.castSucc)] with ω h4 h5
    rw [h4, h5]
    show (Y _ ω - Y _ ω) + (Xm _ ω - Xm _ ω) = _
    ring
  · have h0 : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω => Real.exp (-l * -twoPath (path Y ω) (path Xm ω) (t - s))) P ∧
        ∫ ω, Real.exp (-l * -twoPath (path Y ω) (path Xm ω) (t - s)) ∂P = Real.exp ((t - s) * l ^ p) := fun l hl => by
      have h1 := hinc 0 (t - s) (sub_nonneg.2 hst) l hl
      have h2 : (fun ω => Real.exp (-l * -(twoPath (path Y ω) (path Xm ω) (t - s) - twoPath (path Y ω) (path Xm ω) 0)))
          =ᵐ[P] fun ω => Real.exp (-l * -twoPath (path Y ω) (path Xm ω) (t - s)) := by
        filter_upwards [hzero] with ω h3
        rw [h3, sub_zero]
      rw [sub_zero] at h1
      exact ⟨h1.1.congr h2, (integral_congr_ae h2).symm.trans h1.2⟩
    have := identDistrib_of_laplace ((hSm t).sub (hSm s)).neg (hSm (t - s)).neg (fun l hl => (hinc s t hst l hl).1)
      (fun l hl => (h0 l hl).1) fun l hl => (hinc s t hst l hl).2.trans (h0 l hl).2.symm
    have h4 := this.comp measurable_neg
    convert h4 using 1 <;> funext ω <;> simp
  · filter_upwards [hcad] with ω h
    exact twoPath_cadlag h.1 h.2.1
  · rcases lt_trichotomy t 0 with h | h | h
    · filter_upwards [hcad, jump_ae_zero hp hX (-t).toNNReal] with ω h1 h2
      rw [jump_twoPath_neg h1.1 h1.2.1 h, h2, neg_zero]
    · filter_upwards [hcad] with ω h1
      rw [h, jump_twoPath_zero h1.1 h1.2.1 h1.2.2]
    · filter_upwards [hcad, jump_ae_zero hp hY t.toNNReal] with ω h1 h2
      rw [jump_twoPath_pos h1.1 h1.2.1 h]
      exact neg_eq_zero.1 ((jump_neg_fun h1.1 _).symm.trans h2)
  · rw [← hY.laplace t l hl]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [twoPath, NNReal.coe_nonneg, ite_true, Real.toNNReal_coe]
    rfl

end

end MoT.S35S1
