import MoT.S24N8AG

/-!
# 24.N8 (a), (b): the bead seen from a point of its lower bank (text 35-tagfield, Lemma 24.4; (c) and N8)

* `n7_bead` (24.N7 (c), in `S24N8AC`): the radial part of the bead measure times Lebesgue measure of the shift is the lifted measure `Λ_a`.
* `S24N8A.n8_rooted` (24.N8 (a)). The constant is `1/a`.

The proof is shorter than the plan. The right side with its factor does not depend on `v`: this is an identity for each `v` (`right_eq`), from the
shift invariance of the lifted law with the slope `a - γ/2`. So the constancy for almost every `v` and the continuity in `v` are not needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S24N8A

open MoT.Anc MoT.S04B2 MoT.Pf.S24_N7 MoT.Sec24N8

variable {γ : ℝ}

/-- The mean over the path, as a function of the constant and the place of the mark. -/
def mn (γ a : ℝ) (F : HField → ℝ≥0∞) (q : ℝ × ℝ) : ℝ≥0∞ := ∫⁻ w, psi γ F (pv γ a q.2 q.1 w) ∂muW

theorem measurable_mn {F : HField → ℝ≥0∞} (hF : Measurable F) (γ a : ℝ) : Measurable (mn γ a F) := by
  have h : Measurable fun p : (ℝ × ℝ) × C(ℝ, ℝ) => pv γ a p.1.2 p.1.1 p.2 := by
    refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
    have hc : Continuous fun p : (ℝ × ℝ) × C(ℝ, ℝ) =>
        p.1.1 + √2 * p.2 (x + p.1.2) + -((a - γ / 2) * |x + p.1.2|) + (γ / 2 * p.1.2 - γ / 2 * |x|) := by fun_prop
    exact hc.measurable
  exact ((measurable_psi hF γ).comp h).lintegral_prod_right'

theorem lint_expLift {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f u ∂expLift a = ENNReal.ofReal a⁻¹ * ∫⁻ u, ENNReal.ofReal (Real.exp (-(a * u))) * f u := by
  have hd : Measurable fun u : ℝ => ENNReal.ofReal (a⁻¹ * Real.exp (-(a * u))) := by fun_prop
  unfold expLift
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hf, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  show ENNReal.ofReal (a⁻¹ * Real.exp (-(a * u))) * f u = _
  rw [ENNReal.ofReal_mul (inv_pos.2 ha).le, mul_assoc]

theorem unit_mass : ∫⁻ x in Ico 1 (Real.exp 1), ENNReal.ofReal (Real.exp (-Real.log x)) = 1 := by
  have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have e : ∀ x ∈ Ico 1 (Real.exp 1), ENNReal.ofReal (Real.exp (-Real.log x)) = ENNReal.ofReal x⁻¹ := fun x hx => by
    rw [Real.exp_neg, Real.exp_log (lt_of_lt_of_le one_pos hx.1)]
  have hi : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 1 (Real.exp 1) :=
    intervalIntegral.intervalIntegrable_inv (fun x hx => by rw [uIcc_of_le h1] at hx; linarith [hx.1]) continuousOn_id
  rw [setLIntegral_congr_fun measurableSet_Ico e, setLIntegral_congr Ico_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h1).1 hi)
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => (inv_pos.2 (one_pos.trans hx.1)).le),
    ← intervalIntegral.integral_of_le h1, integral_inv_of_pos one_pos (Real.exp_pos 1), div_one, Real.log_exp, ENNReal.ofReal_one]

/-- The left side is `1/a` times the quantity of `right_eq`. -/
theorem left_final (hγ : γ ∈ Ioo 0 2) {a : ℝ} (ha : 0 < a) {F : HField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, ∫⁻ t in Ioi (0 : ℝ), F (seen γ t h) ∂qLen γ h ∂beadMeasure γ a =
      ENNReal.ofReal a⁻¹ * ∫⁻ X, psi γ F (tw (γ / 2) 0 X) ∂lam (a - γ / 2) := by
  have mJ := measurable_J hF γ
  have m1 : Measurable fun p : C(ℝ, ℝ) × HField => J γ F (fl γ p) := mJ.comp (measurable_fl γ)
  have m2 : Measurable fun X => ∫⁻ Y, J γ F (fl γ (X, Y)) ∂Lt := m1.lintegral_prod_right'
  have m3 : Measurable fun p => ∫⁻ Y, J γ F (fl γ (chi (tri a) p, Y)) ∂Lt := m2.comp (meas_chi _)
  have mM := measurable_mn hF γ a
  let W : ℝ → ℝ → ℝ≥0∞ := fun u x =>
    ENNReal.ofReal (Real.exp (γ / 2 * u + (γ / 2 * (γ / 2 - a) * Real.log x - Real.log x))) * mn γ a F (u, Real.log x)
  have mW : Measurable fun q : ℝ × ℝ => W q.1 q.2 := by
    have hl : Measurable fun q : ℝ × ℝ => Real.log q.2 := Real.measurable_log.comp measurable_snd
    exact (((measurable_fst.const_mul _).add ((hl.const_mul _).sub hl)).exp.ennreal_ofReal).mul (mM.comp (measurable_fst.prodMk hl))
  have inner : ∀ u, ∫⁻ w, ∫⁻ Y, J γ F (fl γ (chi (tri a) (u, w), Y)) ∂Lt ∂muW = ∫⁻ x in Ico 1 (Real.exp 1), W u x := fun u => by
    have mΦ : Measurable fun G : HField => J γ F (G + regular hWin (mu γ a u)) := mJ.comp (Lib.N25_2.measurable_add_fld _)
    have m4 : Measurable fun q : C(ℝ, ℝ) × HField => J γ F (fl γ (chi (tri a) (u, q.1), q.2)) :=
      m1.comp (((meas_chi _).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
    have h1 := camp_one hγ a u hF
    simp only [mean_eq γ a _ u hF] at h1
    refine Eq.trans ?_ h1
    rw [law_frl mΦ, ← lintegral_prod _ m4.aemeasurable]
    exact lintegral_congr fun q => congrArg (J γ F) (fl_frl γ a u q.1 q.2)
  have mI : Measurable fun u => ∫⁻ x in Ico 1 (Real.exp 1), W u x := mW.lintegral_prod_right'
  have mE : Measurable fun u : ℝ => ENNReal.ofReal (Real.exp (-(a * u))) := by fun_prop
  rw [left_eq hγ ha hF, liftLaw_eq, lintegral_map m2 (meas_chi _), lintegral_prod _ m3.aemeasurable]
  simp only [inner]
  rw [lint_expLift ha mI]
  congr 1
  have p1 : ∀ u, ENNReal.ofReal (Real.exp (-(a * u))) * ∫⁻ x in Ico 1 (Real.exp 1), W u x =
      ∫⁻ x in Ico 1 (Real.exp 1), ENNReal.ofReal (Real.exp (-(a * u))) * W u x := fun u => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  have m5 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(a * q.1))) * W q.1 q.2 := (mE.comp measurable_fst).mul mW
  simp only [p1]
  rw [lintegral_lintegral_swap m5.aemeasurable]
  set R := ∫⁻ X, psi γ F (tw (γ / 2) 0 X) ∂lam (a - γ / 2) with hR
  have p2 : ∀ x : ℝ, ∫⁻ u, ENNReal.ofReal (Real.exp (-(a * u))) * W u x = ENNReal.ofReal (Real.exp (-Real.log x)) * R := fun x => by
    have h1 := right_eq γ a (Real.log x) hF
    rw [← hR] at h1
    unfold right at h1
    simp only [mean_eq γ a _ _ hF] at h1
    have h2 : ENNReal.ofReal (Real.exp (-Real.log x)) * R = ENNReal.ofReal (Real.exp (γ / 2 * (γ / 2 - a) * Real.log x - Real.log x)) *
        (ENNReal.ofReal (Real.exp (γ / 2 * (a - γ / 2) * Real.log x)) * R) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 3; ring
    rw [h2, ← h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun u => ?_
    show _ * (_ * mn γ a F (u, Real.log x)) = _ * (_ * mn γ a F (u, Real.log x))
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      ← Real.exp_add]
    congr 3; ring
  simp only [p2]
  have m6 : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-Real.log x)) := Real.measurable_log.neg.exp.ennreal_ofReal
  rw [lintegral_mul_const _ m6, unit_mass, one_mul]

open scoped Classical in
/-- **24.N8 (a), (b)** (Lemma 24.4), with the constant `1/a`. -/
theorem n8_rooted : ∀ (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (a : ℝ) (ha : 0 < a),
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧ ∀ v : ℝ, 0 ≤ v → ∀ F : HField → ℝ≥0∞, Measurable F →
      ∫⁻ h, ∫⁻ t in Ioi (0 : ℝ), F (seen γ t h) ∂qLen γ h ∂beadMeasure γ a =
        C * ENNReal.ofReal (Real.exp (γ / 2 * (γ / 2 - a) * v)) *
          ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((γ / 2 - a) * u)) *
            ∫⁻ p, F (seen γ (Real.exp v) (MoT.Sec24N8.rooted γ a v u p)) ∂fieldSample hWin latH := by
  intro γ hγ a ha
  refine ⟨ENNReal.ofReal a⁻¹, by simpa using ha, ENNReal.ofReal_ne_top, fun v _ F hF => ?_⟩
  rw [left_final hγ ha hF, mul_assoc]
  congr 1
  have h := right_eq γ a v hF
  unfold right at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    show γ / 2 * (γ / 2 - a) * v + γ / 2 * (a - γ / 2) * v = 0 by ring, Real.exp_zero, ENNReal.ofReal_one, one_mul]

end MoT.S24N8A
