import MoT.Pf.S24_N7

/-!
# 24.N8, part D: shift invariance for every slope

`e^{-αu} du` times the path `u + √2 w - α|·|` is invariant under shifts for every real `α` (24.N7 (b) is the case `α > 0`; the proof is the same). In
24.N8 the slope is `α = a - γ/2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S24N8A

open MoT.Anc MoT.Pf.S24_N7

/-- `e^{-αu} du`. -/
def eL (α : ℝ) : Measure ℝ := volume.withDensity fun u => ENNReal.ofReal (Real.exp (-(α * u)))

instance (α : ℝ) : SFinite (eL α) := by unfold eL; infer_instance

theorem lint_eL (α : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) : ∫⁻ u, f u ∂eL α = ∫⁻ u, ENNReal.ofReal (Real.exp (-(α * u))) * f u := by
  unfold eL
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]; rfl

/-- A translation. -/
theorem eL_add (α c : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f (u + c) ∂eL α = ENNReal.ofReal (Real.exp (α * c)) * ∫⁻ u, f u ∂eL α := by
  have h1 : Measurable fun u => f (u + c) := hf.comp (measurable_add_const c)
  rw [lint_eL α h1, lint_eL α hf, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right_eq_self (μ := volume) (fun u => ENNReal.ofReal (Real.exp (α * c)) * (ENNReal.ofReal (Real.exp (-(α * u))) * f u)) c]
  refine lintegral_congr fun u => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3; ring

/-- The lifted law for the slope `α`. -/
def lam (α : ℝ) : Measure C(ℝ, ℝ) := ((eL α).prod muW).map (chi (tri α))

theorem lint_lam (α : ℝ) {F : C(ℝ, ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ X, F X ∂lam α = ∫⁻ w, ∫⁻ u, F (chi (tri α) (u, w)) ∂eL α ∂muW := by
  have h : Measurable fun p => F (chi (tri α) p) := hF.comp (meas_chi _)
  unfold lam
  rw [lintegral_map hF (meas_chi _), lintegral_prod_symm _ h.aemeasurable]

theorem lam_shift_pos (α s : ℝ) (hs : 0 ≤ s) {F : C(ℝ, ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ X, F (shiftC s X) ∂lam α = ∫⁻ X, F X ∂lam α := by
  have hr : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  set β : ℝ := α * √2 with hβ
  -- the increments after `s`, from the value `u` at `s`
  let Φ : ℝ × C(ℝ, ℝ) → C(ℝ, ℝ) := fun p => ⟨fun t => p.1 + √2 * (p.2 (t + s) - p.2 s) - α * |t + s| + α * s, by fun_prop⟩
  have mΦ : Measurable Φ := by
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    exact ((measurable_fst.add ((((continuous_eval_const (t + s)).measurable.comp measurable_snd).sub
      ((continuous_eval_const s).measurable.comp measurable_snd)).const_mul _)).sub_const _).add_const _
  have mK : Measurable fun w => ∫⁻ u, F (Φ (u, w)) ∂eL α := (hF.comp mΦ).lintegral_prod_left'
  have md : Measurable fun w : C(ℝ, ℝ) => ENNReal.ofReal (Real.exp (β * w s - β ^ 2 * s / 2)) :=
    (((continuous_eval_const s).measurable.const_mul β).sub_const _).exp.ennreal_ofReal
  have e1 : ∀ w, ∫⁻ u, F (shiftC s (chi (tri α) (u, w))) ∂eL α =
      ENNReal.ofReal (Real.exp (β * w s - β ^ 2 * s / 2)) * ∫⁻ u, F (Φ (u, w)) ∂eL α := fun w => by
    have h := eL_add α (√2 * w s - α * s) (f := fun u => F (Φ (u, w))) (hF.comp (mΦ.comp measurable_prodMk_right))
    have e : α * (√2 * w s - α * s) = β * w s - β ^ 2 * s / 2 := by rw [hβ]; linear_combination (α ^ 2 * s / 2) * hr
    rw [e] at h
    rw [← h]
    refine lintegral_congr fun u => congrArg F ?_
    ext t
    show u + √2 * w (t + s) + -(α * |t + s|) = u + (√2 * w s - α * s) + √2 * (w (t + s) - w s) - α * |t + s| + α * s
    ring
  have e2 : ∀ (u : ℝ) (w : C(ℝ, ℝ)), Φ (u, driftPos β s w) = chi (tri α) (u, incr s w) := fun u w => by
    ext t
    show u + √2 * ((w (t + s) + β * min (max (t + s) 0) s) - (w s + β * min (max s 0) s)) - α * |t + s| + α * s =
      u + √2 * (w (t + s) - w s) + -(α * |t|)
    rw [max_eq_left hs, min_self, hβ]
    linear_combination (α * (min (max (t + s) 0) s - s)) * hr + α * tri_id t s hs
  have mC : Measurable fun w => ∫⁻ u, F (chi (tri α) (u, w)) ∂eL α := (hF.comp (meas_chi _)).lintegral_prod_left'
  have hFs : Measurable fun X => F (shiftC s X) := hF.comp (meas_shiftC s)
  rw [lint_lam α hFs, lint_lam α hF]
  simp only [e1]
  have h3 := (lintegral_withDensity_eq_lintegral_mul muW md mK).symm
  refine h3.trans ?_
  rw [muW_driftPos β s hs, lintegral_map mK (meas_driftPos β s)]
  simp only [e2]
  rw [← lintegral_map mC (meas_incr s), muW_incr]

theorem lam_shift (α s : ℝ) {F : C(ℝ, ℝ) → ℝ≥0∞} (hF : Measurable F) : ∫⁻ X, F (shiftC s X) ∂lam α = ∫⁻ X, F X ∂lam α := by
  rcases le_or_gt 0 s with h | h
  · exact lam_shift_pos α s h hF
  · have hFs : Measurable fun X => F (shiftC s X) := hF.comp (meas_shiftC s)
    have h1 := lam_shift_pos α (-s) (by linarith) hFs
    rw [← h1]
    refine lintegral_congr fun X => congrArg F ?_
    ext t
    show X (t + s + -s) = X t
    rw [add_neg_cancel_right]

end MoT.S24N8A
