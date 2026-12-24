import Mathlib

/-!
# 24.N12, part B: the substitution `W = e^{bu} x`

`subst`: `∫ e^{du} e^{-e^{bu} x} g(u) du = b⁻¹ x^{-λ} ∫_{W > 0} W^{λ-1} e^{-W} g(b⁻¹ log (W/x)) dW`, `d = b λ`.
`gamma_mass`: the density of `W` has a finite mass, not zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Real

namespace MoT.S24N12

theorem gamma_mass {l : ℝ} (hl : 0 < l) : 0 < ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (l - 1) * Real.exp (-w)) ∧
    ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (l - 1) * Real.exp (-w)) < ⊤ := by
  have h1 : IntegrableOn (fun w : ℝ => w ^ (l - 1) * Real.exp (-w)) (Ioi 0) :=
    (Real.GammaIntegral_convergent hl).congr_fun (fun w _ => mul_comm _ _) measurableSet_Ioi
  have h2 : ∫ w in Ioi (0 : ℝ), w ^ (l - 1) * Real.exp (-w) = Real.Gamma l := by
    rw [Real.Gamma_eq_integral hl]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => mul_comm _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal h1, h2]
  · exact ⟨ENNReal.ofReal_pos.2 (Real.Gamma_pos_of_pos hl), ENNReal.ofReal_lt_top⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have : (0 : ℝ) < w := hw
    show 0 ≤ w ^ (l - 1) * Real.exp (-w)
    positivity

theorem subst {b l x : ℝ} (hb : 0 < b) (hx : 0 < x) (g : ℝ → ℝ≥0∞) :
    ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (b * l * u)) * (ENNReal.ofReal (Real.exp (-(Real.exp (b * u) * x))) * g u) =
      ENNReal.ofReal (b⁻¹ * x ^ (-l)) *
        ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (l - 1) * Real.exp (-w)) * g (b⁻¹ * Real.log (w / x)) := by
  set f : ℝ → ℝ := fun u => Real.exp (b * u) * x with hf
  have himg : f '' univ = Ioi 0 := by
    ext w
    simp only [image_univ, mem_range, mem_Ioi]
    constructor
    · rintro ⟨u, rfl⟩; positivity
    · intro hw
      refine ⟨b⁻¹ * Real.log (w / x), ?_⟩
      simp only [hf]
      rw [mul_inv_cancel_left₀ hb.ne', Real.exp_log (div_pos hw hx), div_mul_cancel₀ _ hx.ne']
  have hinj : InjOn f univ := fun u _ v _ h => by
    have h1 := Real.exp_injective (mul_right_cancel₀ hx.ne' h)
    exact mul_left_cancel₀ hb.ne' h1
  have hd : ∀ u ∈ (univ : Set ℝ), HasDerivWithinAt f (Real.exp (b * u) * b * x) univ u := fun u _ => by
    have h1 : HasDerivAt (fun u : ℝ => b * u) b u := by simpa using (hasDerivAt_id u).const_mul b
    exact (h1.exp.mul_const x).hasDerivWithinAt
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hd hinj, Measure.restrict_univ,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  have hE : 0 < Real.exp (b * u) := Real.exp_pos _
  have e1 : b⁻¹ * Real.log (f u / x) = u := by
    simp only [hf]
    rw [mul_div_cancel_right₀ _ hx.ne', Real.log_exp, inv_mul_cancel_left₀ hb.ne']
  have e2 : Real.exp (b * l * u) = b⁻¹ * x ^ (-l) * (|Real.exp (b * u) * b * x| * f u ^ (l - 1)) := by
    have h3 : Real.exp (b * l * u) = Real.exp (b * u) ^ l := by rw [← Real.exp_mul]; congr 1; ring
    rw [abs_of_pos (by positivity), h3]
    simp only [hf]
    rw [Real.mul_rpow hE.le hx.le, Real.rpow_sub_one hE.ne', Real.rpow_sub_one hx.ne', Real.rpow_neg hx.le]
    have := (Real.rpow_pos_of_pos hx l).ne'
    field_simp
  have k1 : ENNReal.ofReal (Real.exp (b * l * u)) * ENNReal.ofReal (Real.exp (-(Real.exp (b * u) * x))) =
      ENNReal.ofReal (b⁻¹ * x ^ (-l)) * (ENNReal.ofReal |Real.exp (b * u) * b * x| * ENNReal.ofReal (f u ^ (l - 1) * Real.exp (-f u))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity), e2]
    congr 1
    simp only [hf]
    ring
  rw [e1, ← mul_assoc, k1]
  ring

end MoT.S24N12
