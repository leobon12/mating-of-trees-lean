import MoT.LevRecord

/-! # The time integral of the entrance density

`lintegral_entrance` of `MoT.LevRecord`: `∫_0^∞ f_t(y) dt = (2/π) h(y) / |y|^{2p}`, by the substitution `t ↦ 1/t` and the Gamma
integral. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set MoT.Lev
open scoped Real

namespace MoT.Pf.S02_Entr

/-- `∫_0^∞ t^{-p-1} e^{-c/t} dt = c^{-p} Γ(p)`. -/
lemma integral_inv_gamma {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), t ^ (-p - 1) * Real.exp (-c / t) = (1 / c) ^ p * Real.Gamma p := by
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hp hc,
    ← integral_comp_rpow_Ioi (fun t : ℝ => t ^ (-p - 1) * Real.exp (-c / t)) (show (-1 : ℝ) ≠ 0 by norm_num)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  simp only [abs_neg, abs_one, one_mul, smul_eq_mul, Real.rpow_neg_one]
  rw [div_inv_eq_mul, neg_mul, ← mul_assoc, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]
  congr 2
  ring

theorem lintegral_entrance {ρ : ℝ} (hρ : -1 < ρ ∧ ρ < 1) {y : ℂ} (hy : y ∈ sector (angle ρ)) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (entrance (expo ρ) t y) = ENNReal.ofReal (potDens (expo ρ) y) := by
  have hθ0 : 0 < angle ρ := Real.arccos_pos.2 (by linarith [hρ.1])
  have hθπ : angle ρ < π := lt_of_le_of_ne (Real.arccos_le_pi _) fun h => by
    have := Real.arccos_eq_pi.1 h
    linarith [hρ.2]
  set p := expo ρ with hpdef
  have hp : 0 < p := div_pos Real.pi_pos hθ0
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact lt_irrefl (0 : ℝ) (by simpa using hy.1)
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hharm : 0 < harm p y := by
    refine mul_pos (Real.rpow_pos_of_pos hr _) (Real.sin_pos_of_pos_of_lt_pi (mul_pos hp hy.1) ?_)
    calc p * y.arg < p * angle ρ := mul_lt_mul_of_pos_left hy.2 hp
      _ = π := div_mul_cancel₀ _ hθ0.ne'
  have hc : 0 < ‖y‖ ^ 2 / 2 := by positivity
  have hfun : ∀ t : ℝ, entrance p t y
      = bConst p * harm p y * (t ^ (-p - 1) * Real.exp (-(‖y‖ ^ 2 / 2) / t)) := by
    intro t
    have : -‖y‖ ^ 2 / (2 * t) = -(‖y‖ ^ 2 / 2) / t := by ring
    rw [entrance, this]
    ring
  have hval : ∫ t in Ioi (0 : ℝ), entrance p t y = potDens p y := by
    simp only [hfun]
    rw [integral_const_mul, integral_inv_gamma hp hc, one_div_div]
    have h2 : (2 / ‖y‖ ^ 2) ^ p = 2 ^ p / ‖y‖ ^ (2 * p) := by
      rw [Real.div_rpow (by norm_num) (sq_nonneg _), Real.rpow_mul hr.le, Real.rpow_two]
    rw [h2, potDens, bConst, Real.Gamma_add_one hp.ne']
    have hG : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
    have h2p : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hyp : ‖y‖ ^ (2 * p) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    have hπ : π ≠ 0 := Real.pi_ne_zero
    have hp0 : p ≠ 0 := hp.ne'
    field_simp
  have hpos : 0 < potDens p y :=
    div_pos (mul_pos (div_pos two_pos Real.pi_pos) hharm) (Real.rpow_pos_of_pos hr _)
  have hint : Integrable (fun t => entrance p t y) (volume.restrict (Ioi 0)) :=
    Integrable.of_integral_ne_zero (by rw [hval]; exact hpos.ne')
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hb : 0 < bConst p := by
    have := Real.Gamma_pos_of_pos (show 0 < p + 1 by linarith)
    have := Real.rpow_pos_of_pos two_pos p
    rw [bConst]; positivity
  rw [Pi.zero_apply, hfun]
  exact (mul_pos (mul_pos hb hharm) (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _))).le

end MoT.Pf.S02_Entr

#print axioms MoT.Pf.S02_Entr.lintegral_entrance
