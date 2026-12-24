import MoT.S02CEB

/-!
# 2.coneExc.swap, part C: the densities under the reflection of the sector

`refl θ` maps the sector `0 < arg < θ` to itself, `arg ↦ θ - arg`, so `y^p ↦ -conj (y^p)` for `p = π/θ`: `h`, the entrance density, the
exit density (with both points reflected) and the killed Brownian motion are invariant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Pf.S02_C0
open scoped NNReal ENNReal

namespace MoT.S02CE

lemma refl_refl (θ : ℝ) (y : ℂ) : refl θ (refl θ y) = y := by
  have h := Real.sin_sq_add_cos_sq θ
  apply Complex.ext
  · rw [refl_re, refl_re, refl_im]; linear_combination y.re * h
  · rw [refl_im, refl_re, refl_im]; linear_combination y.im * h

lemma refl_mem {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) {y : ℂ} : refl θ y ∈ Lev.sector θ ↔ y ∈ Lev.sector θ := by
  have h := Real.sin_sq_add_cos_sq θ
  have e : (refl θ y).im * Real.cos θ - (refl θ y).re * Real.sin θ = -y.im := by
    rw [refl_im, refl_re]; linear_combination (-y.im) * h
  rw [mem_sector_iff hθ, mem_sector_iff hθ, e, refl_im]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

lemma measurableSet_sector (θ : ℝ) : MeasurableSet (Lev.sector θ) :=
  (measurableSet_lt measurable_const Complex.measurable_arg).inter (measurableSet_lt Complex.measurable_arg measurable_const)

/-- The points of the closed sector without the vertex. -/
def Cl (θ : ℝ) : Set ℂ := {y | y ≠ 0 ∧ 0 ≤ y.arg ∧ y.arg ≤ θ}

lemma sector_sub (θ : ℝ) : Lev.sector θ ⊆ Cl θ := fun y hy =>
  ⟨by rintro rfl; have := hy.1; simp at this, hy.1.le, hy.2.le⟩

lemma arg_refl {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) {y : ℂ} (hy : y ∈ Cl θ) : (refl θ y).arg = θ - y.arg := by
  obtain ⟨h0, h1, h2⟩ := hy
  have e : refl θ y = (‖y‖ : ℂ) * (Complex.cos ((θ - y.arg : ℝ) : ℂ) + Complex.sin ((θ - y.arg : ℝ) : ℂ) * Complex.I) := by
    have hre := Complex.norm_mul_cos_arg y
    have him := Complex.norm_mul_sin_arg y
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · rw [refl_re, Complex.re_ofReal_mul, Real.cos_sub]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul,
        sub_self, add_zero]
      linear_combination (-Real.cos θ) * hre - Real.sin θ * him
    · rw [refl_im, Complex.im_ofReal_mul, Real.sin_sub]
      simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        zero_add, add_zero]
      linear_combination (-Real.sin θ) * hre + Real.cos θ * him
  rw [e]
  exact Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.2 h0) ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩

lemma cpow_refl {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) {y : ℂ} (hy : y ∈ Cl θ) :
    refl θ y ^ ((Real.pi / θ : ℝ) : ℂ) = -(starRingEnd ℂ) (y ^ ((Real.pi / θ : ℝ) : ℂ)) := by
  have h0' : refl θ y ≠ 0 := fun h => hy.1 ((refl θ).map_eq_zero_iff.1 h)
  have hpt : (θ : ℂ) * ((Real.pi / θ : ℝ) : ℂ) = Real.pi := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hθ.1.ne']
  rw [Complex.cpow_def_of_ne_zero h0', Complex.cpow_def_of_ne_zero hy.1, ← Complex.exp_conj, Complex.log, Complex.log, arg_refl hθ hy,
    (refl θ).norm_map]
  have hcp : (starRingEnd ℂ) ((Real.pi / θ : ℝ) : ℂ) = ((Real.pi / θ : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [← Complex.exp_add_pi_mul_I, map_mul, map_add, map_mul, hcp, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_sub]
  congr 1
  linear_combination Complex.I * hpt

lemma harm_refl {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) {y : ℂ} (hy : y ∈ Cl θ) :
    harm (Real.pi / θ) (refl θ y) = harm (Real.pi / θ) y := by
  have e : Real.pi / θ * (θ - y.arg) = Real.pi - Real.pi / θ * y.arg := by
    rw [mul_sub, div_mul_cancel₀ _ hθ.1.ne']
  rw [harm, harm, arg_refl hθ hy, (refl θ).norm_map, e, Real.sin_pi_sub]

lemma entrance_refl {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (s : ℝ) {y : ℂ} (hy : y ∈ Cl θ) :
    entrance (Real.pi / θ) s (refl θ y) = entrance (Real.pi / θ) s y := by
  rw [entrance, entrance, harm_refl hθ hy, (refl θ).norm_map]

lemma exitDens_refl {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) {ξ y : ℂ} (hξ : ξ ∈ Cl θ) (hy : y ∈ Cl θ) :
    exitDens (Real.pi / θ) (refl θ ξ) (refl θ y) = exitDens (Real.pi / θ) ξ y := by
  have e : ∀ a b : ℂ, ‖-(starRingEnd ℂ) a - -(starRingEnd ℂ) b‖ = ‖a - b‖ := fun a b => by
    rw [show -(starRingEnd ℂ) a - -(starRingEnd ℂ) b = -(starRingEnd ℂ) (a - b) by rw [map_sub]; ring, norm_neg, Complex.norm_conj]
  rw [exitDens, exitDens, harm_refl hθ hy, cpow_refl hθ hy, cpow_refl hθ hξ, e, (refl θ).norm_map]

/-- The reflection of paths as a Borel isomorphism. -/
def reflE (θ : ℝ) : C(ℝ≥0, ℂ) ≃ᵐ C(ℝ≥0, ℂ) where
  toFun := reflC θ
  invFun := reflC θ
  left_inv x := ContinuousMap.ext fun u => refl_refl θ (x u)
  right_inv x := ContinuousMap.ext fun u => refl_refl θ (x u)
  measurable_toFun := measurable_reflC θ
  measurable_invFun := measurable_reflC θ

/-- The killed motion from the reflected point is the reflected killed motion. -/
lemma killedInt_refl {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (t : ℝ≥0) (y : ℂ) (Φ : C(ℝ≥0, ℂ) → ℝ≥0∞) :
    killedInt θ t (refl θ y) Φ = killedInt θ t y (fun x => Φ (reflC θ x)) := by
  have h := lintegral_map_equiv (μ := wienerC) ({w : C(ℝ≥0, ℂ) | ∀ u ≤ t, refl θ y + w u ∈ Lev.sector θ}.indicator
    (fun w => Φ (toC fun u => refl θ y + w (min u t)))) (reflE θ)
  rw [show wienerC.map (reflE θ) = wienerC from map_reflC θ] at h
  rw [killedInt, h, killedInt]
  refine lintegral_congr fun w => ?_
  have e1 : ∀ u, refl θ y + reflC θ w u = refl θ (y + w u) := fun u => by rw [reflC_apply, map_add]
  have e2 : (toC fun u => refl θ y + reflC θ w (min u t)) = reflC θ (toC fun u => y + w (min u t)) := by
    ext u
    rw [toC_apply (f := fun u => refl θ y + reflC θ w (min u t)) (by fun_prop), e1, reflC_apply,
      toC_apply (f := fun u => y + w (min u t)) (by fun_prop)]
  have e3 : reflC θ w ∈ {w : C(ℝ≥0, ℂ) | ∀ u ≤ t, refl θ y + w u ∈ Lev.sector θ} ↔
      w ∈ {w : C(ℝ≥0, ℂ) | ∀ u ≤ t, y + w u ∈ Lev.sector θ} := by
    simp only [mem_ofPred_eq, e1, refl_mem hθ]
  show indicator _ _ (reflC θ w) = _
  by_cases hw : w ∈ {w : C(ℝ≥0, ℂ) | ∀ u ≤ t, y + w u ∈ Lev.sector θ}
  · rw [indicator_of_mem hw, indicator_of_mem (e3.2 hw), e2]
  · rw [indicator_of_notMem hw, indicator_of_notMem fun h => hw (e3.1 h)]

/-- Only paths whose last position is in the sector count. -/
lemma killedInt_congr {θ : ℝ} (t : ℝ≥0) (y : ℂ) {Φ Ψ : C(ℝ≥0, ℂ) → ℝ≥0∞} (h : ∀ x : C(ℝ≥0, ℂ), x t ∈ Lev.sector θ → Φ x = Ψ x) :
    killedInt θ t y Φ = killedInt θ t y Ψ := by
  refine congrArg (fun f => ∫⁻ w, f w ∂wienerC) (indicator_congr fun w hw => h _ ?_)
  rw [toC_apply (f := fun u => y + w (min u t)) (by fun_prop), min_self]
  exact hw t le_rfl

end MoT.S02CE
