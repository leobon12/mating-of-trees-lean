import MoT.Num.N23_C3Def

/-! # The flow of the tilted angle: order and contraction -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Real

namespace MoT.N23

/-- `y ↦ cot y + y` does not increase on `(0,π)`. -/
private theorem cot_add_antitone : AntitoneOn (fun y => Real.cos y / Real.sin y + y) (Ioo 0 π) := by
  have hd : ∀ y ∈ Ioo (0 : ℝ) π, HasDerivAt (fun y => Real.cos y / Real.sin y + y)
      ((-Real.sin y * Real.sin y - Real.cos y * Real.cos y) / Real.sin y ^ 2 + 1) y := by
    intro y hy
    exact ((Real.hasDerivAt_cos y).div (Real.hasDerivAt_sin y) (Real.sin_pos_of_mem_Ioo hy).ne').add (hasDerivAt_id y)
  refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 π) (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => ?_) (fun y hy => ?_) <;> rw [interior_Ioo] at hy
  · exact (hd y hy).differentiableAt.differentiableWithinAt
  · rw [(hd y hy).deriv]
    have h0 := Real.sin_pos_of_mem_Ioo hy
    have h2 : (0 : ℝ) < Real.sin y ^ 2 := by positivity
    rw [div_add_one h2.ne']
    refine div_nonpos_of_nonpos_of_nonneg ?_ h2.le
    nlinarith [Real.sin_sq_add_cos_sq y, Real.sin_sq_le_one y]

private theorem cot_diff {a b : ℝ} (ha : a ∈ Ioo 0 π) (hb : b ∈ Ioo 0 π) :
    (b - a) * (Real.cot b - Real.cot a) ≤ -(b - a) ^ 2 := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  rcases le_total a b with h | h
  · have := cot_add_antitone ha hb h
    simp only at this
    nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 h)]
  · have := cot_add_antitone hb ha h
    simp only at this
    nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 h)]

/-- **The flow is monotone in its start and contracts.** Two tilted angles driven by the same path keep their order, and their
difference decays at rate `4/κ`. -/
theorem tiltEq_mono {κ : ℝ} (hκ : 0 < κ) (W θ θ' : ℝ≥0 → ℝ) (h : TiltEq κ W θ) (h' : TiltEq κ W θ') (h0 : θ 0 ≤ θ' 0)
    (s : ℝ≥0) : θ s ≤ θ' s ∧ θ' s - θ s ≤ Real.exp (-(4 / κ) * s) * (θ' 0 - θ 0) := by
  set k : ℝ := 4 / κ with hk
  have hk0 : 0 < k := by positivity
  have hcont : ∀ φ : ℝ≥0 → ℝ, Continuous φ → (∀ t, φ t ∈ Ioo 0 π) →
      Continuous fun u : ℝ => Real.cot (φ u.toNNReal) := by
    intro φ hφ hm
    simp only [Real.cot_eq_cos_div_sin]
    have hc : Continuous fun u : ℝ => φ u.toNNReal := hφ.comp continuous_real_toNNReal
    exact (Real.continuous_cos.comp hc).div (Real.continuous_sin.comp hc)
      fun u => (Real.sin_pos_of_mem_Ioo (hm _)).ne'
  have c1 := hcont θ h.1 h.2.1
  have c2 := hcont θ' h'.1 h'.2.1
  set g : ℝ → ℝ := fun t => (θ' 0 - θ 0) +
    k * ∫ u in (0 : ℝ)..t, (Real.cot (θ' u.toNNReal) - Real.cot (θ u.toNNReal)) with hg
  have hgD : ∀ t : ℝ, HasDerivAt g (k * (Real.cot (θ' t.toNNReal) - Real.cot (θ t.toNNReal))) t := fun t =>
    (((c2.sub c1).integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul k).const_add _
  have hgθ : ∀ t : ℝ, 0 ≤ t → g t = θ' t.toNNReal - θ t.toNNReal := by
    intro t ht
    have e1 := h.2.2 t.toNNReal
    have e2 := h'.2.2 t.toNNReal
    rw [Real.coe_toNNReal t ht] at e1 e2
    simp only [hg]
    rw [intervalIntegral.integral_sub (c2.intervalIntegrable _ _) (c1.intervalIntegrable _ _), e1, e2]
    ring
  have hanti : AntitoneOn (fun t => Real.exp (2 * k * t) * g t ^ 2) (Ici 0) := by
    have hd : ∀ t : ℝ, HasDerivAt (fun t => Real.exp (2 * k * t) * g t ^ 2)
        (Real.exp (2 * k * t) * (2 * k * 1) * g t ^ 2 + Real.exp (2 * k * t) *
          (((2 : ℕ) : ℝ) * g t ^ (2 - 1) * (k * (Real.cot (θ' t.toNNReal) - Real.cot (θ t.toNNReal))))) t :=
      fun t => (((hasDerivAt_id t).const_mul (2 * k)).exp).mul ((hgD t).pow 2)
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    have hc := cot_diff (h.2.1 t.toNNReal) (h'.2.1 t.toNNReal)
    rw [← hgθ t (le_of_lt ht)] at hc
    have := mul_le_mul_of_nonneg_left hc (mul_nonneg (Real.exp_pos (2 * k * t)).le (by positivity : (0 : ℝ) ≤ 2 * k))
    simp only [Nat.cast_ofNat, pow_one, Nat.add_one_sub_one]
    nlinarith [this]
  have hg0 : g 0 = θ' 0 - θ 0 := by simp [hg]
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hgs : g s = θ' s - θ s := by rw [hgθ _ hs0, Real.toNNReal_coe]
  have hpos : 0 ≤ g s := by
    by_contra hneg
    have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hgD t).continuousAt
    obtain ⟨t, ht, ht0⟩ : ∃ t ∈ Icc (0 : ℝ) s, g t = 0 :=
      intermediate_value_Icc' hs0 hgc.continuousOn ⟨(not_le.1 hneg).le, by rw [hg0]; linarith⟩
    have := hanti ht.1 hs0 ht.2
    simp only [ht0] at this
    have h2 : 0 < Real.exp (2 * k * s) * g s ^ 2 :=
      mul_pos (Real.exp_pos _) (sq_pos_of_neg (not_le.1 hneg))
    nlinarith
  refine ⟨by linarith, ?_⟩
  rw [← hgs]
  have hle := hanti (self_mem_Ici) hs0 hs0
  simp only [mul_zero, Real.exp_zero, one_mul] at hle
  have hsq : g s ^ 2 ≤ (Real.exp (-k * s) * (θ' 0 - θ 0)) ^ 2 := by
    have e : Real.exp (-k * s) ^ 2 * Real.exp (2 * k * s) = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      rw [show -k * (s : ℝ) + -k * s + 2 * k * s = 0 by ring, Real.exp_zero]
    have := mul_le_mul_of_nonneg_left hle (sq_nonneg (Real.exp (-k * s)))
    rw [← mul_assoc, e, one_mul] at this
    rw [mul_pow, ← hg0]; exact this
  have h3 : 0 ≤ Real.exp (-k * s) * (θ' 0 - θ 0) := mul_nonneg (Real.exp_pos _).le (by linarith)
  exact (sq_le_sq₀ hpos h3).1 hsq

end MoT.N23
