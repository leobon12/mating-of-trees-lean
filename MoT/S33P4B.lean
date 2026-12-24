import MoT.S13C0A

/-!
# Piece 33.P4, part B: three facts on real Moebius maps (algebra for part C)
-/

set_option autoImplicit false
noncomputable section

open Set IGBlueprint

namespace MoT.S33P4
/-- A real Moebius map which carries, up to the sign `σ = ±1`, the two rays to the two sides of `x₀`, is `t ↦ (m/l) t + x₀`. -/
theorem mobius_affine {m n k l σ x₀ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hdet : 0 < m * l - n * k)
    (h1 : ∀ t : ℝ, σ * t < 0 → k * t + l ≠ 0 → σ * ((m * t + n) / (k * t + l)) ≤ σ * x₀)
    (h2 : ∀ t : ℝ, 0 < σ * t → k * t + l ≠ 0 → σ * x₀ ≤ σ * ((m * t + n) / (k * t + l))) :
    k = 0 ∧ l ≠ 0 ∧ 0 < m / l ∧ n = x₀ * l := by
  have e1 : ∀ t : ℝ, k * t + l ≠ 0 → ((m - x₀ * k) * t + (n - x₀ * l)) * (k * t + l) =
      ((m * t + n) / (k * t + l) - x₀) * (k * t + l) ^ 2 := fun t hne => by
    have : (m * t + n) / (k * t + l) * (k * t + l) = m * t + n := div_mul_cancel₀ _ hne
    linear_combination (-(k * t + l)) * this
  have h1' : ∀ t < 0, k * t + l ≠ 0 → (m * t + n) / (k * t + l) ≤ x₀ := fun t ht hne => by
    rcases hσ with rfl | rfl
    · have := h1 t (by linarith) hne; linarith
    · have := h2 t (by linarith) hne; linarith
  have h2' : ∀ t > 0, k * t + l ≠ 0 → x₀ ≤ (m * t + n) / (k * t + l) := fun t ht hne => by
    rcases hσ with rfl | rfl
    · have := h2 t (by linarith) hne; linarith
    · have := h1 t (by linarith) hne; linarith
  obtain ⟨g1, g2, g3⟩ := S13C0.mobius_dilation (a := m - x₀ * k) (b := n - x₀ * l) (c := k) (d := l)
    (by linarith [show (m - x₀ * k) * l - (n - x₀ * l) * k = m * l - n * k by ring])
    (fun t ht => by
      by_cases hne : k * t + l = 0
      · rw [hne, mul_zero]
      rw [e1 t hne]; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (h1' t ht hne)) (sq_nonneg _))
    (fun t ht => by
      by_cases hne : k * t + l = 0
      · rw [hne, mul_zero]
      rw [e1 t hne]; exact mul_nonneg (sub_nonneg.2 (h2' t ht hne)) (sq_nonneg _))
  rw [g2, mul_zero, sub_zero] at g3
  exact ⟨g2, fun h0 => by simp [h0] at g3, g3, sub_eq_zero.1 g1⟩

/-- The inverse of a real Moebius map. -/
theorem mobius_inv {m n k l x : ℝ} (hdet : 0 < m * l - n * k) (hx : m - k * x ≠ 0) :
    k * ((l * x - n) / (m - k * x)) + l ≠ 0 ∧
      (m * ((l * x - n) / (m - k * x)) + n) / (k * ((l * x - n) / (m - k * x)) + l) = x := by
  have h1 : (l * x - n) / (m - k * x) * (m - k * x) = l * x - n := div_mul_cancel₀ _ hx
  set T := (l * x - n) / (m - k * x)
  have h2 : (k * T + l) * (m - k * x) = m * l - n * k := by linear_combination k * h1
  have h3 : k * T + l ≠ 0 := fun h0 => by rw [h0, zero_mul] at h2; exact hdet.ne h2
  refine ⟨h3, (div_eq_iff h3).2 (mul_right_cancel₀ hx ?_)⟩
  linear_combination (m - x * k) * h1

theorem mobius_sign {m n k l t : ℝ} (hdet : 0 < m * l - n * k) (hne : k * t + l ≠ 0) :
    ∃ q > 0, (l * ((m * t + n) / (k * t + l)) - n) * (m - k * ((m * t + n) / (k * t + l))) = q * t := by
  have h1 : (m * t + n) / (k * t + l) * (k * t + l) = m * t + n := div_mul_cancel₀ _ hne
  set x := (m * t + n) / (k * t + l)
  have h2 : l * x - n = t * ((m * l - n * k) / (k * t + l)) := by
    rw [show t * ((m * l - n * k) / (k * t + l)) = t * (m * l - n * k) / (k * t + l) from (mul_div_assoc _ _ _).symm, eq_div_iff hne]
    linear_combination l * h1
  have h3 : m - k * x = (m * l - n * k) / (k * t + l) := by
    rw [eq_div_iff hne]; linear_combination -k * h1
  refine ⟨((m * l - n * k) / (k * t + l)) ^ 2, ?_, by rw [h2, h3]; ring⟩
  have := div_ne_zero hdet.ne' hne
  positivity
end MoT.S33P4
