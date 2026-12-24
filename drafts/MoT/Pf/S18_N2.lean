import IGBlueprint.Chordal
import Mathlib.Tactic

/-!
# N18.2: arithmetic of the height lattice

`P = (4 - k) λ`; heights of one colour differ by `P ℤ`, of different colours by `P / 2 + P ℤ`. The window of admissible
differences is `(-P / 2, k λ / 2)`.
-/

set_option autoImplicit false

open Set

namespace MoT.Pf.S18_N2

/-- No integer lies strictly between `a` and `a + 1`. -/
theorem no_int_between {n m : ℤ} (h1 : (m : ℝ) < n) (h2 : (n : ℝ) < m + 1) : False := by
  have a : m < n := by exact_mod_cast h1
  have b : n < m + 1 := by exact_mod_cast h2
  omega

theorem n18_2 (k lam : ℝ) (hk : k ∈ Ioo 0 4) (hl : 0 < lam) :
    (∀ n : ℤ, (n : ℝ) * ((4 - k) * lam) ∉ Ioo (-((4 - k) * lam) / 2) 0 ∧
      (4 - k) * lam / 2 + n * ((4 - k) * lam) ∉ Ioo (-((4 - k) * lam) / 2) 0) ∧
    (k ≤ 2 → ∀ n : ℤ, (4 - k) * lam / 2 + n * ((4 - k) * lam) ∉ Ioo (-((4 - k) * lam) / 2) (k * lam / 2)) ∧
    (k ≤ 8 / 3 → ∀ n : ℤ, (n : ℝ) * ((4 - k) * lam) ∈ Ioo (-((4 - k) * lam) / 2) (k * lam / 2) → n = 0) := by
  set P : ℝ := (4 - k) * lam with hP
  have hP0 : 0 < P := mul_pos (by linarith [hk.2]) hl
  have low : ∀ x : ℝ, -P / 2 < x * P → -(1 / 2) < x := fun x h =>
    lt_of_mul_lt_mul_right (by linarith : -(1 / 2) * P < x * P) hP0.le
  have up : ∀ x : ℝ, x * P < 0 → x < 0 := fun x h =>
    lt_of_mul_lt_mul_right (by rwa [zero_mul]) hP0.le
  have half : ∀ x : ℝ, P / 2 + x * P = (1 / 2 + x) * P := fun x => by ring
  refine ⟨fun n => ⟨fun h => ?_, fun h => ?_⟩, fun h2 n h => ?_, fun h83 n h => ?_⟩
  · have a := low _ h.1
    have b := up _ h.2
    refine no_int_between (n := n) (m := -1) ?_ ?_ <;> push_cast <;> linarith
  · rw [half] at h
    have a := low _ h.1
    have b := up _ h.2
    refine no_int_between (n := n) (m := -1) ?_ ?_ <;> push_cast <;> linarith
  · have a : -(1 / 2) < 1 / 2 + (n : ℝ) := low _ (half (n : ℝ) ▸ h.1)
    have hn : 0 ≤ n := by
      have : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith
      have : (-1 : ℤ) < n := by exact_mod_cast this
      omega
    have hge : P / 2 ≤ P / 2 + n * P :=
      le_add_of_nonneg_right (mul_nonneg (by exact_mod_cast hn) hP0.le)
    have hw : k * lam / 2 ≤ P / 2 := by
      have : 0 ≤ (2 - k) * lam := mul_nonneg (by linarith) hl.le
      rw [hP]; linarith
    exact absurd h.2 (not_lt.2 (hw.trans hge))
  · have a := low _ h.1
    have hn : 0 ≤ n := by
      have : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith
      have : (-1 : ℤ) < n := by exact_mod_cast this
      omega
    rcases hn.eq_or_lt with rfl | hn
    · rfl
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hge : P ≤ n * P := le_mul_of_one_le_left hP0.le h1
    have hw : k * lam / 2 ≤ P := by
      have : 0 ≤ (8 / 3 - k) * lam := mul_nonneg (by linarith) hl.le
      rw [hP]; linarith
    exact absurd h.2 (not_lt.2 (hw.trans hge))

/-- The period of the library is this `P`, at the height `λ = π / √k` of the flow lines. -/
theorem n18_2_period (k : ℝ) (hk : k ∈ Ioo 0 4) :
    IGBlueprint.period k = (4 - k) * IGBlueprint.lam k ∧ 0 < IGBlueprint.lam k := by
  have h0 : 0 < √k := Real.sqrt_pos.2 hk.1
  have h2 : √k ^ 2 = k := Real.sq_sqrt hk.1.le
  unfold IGBlueprint.period IGBlueprint.chi IGBlueprint.lam QuantumZipper.chiC InteractingSLE.sleLambda
  refine ⟨?_, by positivity⟩
  field_simp
  rw [h2]
  ring

end MoT.Pf.S18_N2
