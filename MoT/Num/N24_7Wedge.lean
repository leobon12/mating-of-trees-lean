import MoT.Num.N24_7Coord

/-!
# 24.7: one wedge in the local coordinate

`W a b ρ τ = a + b (τ + i (ρ - |τ|))` with `a` near `0` and `b` near `1`: a broken line with one corner. It meets the bank exactly twice, once on each leg.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint

namespace MoT.Num.N24_7

def W (a b : ℂ) (ρ τ : ℝ) : ℂ := a + b * ⟨τ, ρ - |τ|⟩

/-- A quadratic function, concave, positive at `0`, negative at `L`: one zero on the right half-line. -/
theorem quad {A B C L : ℝ} {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ t → f t = A * t ^ 2 + B * t + C) (hA : A ≤ 0) (hC : 0 < C) (hL : 0 < L) (h : f L < 0) :
    ∃ t₀ ∈ Ioo 0 L, f t₀ = 0 ∧ (∀ t, 0 ≤ t → t < t₀ → 0 < f t) ∧ ∀ t, t₀ < t → f t < 0 := by
  have hc : ContinuousOn f (Icc 0 L) := (show Continuous fun t : ℝ => A * t ^ 2 + B * t + C by fun_prop).continuousOn.congr fun t ht => hf t ht.1
  have f0 : f 0 = C := by rw [hf 0 le_rfl]; ring
  obtain ⟨t₀, ht, h0⟩ := intermediate_value_Icc' hL.le hc (show (0 : ℝ) ∈ Icc (f L) (f 0) from ⟨h.le, by rw [f0]; exact hC.le⟩)
  have p0 : 0 < t₀ := lt_of_le_of_ne ht.1 fun k => by rw [← k, f0] at h0; exact hC.ne' h0
  refine ⟨t₀, ⟨p0, lt_of_le_of_ne ht.2 fun k => by rw [k] at h0; exact h.ne h0⟩, h0, fun t t0 t1 => ?_, fun t t1 => ?_⟩
  · rw [hf _ p0.le] at h0
    rw [hf t t0]
    have : 0 < t₀ * (A * t ^ 2 + B * t + C) := by
      have e : t₀ * (A * t ^ 2 + B * t + C) = t * (A * t₀ ^ 2 + B * t₀ + C) + (-A) * (t * t₀ * (t₀ - t)) + C * (t₀ - t) := by ring
      rw [e, h0]
      have : 0 ≤ (-A) * (t * t₀ * (t₀ - t)) := mul_nonneg (by linarith) (mul_nonneg (mul_nonneg t0 p0.le) (by linarith))
      nlinarith [mul_pos hC (sub_pos.2 t1)]
    exact pos_of_mul_pos_right this p0.le
  · have tp := p0.trans t1
    rw [hf _ p0.le] at h0
    rw [hf t tp.le]
    by_contra k
    have k' := mul_nonneg p0.le (not_lt.1 k)
    have e : t₀ * (A * t ^ 2 + B * t + C) = t * (A * t₀ ^ 2 + B * t₀ + C) - (-A) * (t * t₀ * (t - t₀)) - C * (t - t₀) := by ring
    rw [e, h0] at k'
    have : 0 ≤ (-A) * (t * t₀ * (t - t₀)) := mul_nonneg (by linarith) (mul_nonneg (mul_nonneg tp.le p0.le) (by linarith))
    nlinarith [mul_pos hC (sub_pos.2 t1)]

/-- The hypotheses on the shape of a wedge. -/
structure Good (κ : ℝ) (a b : ℂ) (ρ : ℝ) : Prop where
  κ0 : 0 ≤ κ
  κ1 : κ ≤ 1
  ha : ‖a‖ ≤ ρ / 50
  hb : ‖b - 1‖ ≤ 1 / 50
  p : 0 < ρ
  s : ρ ≤ 1 / 10

variable {κ : ℝ} {a b : ℂ} {ρ : ℝ}

theorem W_re (τ : ℝ) : (W a b ρ τ).re = a.re + b.re * τ - b.im * (ρ - |τ|) := by simp [W]; ring
theorem W_im (τ : ℝ) : (W a b ρ τ).im = a.im + b.im * τ + b.re * (ρ - |τ|) := by simp [W]; ring
theorem W_cont : Continuous (W a b ρ) := by
  have : W a b ρ = fun τ : ℝ => a + b * ((τ : ℂ) + ((ρ - |τ| : ℝ) : ℂ) * Complex.I) := by
    funext τ; rw [W]; congr 2; apply Complex.ext <;> simp
  rw [this]
  have h : Continuous fun τ : ℝ => ((ρ - |τ| : ℝ) : ℂ) := Complex.continuous_ofReal.comp (by fun_prop)
  exact continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.add (h.mul continuous_const)))

namespace Good
variable (G : Good κ a b ρ)
include G

theorem bds : |a.re| ≤ ρ / 50 ∧ |a.im| ≤ ρ / 50 ∧ |b.re - 1| ≤ 1 / 50 ∧ |b.im| ≤ 1 / 50 :=
  ⟨(Complex.abs_re_le_norm _).trans G.ha, (Complex.abs_im_le_norm _).trans G.ha, by simpa using (Complex.abs_re_le_norm (b - 1)).trans G.hb,
    by simpa using (Complex.abs_im_le_norm (b - 1)).trans G.hb⟩

theorem b0 : b ≠ 0 := fun h => by have := G.hb; rw [h] at this; norm_num at this

/-- Near the corner the wedge is inside. -/
theorem mid {τ : ℝ} (h : |τ| ≤ ρ / 2) : 0 < F κ (W a b ρ τ) := by
  obtain ⟨a1, a2, b1, b2⟩ := G.bds
  have hp := G.p
  have hs := G.s
  have h0 := abs_nonneg τ
  have t1 : |b.im * τ| ≤ ρ / 100 := by rw [abs_mul]; nlinarith [abs_nonneg b.im]
  have t2 : |b.im * (ρ - |τ|)| ≤ ρ / 50 := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ ρ - |τ|)]; nlinarith [abs_nonneg b.im]
  have t3 : |(b.re - 1) * τ| ≤ ρ / 100 := by rw [abs_mul]; nlinarith [abs_nonneg (b.re - 1)]
  have t4 : |(b.re - 1) * (ρ - |τ|)| ≤ ρ / 50 := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ ρ - |τ|)]; nlinarith [abs_nonneg (b.re - 1)]
  rw [abs_le] at a1 a2 t1 t2 t3 t4
  have h' := abs_le.1 h
  have i1 : 2 * ρ / 5 ≤ (W a b ρ τ).im := by rw [W_im]; nlinarith
  have i2 : (W a b ρ τ).im ≤ 6 * ρ / 5 := by rw [W_im]; nlinarith
  have r1 : -(3 * ρ / 5) ≤ (W a b ρ τ).re := by rw [W_re]; nlinarith
  have r2 : (W a b ρ τ).re ≤ 3 * ρ / 5 := by rw [W_re]; nlinarith
  have q1 : (W a b ρ τ).re ^ 2 ≤ (3 * ρ / 5) ^ 2 := by nlinarith
  have q2 : (W a b ρ τ).im ^ 2 ≤ (6 * ρ / 5) ^ 2 := by nlinarith
  have q3 : κ * ((W a b ρ τ).re ^ 2 + (W a b ρ τ).im ^ 2) ≤ (3 * ρ / 5) ^ 2 + (6 * ρ / 5) ^ 2 := by
    nlinarith [G.κ0, G.κ1, sq_nonneg (W a b ρ τ).re, sq_nonneg (W a b ρ τ).im]
  unfold F
  nlinarith

/-- Away from the corner the abscissa has the sign of the leg. -/
theorem side {τ : ℝ} (h : ρ / 2 ≤ |τ|) : (0 < τ → 0 < (W a b ρ τ).re) ∧ (τ < 0 → (W a b ρ τ).re < 0) := by
  obtain ⟨a1, a2, b1, b2⟩ := G.bds
  have hp := G.p
  have t2 : |b.im * (ρ - |τ|)| ≤ 3 * |τ| / 50 := by
    rw [abs_mul]
    have : |(ρ - |τ|)| ≤ 3 * |τ| := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg b.im, abs_nonneg τ, abs_nonneg (ρ - |τ|)]
  have t3 : |(b.re - 1) * τ| ≤ |τ| / 50 := by rw [abs_mul]; nlinarith [abs_nonneg (b.re - 1), abs_nonneg τ]
  rw [abs_le] at a1 t2 t3
  constructor <;> intro k
  · rw [abs_of_pos k] at *; rw [W_re, abs_of_pos k]; nlinarith
  · rw [abs_of_neg k] at *; rw [W_re, abs_of_neg k]; nlinarith

theorem out {τ : ℝ} (h : |τ| = 2 * ρ) : F κ (W a b ρ τ) < 0 := by
  obtain ⟨a1, a2, b1, b2⟩ := G.bds
  have hp := G.p
  have t1 : |b.im * τ| ≤ ρ / 25 := by rw [abs_mul, h]; nlinarith [abs_nonneg b.im]
  rw [abs_le] at a2 t1 b1
  have : (W a b ρ τ).im < 0 := by rw [W_im, h]; nlinarith
  have q := mul_nonneg G.κ0 (add_nonneg (sq_nonneg (W a b ρ τ).re) (sq_nonneg (W a b ρ τ).im))
  unfold F; linarith

/-- The two points of the bank. -/
theorem legs : ∃ l r : ℝ, l ∈ Ioo (-(2 * ρ)) 0 ∧ r ∈ Ioo 0 (2 * ρ) ∧ F κ (W a b ρ l) = 0 ∧ F κ (W a b ρ r) = 0 ∧
    (∀ τ ∈ Ioo l r, 0 < F κ (W a b ρ τ)) ∧ (∀ τ, F κ (W a b ρ τ) = 0 → τ = l ∨ τ = r) ∧ (W a b ρ l).re < 0 ∧ 0 < (W a b ρ r).re := by
  have hp := G.p
  have hC := G.mid (τ := 0) (by rw [abs_zero]; linarith)
  obtain ⟨r, hr, r0, r1, r2⟩ := quad (f := fun τ => F κ (W a b ρ τ)) (A := -κ * ((b.re + b.im) ^ 2 + (b.im - b.re) ^ 2))
    (B := 2 * (b.im - b.re) - 2 * κ * ((a.re - b.im * ρ) * (b.re + b.im) + (a.im + b.re * ρ) * (b.im - b.re))) (C := F κ (W a b ρ 0)) (L := 2 * ρ)
    (fun t ht => by simp only [F, W_re, W_im, abs_zero, abs_of_nonneg ht]; ring) (by nlinarith [G.κ0, sq_nonneg (b.re + b.im), sq_nonneg (b.im - b.re)])
    hC (by linarith) (G.out (abs_of_pos (by linarith)))
  obtain ⟨l, hl, l0, l1, l2⟩ := quad (f := fun τ => F κ (W a b ρ (-τ))) (A := -κ * ((b.im - b.re) ^ 2 + (b.re + b.im) ^ 2))
    (B := 2 * (-b.im - b.re) - 2 * κ * ((a.re - b.im * ρ) * (b.im - b.re) + (a.im + b.re * ρ) * (-b.im - b.re))) (C := F κ (W a b ρ 0)) (L := 2 * ρ)
    (fun t ht => by simp only [F, W_re, W_im, abs_zero, abs_neg, abs_of_nonneg ht]; ring) (by nlinarith [G.κ0, sq_nonneg (b.re + b.im), sq_nonneg (b.im - b.re)])
    hC (by linarith) (G.out (by rw [abs_neg]; exact abs_of_pos (by linarith)))
  have big : ∀ τ, F κ (W a b ρ τ) = 0 → ρ / 2 ≤ |τ| := fun τ h => by
    by_contra k; exact (G.mid (not_le.1 k).le).ne' h
  refine ⟨-l, r, ⟨by linarith [hl.2], by linarith [hl.1]⟩, hr, l0, r0, fun τ hτ => ?_, fun τ h => ?_, (G.side (big _ l0)).2 (by linarith [hl.1]), (G.side (big _ r0)).1 hr.1⟩
  · rcases le_total 0 τ with k | k
    · exact r1 τ k hτ.2
    · have := l1 (-τ) (by linarith) (by linarith [hτ.1]); rwa [neg_neg] at this
  · rcases le_total 0 τ with k | k
    · rcases lt_trichotomy τ r with m | m | m
      · exact absurd h (r1 τ k m).ne'
      · exact Or.inr m
      · exact absurd h (r2 τ m).ne
    · rcases lt_trichotomy (-τ) l with m | m | m
      · have := l1 (-τ) (by linarith) m; rw [neg_neg] at this; exact absurd h this.ne'
      · left; linarith
      · have := l2 (-τ) m; simp only [neg_neg] at this; exact absurd h this.ne

theorem norm_le {τ : ℝ} (h : |τ| ≤ 2 * ρ) : ‖W a b ρ τ‖ ≤ 4 * ρ := by
  have hp := G.p
  have h1 : ‖b‖ ≤ 51 / 50 := by
    calc ‖b‖ = ‖(b - 1) + 1‖ := by ring_nf
      _ ≤ ‖b - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_one]; linarith [G.hb]
  have h2 : ‖(⟨τ, ρ - |τ|⟩ : ℂ)‖ ≤ 3 * ρ := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    show |τ| + |(ρ - |τ|)| ≤ 3 * ρ
    have h0 := abs_nonneg τ
    have : |(ρ - |τ|)| ≤ ρ := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  calc ‖W a b ρ τ‖ ≤ ‖a‖ + ‖b‖ * ‖(⟨τ, ρ - |τ|⟩ : ℂ)‖ := by rw [W, ← norm_mul]; exact norm_add_le _ _
    _ ≤ ρ / 50 + 51 / 50 * (3 * ρ) := add_le_add G.ha (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num))
    _ ≤ _ := by linarith

end Good
end MoT.Num.N24_7
