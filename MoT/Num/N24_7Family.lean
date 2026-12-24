import MoT.Num.N24_7Wedge
import MoT.Num.N24_7Crosscut

/-!
# 24.7: a sequence of wedges around a point of the bank
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint

namespace MoT.Num.N24_7

/-- Arcs `θ n` over `x`, from `θ n (r n) > x` to `θ n (l n) < x`, on different levels `ρ n → ρ₀` of `g`. The limit level has on the bank only `y` and points in front of `x`. -/
structure Fam (ψ : ℂ → ℂ) (x R y : ℝ) (θ : ℕ → ℝ → ℂ) (l r : ℕ → ℝ) (g : ℂ → ℝ) (ρ : ℕ → ℝ) (ρ₀ : ℝ) : Prop where
  lr : ∀ n, l n < r n
  cont : ∀ n, ContinuousOn (θ n) (Icc (l n) (r n))
  inj : ∀ n, InjOn (θ n) (Icc (l n) (r n))
  left : ∀ n, (θ n (l n)).im = 0 ∧ (θ n (l n)).re < x
  right : ∀ n, (θ n (r n)).im = 0 ∧ x < (θ n (r n)).re
  pos : ∀ n, ∀ τ ∈ Ioo (l n) (r n), 0 < (θ n τ).im
  ball : ∀ n, ∀ τ ∈ Icc (l n) (r n), θ n τ ∈ Metric.ball (x : ℂ) R
  cross : ∀ n, ∀ t ∈ Ico (l n) (r n), RatCrosscut (ψ '' (θ n '' Icc t (r n))) (ψ (θ n t)) (ψ (θ n (r n)))
  gc : ContinuousOn g {z | 0 ≤ z.im}
  level : ∀ n, ∀ τ ∈ Icc (l n) (r n), g (θ n τ) = ρ n
  ρinj : Function.Injective ρ
  lim : Tendsto ρ atTop (𝓝 ρ₀)
  bank : ∀ r' : ℝ, g r' = ρ₀ → r' = y ∨ x < r'

theorem exists_fam {ψ : ℂ → ℂ} (hψ : TestCoord ψ) (x : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ δ > 0, ∀ y ∈ Ioo (x - δ) x, ∃ θ l r g ρ ρ₀, Fam ψ x R y θ l r g ρ ρ₀ := by
  obtain ⟨X, T, κ, ω, φ, r₀, C⟩ := exists_coord hψ x
  -- the sizes
  have h1 : ∃ r₁ > 0, r₁ ≤ r₀ ∧ ∀ w : ℂ, ‖w‖ < r₁ → φ w ∈ Metric.ball (x : ℂ) R := by
    have := (C.cφ.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self C.r0))).preimage_mem_nhds (by rw [C.φ0]; exact Metric.ball_mem_nhds _ hR)
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 this
    exact ⟨min ε r₀, lt_min hε C.r0, min_le_right _ _, fun w hw => h (by simpa using hw.trans_le (min_le_left _ _))⟩
  obtain ⟨r₁, r1, r10, hφ⟩ := h1
  have h2 : ∃ δ > 0, ∀ y : ℝ, |y - x| < δ → ‖ω y‖ < min (r₁ / 20) (1 / 40) := by
    have hc : ContinuousAt (fun y : ℝ => ω y) x := by
      have := (C.cω.comp Complex.continuous_ofReal.continuousOn (fun (y : ℝ) (_ : y ∈ univ) => (show 0 ≤ ((y : ℝ) : ℂ).im by simp)))
      exact (continuousOn_univ.1 this).continuousAt
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hc (min (r₁ / 20) (1 / 40)) (lt_min (by linarith) (by norm_num))
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have := h (x := y) (by rwa [Real.dist_eq])
    rwa [C.ωx, dist_zero_right] at this
  obtain ⟨δ, hδ, hω⟩ := h2
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have hd1 := hω y (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  set d := ‖ω y‖ with hd
  have hd2 : d < r₁ / 20 := hd1.trans_le (min_le_left _ _)
  have hd3 : d < 1 / 40 := hd1.trans_le (min_le_right _ _)
  have hd0 : 0 < d := norm_pos_iff.2 fun h => hy.2.ne (C.inj y x (h.trans C.ωx.symm))
  -- a rational centre and a rational direction
  have hT : 0 < ‖T‖ := norm_pos_iff.2 C.T0
  obtain ⟨c, hc, hc'⟩ := dense_rat X (ε := ‖T‖ * (d / 100)) (by positivity)
  obtain ⟨e, he, he'⟩ := dense_rat T (ε := ‖T‖ * (1 / 100)) (by positivity)
  set a := (c - X) / T with ha
  set b := e / T with hb
  have na : ‖a‖ ≤ d / 100 := by rw [ha, norm_div, div_le_iff₀ hT, mul_comm]; exact hc'.le
  have nb : ‖b - 1‖ ≤ 1 / 100 := by
    rw [hb, show e / T - 1 = (e - T) / T by rw [sub_div, div_self C.T0], norm_div, div_le_iff₀ hT, mul_comm]; exact he'.le
  have b0 : b ≠ 0 := fun h => by rw [h] at nb; norm_num at nb
  have e0 : e ≠ 0 := fun h => b0 (by rw [hb, h, zero_div])
  let vv : ℂ → ℂ := fun w => (w - a) / b
  let G : ℂ → ℝ := fun w => |(vv w).re| + (vv w).im
  have GW : ∀ ρ τ, G (W a b ρ τ) = ρ := fun ρ τ => by
    have : vv (W a b ρ τ) = ⟨τ, ρ - |τ|⟩ := by show (W a b ρ τ - a) / b = _; rw [W, add_sub_cancel_left, mul_div_cancel_left₀ _ b0]
    show |(vv _).re| + (vv _).im = ρ
    rw [this]; ring
  have WG : ∀ w, W a b (G w) (vv w).re = w := fun w => by
    have : (⟨(vv w).re, G w - |(vv w).re|⟩ : ℂ) = vv w := Complex.ext rfl (by show |(vv w).re| + (vv w).im - |(vv w).re| = _; ring)
    rw [W, this]; show a + b * ((w - a) / b) = w; rw [mul_div_cancel₀ _ b0]; ring
  -- the level of `y`
  set ρ₀ := G (ω y) with hρ₀
  have hv : ‖vv (ω y) - ω y‖ ≤ d / 40 := by
    have e1 : vv (ω y) - ω y = -a - (b - 1) * vv (ω y) := by
      have : b * vv (ω y) = ω y - a := mul_div_cancel₀ _ b0
      linear_combination this
    have n1 : ‖vv (ω y) - ω y‖ ≤ d / 100 + 1 / 100 * ‖vv (ω y)‖ := by
      rw [e1]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg, norm_mul]
      exact add_le_add na (mul_le_mul_of_nonneg_right nb (norm_nonneg _))
    have n2 : ‖vv (ω y)‖ ≤ ‖vv (ω y) - ω y‖ + d := by simpa using norm_add_le (vv (ω y) - ω y) (ω y)
    linarith
  have im0 : 0 ≤ (ω y).im ∧ (ω y).im ≤ d / 80 := by
    have h := C.bd y
    have q : (ω y).re ^ 2 + (ω y).im ^ 2 = d ^ 2 := by rw [hd, Complex.sq_norm, Complex.normSq_apply]; ring
    unfold F at h; rw [q] at h
    constructor <;> nlinarith [C.κ0, C.κ1, mul_nonneg C.κ0 (sq_nonneg d), sq_nonneg d]
  have re0 : d - d / 80 ≤ |(ω y).re| ∧ |(ω y).re| ≤ d := by
    refine ⟨?_, Complex.abs_re_le_norm _⟩
    have := Complex.norm_le_abs_re_add_abs_im (ω y)
    rw [abs_of_nonneg im0.1] at this; linarith [im0.2]
  have vr : |(vv (ω y)).re - (ω y).re| ≤ d / 40 := by simpa using (Complex.abs_re_le_norm (vv (ω y) - ω y)).trans hv
  have vi : |(vv (ω y)).im - (ω y).im| ≤ d / 40 := by simpa using (Complex.abs_im_le_norm (vv (ω y) - ω y)).trans hv
  have lo : 9 / 10 * d ≤ ρ₀ := by
    have := abs_sub_abs_le_abs_sub (ω y).re (vv (ω y)).re
    rw [abs_sub_comm] at this
    show _ ≤ |(vv (ω y)).re| + (vv (ω y)).im
    linarith [(abs_le.1 vi).1, re0.1, im0.1]
  have hi : ρ₀ ≤ 11 / 10 * d := by
    have := abs_sub_abs_le_abs_sub (vv (ω y)).re (ω y).re
    show |(vv (ω y)).re| + (vv (ω y)).im ≤ _
    linarith [(abs_le.1 vi).2, re0.2, im0.2]
  have p0 : 0 < ρ₀ := by linarith
  have good : ∀ ρ, ρ₀ ≤ ρ → ρ ≤ 2 * ρ₀ → Good κ a b ρ := fun ρ h h' => ⟨C.κ0, C.κ1, by linarith, by linarith, by linarith, by linarith⟩
  -- rational levels
  have hq : ∀ n : ℕ, ∃ q : ℚ, ρ₀ + ρ₀ / (n + 2) < q ∧ (q : ℝ) < ρ₀ + ρ₀ / (n + 1) := fun n => exists_rat_btwn (by
    have : ρ₀ / ((n : ℝ) + 2) < ρ₀ / (n + 1) := div_lt_div_of_pos_left p0 (by positivity) (by linarith)
    linarith)
  choose q q1 q2 using hq
  have qlo : ∀ n, ρ₀ ≤ q n := fun n => by have : 0 < ρ₀ / ((n : ℝ) + 2) := by positivity
                                          linarith [q1 n]
  have qhi : ∀ n, (q n : ℝ) ≤ 2 * ρ₀ := fun n => by
    have : ρ₀ / ((n : ℝ) + 1) ≤ ρ₀ := div_le_self p0.le (by linarith [n.cast_nonneg (α := ℝ)])
    linarith [q2 n]
  have Gd := fun n => good (q n) (qlo n) (qhi n)
  choose l r hl hr l0 r0 lrp honly lre rre using fun n => (Gd n).legs
  have small : ∀ n, ∀ τ ∈ Icc (l n) (r n), ‖W a b (q n) τ‖ < r₁ := fun n τ hτ => by
    have := (Gd n).norm_le (τ := τ) (abs_le.2 ⟨by linarith [(hl n).1, hτ.1], by linarith [(hr n).2, hτ.2]⟩)
    linarith [qhi n]
  have small' : ∀ n, ∀ τ ∈ Icc (l n) (r n), W a b (q n) τ ∈ Metric.ball (0 : ℂ) r₀ := fun n τ hτ => by
    simpa using (small n τ hτ).trans_le r10
  have lr : ∀ n, l n < r n := fun n => (hl n).2.trans (hr n).1
  have im : ∀ n, ∀ τ ∈ Icc (l n) (r n), 0 ≤ (φ (W a b (q n) τ)).im := fun n τ hτ => by
    rcases hτ.1.eq_or_lt with k | k
    · rw [← k]; exact (C.zero _ (small' n _ ⟨le_rfl, (lr n).le⟩) (l0 n)).ge
    rcases hτ.2.eq_or_lt with k' | k'
    · rw [k']; exact (C.zero _ (small' n _ ⟨(lr n).le, le_rfl⟩) (r0 n)).ge
    · exact (C.pos _ (small' n τ hτ) (lrp n τ ⟨k, k'⟩)).le
  have line : ∀ n, ∀ τ ∈ Icc (l n) (r n), ψ (φ (W a b (q n) τ)) = Ln c e (q n) τ := fun n τ hτ => by
    rw [C.eq _ (im n τ hτ), C.ωφ _ (small' n τ hτ), W, Ln, mul_add, ← mul_assoc, ha, hb, mul_div_cancel₀ _ C.T0, mul_div_cancel₀ _ C.T0]; ring
  refine ⟨fun n τ => φ (W a b (q n) τ), l, r, fun z => G (ω z), fun n => q n, ρ₀, lr, fun n => ?_, fun n τ hτ τ' hτ' h => ?_, fun n => ?_, fun n => ?_, fun n τ hτ => ?_,
    fun n τ hτ => hφ _ (small n τ hτ), fun n t ht => ?_, ?_, fun n τ hτ => ?_, ?_, ?_, fun r' h => ?_⟩
  · exact C.cφ.comp W_cont.continuousOn (small' n)
  · refine Ln_inj e0 (q n) (c := c) ?_
    rw [← line n τ hτ, ← line n τ' hτ']; exact congrArg ψ h
  · have hm := small' n (l n) ⟨le_rfl, (lr n).le⟩
    exact ⟨C.zero _ hm (l0 n), C.bwd _ hm (l0 n) (lre n)⟩
  · have hm := small' n (r n) ⟨(lr n).le, le_rfl⟩
    exact ⟨C.zero _ hm (r0 n), C.fwd _ hm (r0 n) (rre n)⟩
  · exact C.pos _ (small' n τ (Ioo_subset_Icc_self hτ)) (lrp n τ hτ)
  · rw [image_image, image_congr (fun τ hτ => line n τ ⟨ht.1.trans hτ.1, hτ.2⟩ : ∀ τ ∈ Icc t (r n), ψ (φ (W a b (q n) τ)) = Ln c e (q n) τ),
      line n t (Ico_subset_Icc_self ht), line n _ ⟨(lr n).le, le_rfl⟩]
    exact crosscut hc he e0 (q n) ht.2 (hr n).1
  · have hvc : Continuous vv := by fun_prop
    exact ((Complex.continuous_re.comp hvc).abs.add (Complex.continuous_im.comp hvc)).comp_continuousOn C.cω
  · show G (ω (φ _)) = _
    rw [C.ωφ _ (small' n τ hτ), GW]
  · have : StrictAnti fun n => (q n : ℝ) := strictAnti_nat_of_succ_lt fun n => by
      refine (q2 (n + 1)).trans_le (le_trans (le_of_eq ?_) (q1 n).le)
      push_cast; ring
    exact this.injective
  · have t1 : Tendsto (fun n : ℕ => ρ₀ + ρ₀ / ((n : ℝ) + 1)) atTop (𝓝 ρ₀) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := ρ₀)).add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ρ₀)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t1 qlo fun n => (q2 n).le
  · -- the bank points of the limit level
    obtain ⟨l', r'', hl', hr', -, -, -, only, lre', rre'⟩ := (good ρ₀ le_rfl (by linarith)).legs
    have ty := only _ (by rw [WG]; exact C.bd y : F κ (W a b ρ₀ (vv (ω y)).re) = 0)
    have h' : G (ω r') = ρ₀ := h
    have er : W a b ρ₀ (vv (ω r')).re = ω r' := by rw [← h', WG]
    have ey : W a b ρ₀ (vv (ω y)).re = ω y := WG _
    have tr := only _ (by rw [er]; exact C.bd r' : F κ (W a b ρ₀ (vv (ω r')).re) = 0)
    have front : ∀ m : ℝ, ω m = W a b ρ₀ r'' → x < m := fun m hm => by
      have nr : W a b ρ₀ r'' ∈ Metric.ball (0 : ℂ) r₀ := by
        have := (good ρ₀ le_rfl (by linarith)).norm_le (τ := r'') (abs_le.2 ⟨by linarith [hr'.1], hr'.2.le⟩)
        rw [mem_ball_zero_iff]; linarith
      have z0 : F κ (W a b ρ₀ r'') = 0 := by rw [← hm]; exact C.bd m
      have e1 : ((φ (W a b ρ₀ r'')).re : ℂ) = φ (W a b ρ₀ r'') := Complex.ext rfl (by rw [Complex.ofReal_im, C.zero _ nr z0])
      have e2 := C.inj m _ (hm.trans ((C.ωφ _ nr).symm.trans (congrArg ω e1.symm)))
      rw [e2]; exact C.fwd _ nr z0 rre'
    rcases ty with ty | ty
    · rcases tr with tr | tr
      · left; exact C.inj _ _ (by rw [← er, ← ey, tr, ty])
      · right; exact front r' (by rw [← er, tr])
    · exact absurd (front y (by rw [← ey, ty])) (not_lt.2 hy.2.le)

end MoT.Num.N24_7
