import Mathlib
import IGBlueprint.Lib.N21_2FinKoebe

/-! # A univalent map is nearly a similarity on small discs -/

set_option autoImplicit false
noncomputable section

open Set Metric

namespace MoT.N23

/-- The exponential lies below a chord of slope 16 on `[0,4]`. -/
private theorem exp_le_chord {x : ℝ} (h0 : 0 ≤ x) (h4 : x ≤ 4) : Real.exp x - 1 ≤ 16 * x := by
  have h1 : Real.exp 4 ≤ 65 := by
    have e : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 1 ^ 4 ≤ 2.7182818286 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 4
    rw [e]
    exact h2.trans (by norm_num)
  have h := convexOn_exp.2 (mem_univ 0) (mem_univ 4) (show 0 ≤ 1 - x / 4 by linarith) (show 0 ≤ x / 4 by linarith)
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [show x / 4 * 4 = x by ring] at h
  nlinarith

/-- The derivative on the half disc, compared with the derivative at the centre. -/
private theorem deriv_sub_le {f : ℂ → ℂ} {z : ℂ} {R : ℝ} (hR : 0 < R) (hd : DifferentiableOn ℂ f (ball z R))
    (hi : InjOn f (ball z R)) {w : ℂ} (hw : ‖w - z‖ ≤ R / 2) :
    ‖deriv f w - deriv f z‖ ≤ 128 * ‖deriv f z‖ * ‖w - z‖ / R := by
  rcases eq_or_ne w z with rfl | hne
  · simp
  have hρ : 0 < ‖w - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set K : ℝ := 8 * ‖w - z‖ / R with hK
  have hK0 : 0 < K := by positivity
  have hK4 : K ≤ 4 := by rw [hK, div_le_iff₀ hR]; linarith
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) * (w - z)‖ ≤ R / 2 := fun t ht => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    nlinarith [ht.2]
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, z + (t : ℂ) * (w - z) ∈ ball z R := fun t ht => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    linarith [hin t ht]
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z + (t : ℂ) * (w - z)) (w - z) t := fun t => by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w - z)).const_add z
  have hd' := hd.deriv isOpen_ball
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => deriv f (z + t * (w - z)) - deriv f z)
      (deriv (deriv f) (z + t * (w - z)) * (w - z)) t := fun t ht =>
    (HasDerivAt.comp (h₂ := deriv f) (h := fun t : ℝ => z + (t : ℂ) * (w - z)) t
      ((hd'.differentiableAt (isOpen_ball.mem_nhds (hmem t ht))).hasDerivAt) (hl t)).sub_const _
  have h4 := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t : ℝ => deriv f (z + t * (w - z)) - deriv f z)
    (f' := fun t : ℝ => deriv (deriv f) (z + t * (w - z)) * (w - z)) (δ := 0) (K := K) (ε := K * ‖deriv f z‖)
    (a := 0) (b := 1) (fun t ht => (h2 t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h2 t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp)
    (fun t ht => by
      have h5 := hin t (Ico_subset_Icc_self ht)
      have hsub : ball (z + (t : ℂ) * (w - z)) (R / 2) ⊆ ball z R := ball_subset_ball' (by
        rw [dist_eq_norm, add_sub_cancel_left]; linarith)
      have h6 := IGBlueprint.Lib.N21_2Fin.second_bound (by positivity) (hd.mono hsub) (hi.mono hsub)
      have h7 := norm_le_norm_add_norm_sub' (deriv f (z + t * (w - z))) (deriv f z)
      rw [norm_mul]
      calc _ ≤ 4 / (R / 2) * ‖deriv f (z + t * (w - z))‖ * ‖w - z‖ := by gcongr
        _ = K * ‖deriv f (z + t * (w - z))‖ := by rw [hK]; field_simp; ring
        _ ≤ K * (‖deriv f z‖ + ‖deriv f (z + t * (w - z)) - deriv f z‖) := by gcongr
        _ = _ := by ring) 1 (right_mem_Icc.2 zero_le_one)
  rw [gronwallBound_of_K_ne_0 hK0.ne'] at h4
  simp only [Complex.ofReal_one, one_mul, add_sub_cancel, zero_mul, zero_add, sub_zero, mul_one] at h4
  rw [mul_div_cancel_left₀ _ hK0.ne'] at h4
  calc _ ≤ ‖deriv f z‖ * (Real.exp K - 1) := h4
    _ ≤ ‖deriv f z‖ * (16 * K) := mul_le_mul_of_nonneg_left (exp_le_chord hK0.le hK4) (norm_nonneg _)
    _ = _ := by rw [hK]; ring

/-- The Taylor remainder on the half disc, at any centre. -/
private theorem remainder_le {f : ℂ → ℂ} {z : ℂ} {R : ℝ} (hR : 0 < R) (hd : DifferentiableOn ℂ f (ball z R))
    (hi : InjOn f (ball z R)) {w : ℂ} (hw : w ∈ closedBall z (R / 2)) :
    ‖f w - f z - deriv f z * (w - z)‖ ≤ 64 * ‖deriv f z‖ * ‖w - z‖ ^ 2 / R := by
  rw [mem_closedBall, dist_eq_norm] at hw
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ‖z + (t : ℂ) * (w - z) - z‖ = t * ‖w - z‖ := fun t ht => by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ‖z + (t : ℂ) * (w - z) - z‖ ≤ R / 2 := fun t ht => by
    rw [hn t ht]
    nlinarith [ht.2, norm_nonneg (w - z)]
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z + (t : ℂ) * (w - z)) (w - z) t := fun t => by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w - z)).const_add z
  have hl' : ∀ t : ℝ, HasDerivAt (fun t : ℝ => deriv f z * ((t : ℂ) * (w - z))) (deriv f z * (w - z)) t := fun t => by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w - z)).const_mul (deriv f z)
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ => f (z + t * (w - z)) - f z - deriv f z * ((t : ℂ) * (w - z)))
      (deriv f (z + t * (w - z)) * (w - z) - deriv f z * (w - z)) t := fun t ht => by
    have hm : z + (t : ℂ) * (w - z) ∈ ball z R := by
      rw [mem_ball, dist_eq_norm]
      linarith [hin t ht]
    exact ((HasDerivAt.comp (h₂ := f) (h := fun t : ℝ => z + (t : ℂ) * (w - z)) t
      ((hd.differentiableAt (isOpen_ball.mem_nhds hm)).hasDerivAt) (hl t)).sub_const _).sub (hl' t)
  set D : ℝ := ‖deriv f z‖ * ‖w - z‖ ^ 2 / R with hD
  have h6 := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun t : ℝ => f (z + t * (w - z)) - f z - deriv f z * ((t : ℂ) * (w - z)))
    (f' := fun t : ℝ => deriv f (z + t * (w - z)) * (w - z) - deriv f z * (w - z)) (a := 0) (b := 1)
    (B := fun t => 64 * D * t ^ 2) (B' := fun t => 128 * D * t)
    (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h1 t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp)
    (fun t => ((hasDerivAt_pow 2 t).const_mul (64 * D)).congr_deriv (by norm_num; ring))
    (fun t ht => by
      have ht' := Ico_subset_Icc_self ht
      have h7 := deriv_sub_le hR hd hi (hin t ht')
      rw [hn t ht'] at h7
      rw [← sub_mul, norm_mul]
      calc _ ≤ 128 * ‖deriv f z‖ * (t * ‖w - z‖) / R * ‖w - z‖ := mul_le_mul_of_nonneg_right h7 (norm_nonneg _)
        _ = _ := by rw [hD]; ring) (right_mem_Icc.2 zero_le_one)
  simp only [Complex.ofReal_one, one_mul, add_sub_cancel, one_pow, mul_one] at h6
  exact h6.trans (le_of_eq (by rw [hD]; ring))

/-- **Distortion on small discs, with the constant 64.** For `f` holomorphic and injective on `B(z,R)`, the Taylor
remainder of order two is at most `64 |f'(z)| |w-z|²/R` on `B(z,R/2)`, and for `e ≤ R/2` the image of `B(z,e)` lies between
the discs about `f(z)` with radii `|f'(z)| e (1 ∓ 64 e/R)`. -/
theorem image_ball_between_64 {f : ℂ → ℂ} {z : ℂ} {R : ℝ} (hR : 0 < R) (hd : DifferentiableOn ℂ f (ball z R))
    (hi : InjOn f (ball z R)) :
    (∀ w ∈ closedBall z (R / 2), ‖f w - f z - deriv f z * (w - z)‖ ≤ 64 * ‖deriv f z‖ * ‖w - z‖ ^ 2 / R) ∧
      ∀ e : ℝ, 0 < e → e ≤ R / 2 →
        ball (f z) (‖deriv f z‖ * e * (1 - 64 * e / R)) ⊆ f '' ball z e ∧
          f '' ball z e ⊆ ball (f z) (‖deriv f z‖ * e * (1 + 64 * e / R)) := by
  have hrem : ∀ w ∈ closedBall z (R / 2), ‖f w - f z - deriv f z * (w - z)‖ ≤ 64 * ‖deriv f z‖ * ‖w - z‖ ^ 2 / R :=
    fun w hw => remainder_le hR hd hi hw
  refine ⟨hrem, fun e he heR => ?_⟩
  have hzR : z ∈ ball z R := mem_ball_self hR
  have hsub : closedBall z e ⊆ closedBall z (R / 2) := closedBall_subset_closedBall heR
  have hsubR : closedBall z e ⊆ ball z R := closedBall_subset_ball (by linarith)
  -- the derivative at the centre is not zero
  have hf' : 0 < ‖deriv f z‖ := by
    rw [norm_pos_iff]
    intro h0
    have hn : ‖((e : ℝ) : ℂ)‖ = e := by rw [Complex.norm_real, Real.norm_of_nonneg he.le]
    have hw : z + (e : ℂ) ∈ closedBall z e := by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hn]
    have h := hrem _ (hsub hw)
    rw [h0] at h
    have h1 : f (z + e) = f z := by
      have : ‖f (z + e) - f z‖ ≤ 0 := by simpa using h
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    have h2 := hi (hsubR hw) hzR h1
    have h3 : (e : ℂ) = 0 := by simpa using h2
    exact he.ne' (by exact_mod_cast h3)
  constructor
  · -- the smaller disc misses the image of the circle, and it is connected
    have hcir : ∀ w ∈ sphere z e, ‖deriv f z‖ * e * (1 - 64 * e / R) ≤ ‖f w - f z‖ := by
      intro w hw
      have hn : ‖w - z‖ = e := by rwa [mem_sphere, dist_eq_norm] at hw
      have h := hrem w (hsub (sphere_subset_closedBall hw))
      have h1 : ‖deriv f z * (w - z)‖ ≤ ‖f w - f z‖ + ‖f w - f z - deriv f z * (w - z)‖ := by
        have := norm_sub_le (f w - f z) (f w - f z - deriv f z * (w - z))
        rwa [sub_sub_cancel] at this
      rw [norm_mul, hn] at h1
      rw [hn] at h
      have h2 : ‖deriv f z‖ * e * (1 - 64 * e / R) = ‖deriv f z‖ * e - 64 * ‖deriv f z‖ * e ^ 2 / R := by ring
      linarith
    rcases le_or_gt (‖deriv f z‖ * e * (1 - 64 * e / R)) 0 with hr | hr
    · rw [ball_eq_empty.2 hr]; exact empty_subset _
    have hopen : IsOpen (f '' ball z e) := by
      have han : AnalyticOnNhd ℂ f (ball z R) := hd.analyticOnNhd isOpen_ball
      rcases han.is_constant_or_isOpen (convex_ball z R).isPreconnected with ⟨c, hc⟩ | h
      · exfalso
        have hn : ‖((e : ℝ) : ℂ)‖ = e := by rw [Complex.norm_real, Real.norm_of_nonneg he.le]
        have hw : z + (e : ℂ) ∈ closedBall z e := by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hn]
        have h2 := hi (hsubR hw) hzR ((hc _ (hsubR hw)).trans (hc z hzR).symm)
        have h3 : (e : ℂ) = 0 := by simpa using h2
        exact he.ne' (by exact_mod_cast h3)
      · exact h _ (ball_subset_closedBall.trans hsubR) isOpen_ball
    have hclosed : IsClosed (f '' closedBall z e) :=
      ((isCompact_closedBall z e).image_of_continuousOn (hd.continuousOn.mono hsubR)).isClosed
    refine (convex_ball (f z) _).isPreconnected.subset_left_of_subset_union hopen hclosed.isOpen_compl ?_ ?_ ?_
    · exact disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)
    · intro y hy
      by_cases hyc : y ∈ f '' closedBall z e
      · obtain ⟨w, hw, rfl⟩ := hyc
        left
        refine ⟨w, ?_, rfl⟩
        rcases (mem_closedBall.1 hw).lt_or_eq with h | h
        · exact h
        · have h1 := hcir w h
          rw [mem_ball, dist_eq_norm] at hy
          linarith
      · exact Or.inr hyc
    · exact ⟨f z, mem_ball_self hr, z, mem_ball_self he, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hn : ‖w - z‖ < e := by rwa [mem_ball, dist_eq_norm] at hw
    have h := hrem w (hsub (ball_subset_closedBall hw))
    have h1 : ‖f w - f z‖ ≤ ‖deriv f z * (w - z)‖ + ‖f w - f z - deriv f z * (w - z)‖ := by
      have := norm_add_le (deriv f z * (w - z)) (f w - f z - deriv f z * (w - z))
      rwa [add_sub_cancel] at this
    rw [norm_mul] at h1
    have h2 : ‖deriv f z‖ * ‖w - z‖ < ‖deriv f z‖ * e := mul_lt_mul_of_pos_left hn hf'
    have h3 : 64 * ‖deriv f z‖ * ‖w - z‖ ^ 2 / R ≤ 64 * ‖deriv f z‖ * e ^ 2 / R := by gcongr
    have h4 : ‖deriv f z‖ * e * (1 + 64 * e / R) = ‖deriv f z‖ * e + 64 * ‖deriv f z‖ * e ^ 2 / R := by ring
    rw [mem_ball, dist_eq_norm]
    linarith

/-- **Distortion on small discs**, with one constant for all univalent maps (this replaces Lemma 2.1 of Lawler and Rezaei,
arXiv 1211.4146v2). For `f` holomorphic and injective on the disc `B(z,R)`, the Taylor remainder of order two is at most
`C |f'(z)| |w-z|²/R` on `B(z,R/2)`, and for `e ≤ R/2` the image of `B(z,e)` lies between the discs about `f(z)` with radii
`|f'(z)| e (1 ∓ C e/R)`. For `e ≥ R/C` the smaller disc is empty. -/
theorem image_ball_between :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ) (z : ℂ) (R : ℝ), 0 < R → DifferentiableOn ℂ f (ball z R) → InjOn f (ball z R) →
      (∀ w ∈ closedBall z (R / 2), ‖f w - f z - deriv f z * (w - z)‖ ≤ C * ‖deriv f z‖ * ‖w - z‖ ^ 2 / R) ∧
      ∀ e : ℝ, 0 < e → e ≤ R / 2 →
        ball (f z) (‖deriv f z‖ * e * (1 - C * e / R)) ⊆ f '' ball z e ∧
          f '' ball z e ⊆ ball (f z) (‖deriv f z‖ * e * (1 + C * e / R)) :=
  ⟨64, by norm_num, fun _ _ _ hR hd hi => image_ball_between_64 hR hd hi⟩

end MoT.N23
