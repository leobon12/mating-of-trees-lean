import MoT.S03F1Def

/-!
# The free boundary kernel under a holomorphic map which is real on the line

For `ψ` holomorphic on a disc about a real point, real on the line, with `ψ' > 0` at the centre, the kernel
`kerH (ψ z) (ψ w) - kerH z w` is a double series in `Re (z-a)^m`, `Re (w-a)^n`.
-/

set_option autoImplicit false
noncomputable section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real ComplexConjugate

namespace MoT.N14.Cov

/-! ## Double power series -/

theorem cauchy_param {f : ℂ → ℂ} {c z : ℂ} {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (closedBall c r))
    (hz : z ∈ ball c r) :
    f z = ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in Ioc 0 (2 * π), f (circleMap c r θ) *
      (circleMap 0 r θ / (circleMap 0 r θ - (z - c))) := by
  have h := hf.circleIntegral_sub_inv_smul hz
  rw [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le] at h
  have e : (∫ θ in Ioc 0 (2 * π), deriv (circleMap c r) θ • ((circleMap c r θ - z)⁻¹ • f (circleMap c r θ)))
      = I * ∫ θ in Ioc 0 (2 * π), f (circleMap c r θ) *
          (circleMap 0 r θ / (circleMap 0 r θ - (z - c))) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    have e1 : circleMap c r θ - z = circleMap 0 r θ - (z - c) := by
      simp only [circleMap]; ring
    simp only [deriv_circleMap, smul_eq_mul, e1, div_eq_mul_inv]
    ring
  rw [e, smul_eq_mul] at h
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have h2 : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'
  have h' : (∫ θ in Ioc 0 (2 * π), f (circleMap c r θ) *
          (circleMap 0 r θ / (circleMap 0 r θ - (z - c)))) = ((2 * π : ℝ) : ℂ) * f z := by
    apply mul_left_cancel₀ hI
    rw [h]; push_cast; ring
  rw [h', inv_mul_cancel_left₀ h2]

/-- A function of two variables which is holomorphic in each on a closed disc, and continuous, is the sum of a
double power series with the Cauchy bounds. -/
theorem double_series {F : ℂ → ℂ → ℂ} {c : ℂ} {r M : ℝ} (hr : 0 < r)
    (h1 : ∀ w ∈ closedBall c r, DifferentiableOn ℂ (fun z => F z w) (closedBall c r))
    (h2 : ∀ z ∈ closedBall c r, DifferentiableOn ℂ (F z) (closedBall c r))
    (hc : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) (closedBall c r ×ˢ closedBall c r))
    (hM : ∀ z ∈ closedBall c r, ∀ w ∈ closedBall c r, ‖F z w‖ ≤ M) :
    ∃ b : ℕ × ℕ → ℂ, (∀ p, ‖b p‖ ≤ M * r⁻¹ ^ (p.1 + p.2)) ∧ ∀ z ∈ ball c r, ∀ w ∈ ball c r,
      HasSum (fun p : ℕ × ℕ => b p * (z - c) ^ p.1 * (w - c) ^ p.2) (F z w) := by
  set μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π)) with hμ
  have hμf : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  have hμm : μ.real univ = 2 * π := by
    rw [hμ, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le Real.two_pi_pos.le, sub_zero]
  have hon : ∀ θ, circleMap c r θ ∈ closedBall c r := fun θ => circleMap_mem_closedBall c hr.le θ
  have hn : ∀ θ, ‖circleMap 0 r θ‖ = r := fun θ => by rw [norm_circleMap_zero, abs_of_pos hr]
  have h0 : ∀ θ, circleMap 0 r θ ≠ 0 := fun θ => by
    rw [← norm_ne_zero_iff, hn]; exact hr.ne'
  set G : ℝ × ℝ → ℂ := fun q => F (circleMap c r q.1) (circleMap c r q.2) with hG
  have hGc : Continuous G := by
    refine hc.comp_continuous (((continuous_circleMap c r).comp continuous_fst).prodMk
      ((continuous_circleMap c r).comp continuous_snd)) fun q => ⟨hon _, hon _⟩
  have hGM : ∀ q, ‖G q‖ ≤ M := fun q => hM _ (hon _) _ (hon _)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hGM (0, 0))
  set e : ℕ × ℕ → ℝ × ℝ → ℂ := fun p q => G q * (circleMap 0 r q.1)⁻¹ ^ p.1 * (circleMap 0 r q.2)⁻¹ ^ p.2 with he
  have hec : ∀ p, Continuous (e p) := fun p =>
    (hGc.mul ((((continuous_circleMap 0 r).comp continuous_fst).inv₀ fun q => h0 _).pow _)).mul
      ((((continuous_circleMap 0 r).comp continuous_snd).inv₀ fun q => h0 _).pow _)
  have heM : ∀ p q, ‖e p q‖ ≤ M * r⁻¹ ^ (p.1 + p.2) := by
    intro p q
    simp only [he, norm_mul, norm_pow, norm_inv, hn]
    rw [pow_add, ← mul_assoc]
    gcongr
    exact hGM q
  set k : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ with hk
  have hkn : ‖k‖ = (2 * π)⁻¹ := by
    rw [hk, norm_inv, Complex.norm_of_nonneg Real.two_pi_pos.le]
  refine ⟨fun p => k * k * ∫ q, e p q ∂μ.prod μ, fun p => ?_, fun z hz w hw => ?_⟩
  · have h3 := norm_integral_le_of_norm_le_const (μ := μ.prod μ) (Eventually.of_forall (heM p))
    have h4 : (μ.prod μ).real univ = (2 * π) * (2 * π) := by
      rw [← univ_prod_univ, measureReal_prod_prod, hμm]
    rw [h4] at h3
    rw [norm_mul, norm_mul, hkn]
    calc (2 * π)⁻¹ * (2 * π)⁻¹ * ‖∫ q, e p q ∂μ.prod μ‖
        ≤ (2 * π)⁻¹ * (2 * π)⁻¹ * (M * r⁻¹ ^ (p.1 + p.2) * ((2 * π) * (2 * π))) := by
          gcongr
      _ = M * r⁻¹ ^ (p.1 + p.2) := by
          have := Real.pi_pos.ne'
          field_simp
  · have hzr : ‖z - c‖ < r := mem_ball_iff_norm.1 hz
    have hwr : ‖w - c‖ < r := mem_ball_iff_norm.1 hw
    set P : ℂ → ℝ → ℂ := fun v θ => circleMap 0 r θ / (circleMap 0 r θ - v) with hP
    have hgeo : ∀ v : ℂ, ‖v‖ < r → ∀ θ, HasSum (fun n => v ^ n * (circleMap 0 r θ)⁻¹ ^ n) (P v θ) := by
      intro v hv θ
      have hq : ‖v * (circleMap 0 r θ)⁻¹‖ < 1 := by
        rw [norm_mul, norm_inv, hn, ← div_eq_mul_inv, div_lt_one hr]; exact hv
      have h5 := hasSum_geometric_of_norm_lt_one hq
      have e5 : (1 - v * (circleMap 0 r θ)⁻¹)⁻¹ = P v θ := by
        have hA := h0 θ
        rw [hP]
        dsimp only
        rw [show 1 - v * (circleMap 0 r θ)⁻¹ = (circleMap 0 r θ - v) / circleMap 0 r θ by field_simp,
          inv_div]
      rw [e5] at h5
      simpa only [mul_pow] using h5
    set x : ℝ := ‖z - c‖ / r with hx
    set y : ℝ := ‖w - c‖ / r with hy
    have hx1 : x < 1 := (div_lt_one hr).2 hzr
    have hy1 : y < 1 := (div_lt_one hr).2 hwr
    have hx0 : 0 ≤ x := by positivity
    have hy0 : 0 ≤ y := by positivity
    set T : ℕ × ℕ → ℝ × ℝ → ℂ := fun p q => e p q * (z - c) ^ p.1 * (w - c) ^ p.2 with hT
    have hTle : ∀ p q, ‖T p q‖ ≤ M * (x ^ p.1 * y ^ p.2) := by
      intro p q
      rw [hT]
      dsimp only
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      calc ‖e p q‖ * ‖z - c‖ ^ p.1 * ‖w - c‖ ^ p.2
          ≤ M * r⁻¹ ^ (p.1 + p.2) * ‖z - c‖ ^ p.1 * ‖w - c‖ ^ p.2 := by
            gcongr; exact heM p q
        _ = M * (x ^ p.1 * y ^ p.2) := by
            rw [hx, hy, pow_add, div_pow, div_pow, inv_pow, inv_pow, div_eq_mul_inv, div_eq_mul_inv]
            ring
    have hsum : Summable fun p : ℕ × ℕ => M * (x ^ p.1 * y ^ p.2) :=
      (Summable.mul_of_nonneg (summable_geometric_of_lt_one hx0 hx1) (summable_geometric_of_lt_one hy0 hy1)
        (fun n => pow_nonneg hx0 n) (fun n => pow_nonneg hy0 n)).mul_left M
    have hpt : ∀ q, HasSum (fun p => T p q) (G q * P (z - c) q.1 * P (w - c) q.2) := by
      intro q
      have s1 := hgeo _ hzr q.1
      have s2 := hgeo _ hwr q.2
      set f1 : ℕ → ℂ := fun n => (z - c) ^ n * (circleMap 0 r q.1)⁻¹ ^ n with hf1
      set f2 : ℕ → ℂ := fun n => (w - c) ^ n * (circleMap 0 r q.2)⁻¹ ^ n with hf2
      have n1 : Summable fun n => ‖f1 n‖ := by
        refine (summable_geometric_of_lt_one hx0 hx1).congr fun n => ?_
        simp only [hf1, norm_mul, norm_pow, norm_inv, hn, hx, div_eq_mul_inv, mul_pow]
      have n2 : Summable fun n => ‖f2 n‖ := by
        refine (summable_geometric_of_lt_one hy0 hy1).congr fun n => ?_
        simp only [hf2, norm_mul, norm_pow, norm_inv, hn, hy, div_eq_mul_inv, mul_pow]
      have s12 : HasSum (fun p : ℕ × ℕ => f1 p.1 * f2 p.2) (P (z - c) q.1 * P (w - c) q.2) :=
        HasSum.mul s1 s2 (summable_mul_of_summable_norm n1 n2)
      have s3 := s12.mul_left (G q)
      rw [← mul_assoc] at s3
      refine s3.congr_fun fun p => ?_
      simp only [hT, he, hf1, hf2]
      ring
    have hint : HasSum (fun p => ∫ q, T p q ∂μ.prod μ)
        (∫ q, G q * P (z - c) q.1 * P (w - c) q.2 ∂μ.prod μ) := by
      refine hasSum_integral_of_dominated_convergence (fun p _ => M * (x ^ p.1 * y ^ p.2)) (fun p => ?_)
        (fun p => Eventually.of_forall (hTle p)) (Eventually.of_forall fun _ => hsum)
        (integrable_const _) (Eventually.of_forall hpt)
      exact (((hec p).mul continuous_const).mul continuous_const).aestronglyMeasurable
    have hPc : ∀ v : ℂ, ‖v‖ < r → Continuous (P v) := by
      intro v hv
      refine (continuous_circleMap 0 r).div ((continuous_circleMap 0 r).sub continuous_const) fun θ h => ?_
      rw [sub_eq_zero] at h
      rw [← h, hn] at hv
      exact lt_irrefl _ hv
    have hPle : ∀ v : ℂ, ‖v‖ < r → ∀ θ, ‖P v θ‖ ≤ r / (r - ‖v‖) := by
      intro v hv θ
      rw [hP]
      dsimp only
      rw [norm_div, hn]
      refine div_le_div_of_nonneg_left hr.le (sub_pos.2 hv) ?_
      have := norm_sub_norm_le (circleMap 0 r θ) v
      rwa [hn] at this
    have hFi : Integrable (fun q : ℝ × ℝ => G q * P (z - c) q.1 * P (w - c) q.2) (μ.prod μ) := by
      refine Integrable.of_bound (((hGc.mul ((hPc _ hzr).comp continuous_fst)).mul
        ((hPc _ hwr).comp continuous_snd)).aestronglyMeasurable)
        (M * (r / (r - ‖z - c‖)) * (r / (r - ‖w - c‖))) (Eventually.of_forall fun q => ?_)
      rw [norm_mul, norm_mul]
      have a1 : 0 ≤ r / (r - ‖z - c‖) := div_nonneg hr.le (sub_pos.2 hzr).le
      exact mul_le_mul (mul_le_mul (hGM q) (hPle _ hzr _) (norm_nonneg _) hM0) (hPle _ hwr _)
        (norm_nonneg _) (mul_nonneg hM0 a1)
    have hval : (∫ q, G q * P (z - c) q.1 * P (w - c) q.2 ∂μ.prod μ) =
        ((2 * π : ℝ) : ℂ) * (((2 * π : ℝ) : ℂ) * F z w) := by
      have h2π : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'
      have inner : ∀ θ, (∫ φ, G (θ, φ) * P (z - c) θ * P (w - c) φ ∂μ) =
          ((2 * π : ℝ) : ℂ) * (F (circleMap c r θ) w * P (z - c) θ) := by
        intro θ
        have h6 := cauchy_param hr (h2 _ (hon θ)) hw
        rw [h6]
        rw [show (fun φ => G (θ, φ) * P (z - c) θ * P (w - c) φ) =
            fun φ => P (z - c) θ * (F (circleMap c r θ) (circleMap c r φ) *
              (circleMap 0 r φ / (circleMap 0 r φ - (w - c)))) from
          funext fun φ => by simp only [hG, hP]; ring, integral_const_mul, ← hμ,
          show ∀ A B : ℂ, ((2 * π : ℝ) : ℂ) * (((2 * π : ℝ) : ℂ)⁻¹ * A * B) = B * A from
            fun A B => by rw [mul_assoc, mul_inv_cancel_left₀ h2π, mul_comm]]
      rw [integral_prod _ hFi]
      simp only [inner]
      rw [integral_const_mul]
      have h7 := cauchy_param hr (h1 w (ball_subset_closedBall hw)) hz
      rw [← hμ] at h7
      have h8 : (∫ θ, F (circleMap c r θ) w * P (z - c) θ ∂μ) = ((2 * π : ℝ) : ℂ) * F z w := by
        rw [h7, mul_inv_cancel_left₀ h2π]
      rw [h8]
    rw [hval] at hint
    have h2π : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'
    have h9 := hint.mul_left (k * k)
    have e9 : k * k * (((2 * π : ℝ) : ℂ) * (((2 * π : ℝ) : ℂ) * F z w)) = F z w := by
      rw [hk]; field_simp
    rw [e9] at h9
    refine h9.congr_fun fun p => ?_
    rw [hT]
    dsimp only
    rw [integral_mul_const, integral_mul_const]
    ring

end MoT.N14.Cov
