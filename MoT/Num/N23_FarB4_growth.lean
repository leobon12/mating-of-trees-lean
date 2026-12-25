import MoT.Num.N23_FarBDef
import IGBlueprint.Lib.KoebeAreaBound

/-! # The growth theorem on the unit disc and in the upper half-plane

From the sharp bound of the second coefficient of a univalent function: the bound for `F''/F'` at every point of the disc, by a
Möbius map of the disc; then the sharp upper bounds of `|F'|` and of `|F - F(0)|`; then `pairRho_ge`, by the Cayley map. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology
open scoped ComplexConjugate

namespace MoT.N23.FarB4

open QuantumZipper

/-- The second coefficient of a univalent function, without normalization. -/
theorem norm_deriv_deriv_le {G : ℂ → ℂ} (hd : DifferentiableOn ℂ G (ball 0 1)) (hi : InjOn G (ball 0 1)) :
    ‖deriv (deriv G) 0‖ ≤ 4 * ‖deriv G 0‖ := by
  have h0D : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have ha : deriv G 0 ≠ 0 := CA.Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi h0D
  have hnd : ∀ z ∈ ball (0 : ℂ) 1, deriv (fun z => (G z - G 0) / deriv G 0) z = deriv G z / deriv G 0 := fun z hz =>
    (((hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.sub_const (G 0)).div_const (deriv G 0)).deriv
  have h := IGBlueprint.Lib.KoebeBieberbach.secondCoeffBound_of_exterior
    IGBlueprint.Lib.KoebeAreaBound.norm_first_exterior_coefficient_le_one (fun z => (G z - G 0) / deriv G 0)
    ((hd.sub_const _).div_const _)
    (fun z hz u hu e => hi hz hu (by
      have he : G z - G 0 = G u - G 0 := (div_left_inj' ha).mp e
      linear_combination he)) (by simp) (by rw [hnd 0 h0D, div_self ha])
  have heq : deriv (fun z => (G z - G 0) / deriv G 0) =ᶠ[𝓝 0] fun z => deriv G z / deriv G 0 := by
    filter_upwards [isOpen_ball.mem_nhds h0D] with z hz using hnd z hz
  rw [heq.deriv_eq, deriv_div_const, norm_div, div_le_iff₀ (norm_pos_iff.2 ha)] at h
  exact h

/-- `(1 - |c|²) |F''(c)| ≤ (4 + 2|c|) |F'(c)|` for a univalent function of the disc. -/
theorem norm_deriv_deriv_le_at {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (ball 0 1)) (hi : InjOn F (ball 0 1)) {c : ℂ}
    (hc : ‖c‖ < 1) : (1 - ‖c‖ ^ 2) * ‖deriv (deriv F) c‖ ≤ (4 + 2 * ‖c‖) * ‖deriv F c‖ := by
  have hs : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  have hcc : c * conj c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  set T : ℂ → ℂ := fun x => (x + c) / (1 + conj c * x) with hT
  have hden : ∀ x ∈ ball (0 : ℂ) 1, 1 + conj c * x ≠ 0 := by
    intro x hx e
    have hx1 : ‖x‖ < 1 := by simpa using hx
    have h1 : ‖conj c * x‖ = 1 := by rw [show conj c * x = -1 by linear_combination e]; simp
    rw [norm_mul, Complex.norm_conj] at h1
    nlinarith [norm_nonneg c, norm_nonneg x]
  have hTm : ∀ x ∈ ball (0 : ℂ) 1, T x ∈ ball (0 : ℂ) 1 := by
    intro x hx
    have hx1 : ‖x‖ < 1 := by simpa using hx
    have hp := norm_pos_iff.2 (hden x hx)
    rw [mem_ball_zero_iff, hT, norm_div, div_lt_one hp]
    refine lt_of_pow_lt_pow_left₀ 2 hp.le ?_
    have e : ‖1 + conj c * x‖ ^ 2 - ‖x + c‖ ^ 2 = (1 - ‖c‖ ^ 2) * (1 - ‖x‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
      ring
    have : 0 < (1 - ‖c‖ ^ 2) * (1 - ‖x‖ ^ 2) := mul_pos hs (by nlinarith [norm_nonneg x])
    linarith
  have hTd : ∀ x ∈ ball (0 : ℂ) 1, HasDerivAt T (((1 - ‖c‖ ^ 2 : ℝ) : ℂ) / (1 + conj c * x) ^ 2) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℂ => x + c) 1 x := (hasDerivAt_id x).add_const c
    have h2 : HasDerivAt (fun x : ℂ => 1 + conj c * x) (conj c) x := by
      simpa using ((hasDerivAt_id x).const_mul (conj c)).const_add 1
    refine (h1.fun_div h2 (hden x hx)).congr_deriv ?_
    congr 1
    push_cast
    push_cast at hcc
    linear_combination -hcc
  have hTi : InjOn T (ball 0 1) := by
    intro x hx y hy e
    have he := (div_eq_div_iff (hden x hx) (hden y hy)).1 e
    have h0 : (((1 - ‖c‖ ^ 2 : ℝ) : ℂ)) * (x - y) = 0 := by
      push_cast
      push_cast at hcc
      linear_combination he + (x - y) * hcc
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd (Complex.ofReal_eq_zero.1 h) hs.ne'
    · exact sub_eq_zero.1 h
  have hFd : ∀ x ∈ ball (0 : ℂ) 1, HasDerivAt F (deriv F x) x := fun x hx =>
    (hd.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
  have hGd : ∀ x ∈ ball (0 : ℂ) 1, HasDerivAt (F ∘ T) (deriv F (T x) * (((1 - ‖c‖ ^ 2 : ℝ) : ℂ) / (1 + conj c * x) ^ 2)) x :=
    fun x hx => (hFd _ (hTm x hx)).comp x (hTd x hx)
  have h0D : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hT0 : T 0 = c := by simp [hT]
  have hcD : c ∈ ball (0 : ℂ) 1 := by simpa using hc
  have hG := norm_deriv_deriv_le (G := F ∘ T) (fun x hx => (hGd x hx).differentiableAt.differentiableWithinAt)
    (hi.comp hTi hTm)
  have hG1 : deriv (F ∘ T) 0 = deriv F c * ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) := by rw [(hGd 0 h0D).deriv, hT0]; simp
  have hF2 : HasDerivAt (deriv F) (deriv (deriv F) c) (T 0) := by
    rw [hT0]
    exact ((hd.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hcD)).hasDerivAt
  have hq : HasDerivAt (fun x : ℂ => ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) / (1 + conj c * x) ^ 2)
      (-(2 * conj c) * ((1 - ‖c‖ ^ 2 : ℝ) : ℂ)) 0 := by
    have h2 : HasDerivAt (fun x : ℂ => 1 + conj c * x) (conj c) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (conj c)).const_add 1
    refine ((hasDerivAt_const (0 : ℂ) ((1 - ‖c‖ ^ 2 : ℝ) : ℂ)).fun_div (h2.fun_pow 2) (by simp)).congr_deriv ?_
    simp
    ring
  have hG2 : deriv (deriv (F ∘ T)) 0 = ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) *
      (((1 - ‖c‖ ^ 2 : ℝ) : ℂ) * deriv (deriv F) c - 2 * conj c * deriv F c) := by
    have heq : deriv (F ∘ T) =ᶠ[𝓝 0] fun x => deriv F (T x) * (((1 - ‖c‖ ^ 2 : ℝ) : ℂ) / (1 + conj c * x) ^ 2) := by
      filter_upwards [isOpen_ball.mem_nhds h0D] with x hx using (hGd x hx).deriv
    have h := (hF2.comp 0 (hTd 0 h0D)).fun_mul hq
    simp only [Function.comp_apply] at h
    rw [heq.deriv_eq, h.deriv, hT0]
    simp
    ring
  rw [hG1, hG2, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le] at hG
  have hG' : ‖((1 - ‖c‖ ^ 2 : ℝ) : ℂ) * deriv (deriv F) c - 2 * conj c * deriv F c‖ ≤ 4 * ‖deriv F c‖ := by
    refine le_of_mul_le_mul_left ?_ hs
    linarith
  have h3 := norm_sub_norm_le (((1 - ‖c‖ ^ 2 : ℝ) : ℂ) * deriv (deriv F) c) (2 * conj c * deriv F c)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, norm_mul, norm_mul, Complex.norm_conj,
    show ‖(2 : ℂ)‖ = 2 by norm_num] at h3
  linarith

/-- If `|u'| / |u| ≤ b' / b` along `[0,R]`, then `|u| / b` does not increase. -/
theorem norm_mul_le_of_logDeriv {u u' : ℝ → ℂ} {b b' : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hu : ∀ r ∈ Icc 0 R, HasDerivAt u (u' r) r) (hb : ∀ r ∈ Icc 0 R, HasDerivAt b (b' r) r)
    (hbp : ∀ r ∈ Icc 0 R, 0 < b r) (h : ∀ r ∈ Icc 0 R, ‖u' r‖ * b r ≤ ‖u r‖ * b' r) :
    ‖u R‖ / b R ≤ ‖u 0‖ / b 0 := by
  have hk : ∀ r ∈ Icc 0 R, HasDerivAt (fun r => ‖u r‖ ^ 2 / b r ^ 2)
      ((2 * inner ℝ (u r) (u' r) * b r ^ 2 - ‖u r‖ ^ 2 * (2 * b r * b' r)) / (b r ^ 2) ^ 2) r := by
    intro r hr
    refine ((hu r hr).norm_sq.fun_div ((hb r hr).fun_pow 2) (pow_pos (hbp r hr) 2).ne').congr_deriv ?_
    simp
  have hanti : AntitoneOn (fun r => ‖u r‖ ^ 2 / b r ^ 2) (Icc 0 R) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 R) (fun r hr => (hk r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hk r (interior_subset hr)).hasDerivWithinAt) fun r hr => ?_
    have hr' := interior_subset hr
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    have h1 : inner ℝ (u r) (u' r) ≤ ‖u r‖ * ‖u' r‖ := real_inner_le_norm _ _
    have h2 : inner ℝ (u r) (u' r) * b r ≤ ‖u r‖ * (‖u r‖ * b' r) := calc
      _ ≤ ‖u r‖ * ‖u' r‖ * b r := mul_le_mul_of_nonneg_right h1 (hbp r hr').le
      _ = ‖u r‖ * (‖u' r‖ * b r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h r hr') (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h2 (hbp r hr').le]
  have h0 : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, hR⟩
  have hR' : R ∈ Icc 0 R := ⟨hR, le_rfl⟩
  have h1 := hanti h0 hR' hR
  simp only [← div_pow] at h1
  exact le_of_sq_le_sq h1 (div_nonneg (norm_nonneg _) (hbp 0 h0).le)

/-- **Distortion**: `|F'(x)| ≤ |F'(0)| (1 + |x|) / (1 - |x|)³`. -/
theorem norm_deriv_le {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (ball 0 1)) (hi : InjOn F (ball 0 1)) {v : ℂ} (hv : ‖v‖ = 1)
    {R : ℝ} (hR : 0 ≤ R) (hR1 : R < 1) : ‖deriv F (R * v)‖ ≤ ‖deriv F 0‖ * ((1 + R) / (1 - R) ^ 3) := by
  have hn : ∀ r ∈ Icc 0 R, ‖(r : ℂ) * v‖ = r := fun r hr => by
    rw [norm_mul, hv, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1]
  have hm : ∀ r ∈ Icc 0 R, (r : ℂ) * v ∈ ball (0 : ℂ) 1 := fun r hr => by
    rw [mem_ball_zero_iff, hn r hr]; exact hr.2.trans_lt hR1
  have hl : ∀ r : ℝ, HasDerivAt (fun r : ℝ => (r : ℂ) * v) v r := fun r => by
    simpa using (hasDerivAt_id r).ofReal_comp.mul_const v
  have h := norm_mul_le_of_logDeriv (u := fun r : ℝ => deriv F (r * v)) (u' := fun r : ℝ => deriv (deriv F) (r * v) * v)
    (b := fun r => (1 + r) / (1 - r) ^ 3) (b' := fun r => (4 + 2 * r) / (1 - r) ^ 4) hR
    (fun r hr => by
      have h2 := ((hd.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (hm r hr))).hasDerivAt
      exact h2.comp r (hl r))
    (fun r hr => by
      have hr1 : 1 - r ≠ 0 := by linarith [hr.2]
      have h1 : HasDerivAt (fun r : ℝ => 1 + r) 1 r := (hasDerivAt_id r).const_add 1
      have h2 : HasDerivAt (fun r : ℝ => 1 - r) (-1) r := (hasDerivAt_id r).const_sub 1
      refine (h1.fun_div (h2.fun_pow 3) (pow_ne_zero 3 hr1)).congr_deriv ?_
      field_simp
      ring)
    (fun r hr => by have : 0 < 1 - r := by linarith [hr.2]
                    have := hr.1
                    positivity)
    (fun r hr => by
      have hr1 : 0 < 1 - r := by linarith [hr.2]
      have hr0 := hr.1
      have h3 := norm_deriv_deriv_le_at hd hi (mem_ball_zero_iff.1 (hm r hr))
      rw [hn r hr] at h3
      simp only [norm_mul, hv, mul_one]
      have e1 : ‖deriv (deriv F) (r * v)‖ * ((1 + r) / (1 - r) ^ 3)
          = ((1 - r ^ 2) * ‖deriv (deriv F) (r * v)‖) / (1 - r) ^ 4 := by field_simp; ring
      rw [e1, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hp : 0 < (1 + R) / (1 - R) ^ 3 := by
    have : 0 < 1 - R := by linarith
    positivity
  rw [div_le_iff₀ hp] at h
  simpa using h

/-- **Growth**: `|F(x) - F(0)| ≤ |F'(0)| |x| / (1 - |x|)²`. -/
theorem norm_sub_le {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (ball 0 1)) (hi : InjOn F (ball 0 1)) {x : ℂ} (hx : ‖x‖ < 1) :
    ‖F x - F 0‖ ≤ ‖deriv F 0‖ * (‖x‖ / (1 - ‖x‖) ^ 2) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hxp := norm_pos_iff.2 hx0
  set v : ℂ := x / ‖x‖ with hvdef
  have hv : ‖v‖ = 1 := by rw [hvdef, norm_div, Complex.norm_real, norm_norm, div_self hxp.ne']
  have hxv : ((‖x‖ : ℝ) : ℂ) * v = x := mul_div_cancel₀ x (Complex.ofReal_ne_zero.2 hxp.ne')
  have hl : ∀ r ∈ Icc 0 ‖x‖, HasDerivAt (fun r : ℝ => F (r * v) - F 0) (deriv F (r * v) * v) r := fun r hr => by
    have hm : (r : ℂ) * v ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, hv, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1]
      exact hr.2.trans_lt hx
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * v) v r := by simpa using (hasDerivAt_id r).ofReal_comp.mul_const v
    have h2 := (hd.differentiableAt (isOpen_ball.mem_nhds hm)).hasDerivAt
    exact (h2.comp r h1).sub_const (F 0)
  have hB : ∀ r ∈ Icc 0 ‖x‖, HasDerivAt (fun r : ℝ => ‖deriv F 0‖ * (r / (1 - r) ^ 2))
      (‖deriv F 0‖ * ((1 + r) / (1 - r) ^ 3)) r := fun r hr => by
    have hr1 : 1 - r ≠ 0 := by linarith [hr.2]
    have h2 : HasDerivAt (fun r : ℝ => 1 - r) (-1) r := (hasDerivAt_id r).const_sub 1
    refine (((hasDerivAt_id r).fun_div (h2.fun_pow 2) (pow_ne_zero 2 hr1)).const_mul ‖deriv F 0‖).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := ‖x‖)
    (fun r hr => (hl r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hl r (Ico_subset_Icc_self hr)).hasDerivWithinAt) (by simp)
    (fun r hr => (hB r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hB r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
    (fun r hr => by
      rw [norm_mul, hv, mul_one]
      exact norm_deriv_le hd hi hv hr.1 (hr.2.trans hx)) (right_mem_Icc.2 hxp.le)
  simpa only [hxv] using h

/-- **Growth theorem** for a conformal map `g` of the upper half-plane into the plane: with the conformal radius
`2 Im z |g'(z)|` of the image at `g(z)`, `ρ(z,w) ≥ min(1/2, |g(z) - g(w)| / (8 Im z |g'(z)|))`. -/
theorem pairRho_ge {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {z | 0 < z.im}) (hi : InjOn g {z | 0 < z.im}) {z w : ℂ}
    (hz : 0 < z.im) (hw : 0 < w.im) :
    min (1 / 2) (‖g z - g w‖ / (8 * (z.im * ‖deriv g z‖))) ≤ pairRho z w := by
  rcases le_or_gt (1 / 2) (pairRho z w) with hρ | hρ
  · exact (min_le_left _ _).trans hρ
  refine (min_le_right _ _).trans ?_
  have hH : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  set C : ℂ → ℂ := fun x => (z - conj z * x) / (1 - x) with hC
  have hne : ∀ x ∈ ball (0 : ℂ) 1, 1 - x ≠ 0 := by
    intro x hx e
    have hx1 : ‖x‖ < 1 := by simpa using hx
    rw [← sub_eq_zero.1 e, norm_one] at hx1
    exact lt_irrefl _ hx1
  have hzz : z - conj z ≠ 0 := by
    intro e
    have := congrArg Complex.im e
    simp at this
    linarith
  have hCm : ∀ x ∈ ball (0 : ℂ) 1, C x ∈ {z : ℂ | 0 < z.im} := by
    intro x hx
    have hx1 : ‖x‖ < 1 := by simpa using hx
    have hp : 0 < Complex.normSq (1 - x) := Complex.normSq_pos.2 (hne x hx)
    have e : (C x).im = z.im * (1 - ‖x‖ ^ 2) / Complex.normSq (1 - x) := by
      rw [hC, Complex.div_im, ← Complex.normSq_eq_norm_sq, ← sub_div]
      congr 1
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.one_re, Complex.one_im]
      ring
    show 0 < (C x).im
    rw [e]
    exact div_pos (mul_pos hz (by nlinarith [norm_nonneg x])) hp
  have hCd : ∀ x ∈ ball (0 : ℂ) 1, HasDerivAt C ((z - conj z) / (1 - x) ^ 2) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℂ => z - conj z * x) (-conj z) x := by
      simpa using ((hasDerivAt_id x).const_mul (conj z)).const_sub z
    have h2 : HasDerivAt (fun x : ℂ => 1 - x) (-1) x := (hasDerivAt_id x).const_sub 1
    refine (h1.fun_div h2 (hne x hx)).congr_deriv ?_
    congr 1
    ring
  have hCi : InjOn C (ball 0 1) := by
    intro x hx y hy e
    have he := (div_eq_div_iff (hne x hx) (hne y hy)).1 e
    have h0 : (z - conj z) * (x - y) = 0 := by linear_combination he
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hzz)
  have hFd : ∀ x ∈ ball (0 : ℂ) 1, HasDerivAt (g ∘ C) (deriv g (C x) * ((z - conj z) / (1 - x) ^ 2)) x := fun x hx =>
    (hg.differentiableAt (hH.mem_nhds (hCm x hx))).hasDerivAt.comp x (hCd x hx)
  have hwz : w - conj z ≠ 0 := by
    intro e
    have := congrArg Complex.im e
    simp at this
    linarith
  set x : ℂ := (w - z) / (w - conj z) with hxdef
  have hxn : ‖x‖ = pairRho z w := by
    rw [hxdef, norm_div, norm_sub_rev w z, pairRho]
    congr 1
    rw [← Complex.norm_conj, map_sub, Complex.conj_conj, norm_sub_rev]
  have hx1 : ‖x‖ < 1 := by rw [hxn]; linarith
  have hCx : C x = w := by
    rw [hC]
    have h1 : 1 - x = (z - conj z) / (w - conj z) := by rw [hxdef]; field_simp; ring
    have h2 : z - conj z * x = w * (z - conj z) / (w - conj z) := by rw [hxdef]; field_simp; ring
    show (z - conj z * x) / (1 - x) = w
    rw [h1, h2]
    field_simp
  have hC0 : C 0 = z := by simp [hC]
  have h0D : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h := norm_sub_le (F := g ∘ C) (fun x hx => (hFd x hx).differentiableAt.differentiableWithinAt)
    (hi.comp hCi hCm) hx1
  have hzn : ‖z - conj z‖ = 2 * z.im := by
    rw [Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [(hFd 0 h0D).deriv, Function.comp_apply, Function.comp_apply, hCx, hC0, hxn, norm_mul, norm_div, hzn] at h
  simp only [sub_zero, one_pow, norm_one, div_one] at h
  have hρ0 : 0 ≤ pairRho z w := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have h4 : pairRho z w / (1 - pairRho z w) ^ 2 ≤ 4 * pairRho z w := by
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith [mul_nonneg hρ0 (show 0 ≤ 4 * (1 - pairRho z w) ^ 2 - 1 by nlinarith)]
  refine div_le_of_le_mul₀ (by positivity) hρ0 ?_
  rw [norm_sub_rev]
  calc ‖g w - g z‖ ≤ ‖deriv g z‖ * (2 * z.im) * (pairRho z w / (1 - pairRho z w) ^ 2) := h
    _ ≤ ‖deriv g z‖ * (2 * z.im) * (4 * pairRho z w) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

end MoT.N23.FarB4
