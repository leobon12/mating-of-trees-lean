import MoT.Num.N14_CovA

/-!
# The local inverse of the chart, and the difference of the two kernels
-/

set_option autoImplicit false
noncomputable section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real ComplexConjugate
open MoT.S03F1 (kerH)

namespace MoT.N14.Cov

/-- The difference quotient of `ψ` as an average of its derivative. -/
def quot (ψ : ℂ → ℂ) (z w : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, deriv ψ (w + (t : ℂ) * (z - w))

theorem seg_mem {c z w : ℂ} {r t : ℝ} (hz : z ∈ closedBall c r) (hw : w ∈ closedBall c r)
    (ht : t ∈ Icc (0 : ℝ) 1) : w + (t : ℂ) * (z - w) ∈ closedBall c r := by
  have h := (convex_closedBall c r).add_smul_sub_mem hw hz ht
  rwa [Complex.real_smul] at h

theorem quot_symm (ψ : ℂ → ℂ) (z w : ℂ) : quot ψ z w = quot ψ w z := by
  unfold quot
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun t : ℝ => deriv ψ (w + (t : ℂ) * (z - w))) 1
  rw [sub_self, sub_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  congr 1
  push_cast
  ring

theorem quot_self (ψ : ℂ → ℂ) (w : ℂ) : quot ψ w w = deriv ψ w := by
  simp [quot]

section Disc

variable {ψ : ℂ → ℂ} {c : ℂ} {r R : ℝ}

theorem cont_seg (hψ : DifferentiableOn ℂ ψ (ball c R)) (hrR : r < R) {z w : ℂ} (hz : z ∈ closedBall c r)
    (hw : w ∈ closedBall c r) :
    ContinuousOn (fun t : ℝ => deriv ψ (w + (t : ℂ) * (z - w))) (Icc 0 1) := by
  have hd : ContinuousOn (deriv ψ) (ball c R) := (hψ.deriv isOpen_ball).continuousOn
  exact hd.comp (by fun_prop : Continuous fun t : ℝ => w + (t : ℂ) * (z - w)).continuousOn
    fun t ht => closedBall_subset_ball hrR (seg_mem hz hw ht)

theorem quot_mul (hψ : DifferentiableOn ℂ ψ (ball c R)) (hrR : r < R) {z w : ℂ} (hz : z ∈ closedBall c r)
    (hw : w ∈ closedBall c r) : ψ z - ψ w = (z - w) * quot ψ z w := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => ψ (w + (s : ℂ) * (z - w)))
      (deriv ψ (w + (t : ℂ) * (z - w)) * (z - w)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h1 : HasDerivAt ψ (deriv ψ (w + (t : ℂ) * (z - w))) (w + (t : ℂ) * (z - w)) :=
      (hψ.differentiableAt (isOpen_ball.mem_nhds
        (closedBall_subset_ball hrR (seg_mem hz hw ht)))).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => w + (s : ℂ) * (z - w)) (z - w) t := by
      have h3 := ((hasDerivAt_id (t : ℂ)).mul_const (z - w)).const_add w
      rw [one_mul] at h3
      exact h3.comp_ofReal
    exact h1.comp t h2
  have hi : IntervalIntegrable (fun t : ℝ => deriv ψ (w + (t : ℂ) * (z - w)) * (z - w)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact (cont_seg hψ hrR hz hw).mul continuousOn_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_mul_const] at h
  unfold quot
  rw [mul_comm, h]
  simp

theorem quot_near (hψ : DifferentiableOn ℂ ψ (ball c R)) (hrR : r < R) {d : ℂ} {e : ℝ}
    (hn : ∀ ζ ∈ closedBall c r, ‖deriv ψ ζ - d‖ ≤ e) {z w : ℂ} (hz : z ∈ closedBall c r)
    (hw : w ∈ closedBall c r) : ‖quot ψ z w - d‖ ≤ e := by
  have hi : IntervalIntegrable (fun t : ℝ => deriv ψ (w + (t : ℂ) * (z - w))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact cont_seg hψ hrR hz hw
  have h : quot ψ z w - d = ∫ t in (0 : ℝ)..1, (deriv ψ (w + (t : ℂ) * (z - w)) - d) := by
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const]
    simp [quot]
  rw [h]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := e)
    (f := fun t : ℝ => deriv ψ (w + (t : ℂ) * (z - w)) - d) fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      exact hn _ (seg_mem hz hw ⟨ht.1.le, ht.2⟩)
  simpa using h2

theorem quot_diff (hψ : DifferentiableOn ℂ ψ (ball c R)) (hrR : r < R) {w : ℂ} (hw : w ∈ closedBall c r) :
    DifferentiableOn ℂ (fun z => quot ψ z w) (closedBall c r) := by
  have hwR : w ∈ ball c R := closedBall_subset_ball hrR hw
  have h := (differentiableOn_dslope (f := ψ) (isOpen_ball.mem_nhds hwR)).2 hψ
  refine (h.mono (closedBall_subset_ball hrR)).congr fun z hz => ?_
  by_cases hzw : z = w
  · subst hzw
    rw [quot_self, dslope_same]
  · rw [dslope_of_ne _ hzw, slope_def_field, quot_mul hψ hrR hz hw,
      mul_div_cancel_left₀ _ (sub_ne_zero.2 hzw)]

theorem quot_cont (hψ : DifferentiableOn ℂ ψ (ball c R)) (hrR : r < R) :
    ContinuousOn (fun p : ℂ × ℂ => quot ψ p.1 p.2) (closedBall c r ×ˢ closedBall c r) := by
  have hd : ContinuousOn (deriv ψ) (ball c R) := (hψ.deriv isOpen_ball).continuousOn
  rw [continuousOn_iff_continuous_restrict]
  set S := closedBall c r ×ˢ closedBall c r with hS
  have hm : ∀ (p : S) (t : ℝ), (p : ℂ × ℂ).2 + ((projIcc (0 : ℝ) 1 zero_le_one t : ℝ) : ℂ) *
      ((p : ℂ × ℂ).1 - (p : ℂ × ℂ).2) ∈ ball c R := fun p t =>
    closedBall_subset_ball hrR (seg_mem p.2.1 p.2.2 (projIcc (0 : ℝ) 1 zero_le_one t).2)
  have hco : Continuous (Function.uncurry fun (p : S) (t : ℝ) => deriv ψ ((p : ℂ × ℂ).2 +
      ((projIcc (0 : ℝ) 1 zero_le_one t : ℝ) : ℂ) * ((p : ℂ × ℂ).1 - (p : ℂ × ℂ).2))) := by
    refine hd.comp_continuous ?_ fun q => hm q.1 q.2
    have h1 : Continuous fun q : S × ℝ => ((q.1 : ℂ × ℂ)) := continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun q : S × ℝ => ((projIcc (0 : ℝ) 1 zero_le_one q.2 : ℝ) : ℂ) :=
      continuous_ofReal.comp (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
    exact h1.snd.add (h2.mul (h1.fst.sub h1.snd))
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hco 0 1).congr
    fun p => ?_
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [projIcc_of_mem zero_le_one ht]

theorem deriv_conj (hsym : ∀ z ∈ ball c R, ψ (conj z) = conj (ψ z)) (hc : conj c = c)
    (hψ : DifferentiableOn ℂ ψ (ball c R)) {ζ : ℂ} (hζ : ζ ∈ ball c R) :
    deriv ψ (conj ζ) = conj (deriv ψ ζ) := by
  have h1 := (hψ.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt.conj_conj
  have h2 : (conj ∘ ψ ∘ conj) =ᶠ[𝓝 (conj ζ)] ψ := by
    have hmem : conj ζ ∈ ball c R := by
      rw [mem_ball, ← hc, Complex.dist_conj_conj]; exact hζ
    filter_upwards [isOpen_ball.mem_nhds hmem] with z hz
    simp only [Function.comp_apply]
    rw [hsym z hz, Complex.conj_conj]
  exact (h1.congr_of_eventuallyEq h2.symm).deriv

theorem quot_conj (hsym : ∀ z ∈ ball c R, ψ (conj z) = conj (ψ z)) (hc : conj c = c)
    (hψ : DifferentiableOn ℂ ψ (ball c R)) (hrR : r < R) {z w : ℂ} (hz : z ∈ closedBall c r)
    (hw : w ∈ closedBall c r) : quot ψ (conj z) (conj w) = conj (quot ψ z w) := by
  unfold quot
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have h := deriv_conj hsym hc hψ (closedBall_subset_ball hrR (seg_mem hz hw ⟨ht.1.le, ht.2⟩))
  rw [← h]
  congr 1
  simp [Complex.conj_ofReal]

/-- **The difference of the kernels** as a double series. -/
theorem kernel_series {a' d0 ρ : ℝ} (hρ : 0 < ρ) (hρR : 2 * ρ < R)
    (hψ : DifferentiableOn ℂ ψ (ball (a' : ℂ) R))
    (hsym : ∀ z ∈ ball (a' : ℂ) R, ψ (conj z) = conj (ψ z)) (hd0 : 0 < d0)
    (hn : ∀ ζ ∈ closedBall (a' : ℂ) (2 * ρ), ‖deriv ψ ζ - (d0 : ℂ)‖ ≤ d0 / 2) :
    (∀ z ∈ ball (a' : ℂ) ρ, 0 < z.im → 0 < (ψ z).im) ∧
    ∃ b : ℕ × ℕ → ℝ, ∃ C : ℝ, (∀ p, |b p| ≤ C * (2 * ρ)⁻¹ ^ (p.1 + p.2)) ∧
      (∀ z ∈ ball (a' : ℂ) ρ, ∀ w ∈ ball (a' : ℂ) ρ, 0 < z.im → 0 < w.im → z ≠ w →
        kerH (ψ z) (ψ w) = kerH z w - 2 * Real.log d0 -
          2 * ∑' p : ℕ × ℕ, b p * ((z - (a' : ℂ)) ^ p.1).re * ((w - (a' : ℂ)) ^ p.2).re) ∧
      ∀ s : ℝ, |s - a'| < ρ → ∑' p : ℕ × ℕ, b p * ((s - a') ^ p.1 * (s - a') ^ p.2) =
        Real.log (‖deriv ψ s‖ / d0) := by
  have hc : conj (a' : ℂ) = a' := Complex.conj_ofReal a'
  set K := closedBall (a' : ℂ) (2 * ρ) with hK
  have hsub : ball (a' : ℂ) ρ ⊆ K :=
    (ball_subset_ball (by linarith : ρ ≤ 2 * ρ)).trans ball_subset_closedBall
  have hcj : ∀ {s : ℝ} {z : ℂ}, z ∈ ball (a' : ℂ) s → conj z ∈ ball (a' : ℂ) s := by
    intro s z hz
    rw [mem_ball, ← hc, Complex.dist_conj_conj]; exact hz
  have hcjK : ∀ {z : ℂ}, z ∈ K → conj z ∈ K := by
    intro z hz
    rw [hK, mem_closedBall, ← hc, Complex.dist_conj_conj]; exact hz
  have hqn : ∀ z ∈ K, ∀ w ∈ K, ‖quot ψ z w - (d0 : ℂ)‖ ≤ d0 / 2 := fun z hz w hw =>
    quot_near hψ hρR hn hz hw
  have hqre : ∀ z ∈ K, ∀ w ∈ K, d0 / 2 ≤ (quot ψ z w).re := by
    intro z hz w hw
    have h := (abs_re_le_norm _).trans (hqn z hz w hw)
    rw [sub_re, ofReal_re, abs_le] at h
    linarith [h.1]
  have hq0 : ∀ z ∈ K, ∀ w ∈ K, quot ψ z w ≠ 0 := by
    intro z hz w hw h
    have := hqre z hz w hw
    rw [h, zero_re] at this
    linarith
  set F : ℂ → ℂ → ℂ := fun z w => Complex.log (quot ψ z w / (d0 : ℂ)) with hF
  have hslit : ∀ z ∈ K, ∀ w ∈ K, quot ψ z w / (d0 : ℂ) ∈ slitPlane := by
    intro z hz w hw
    refine Or.inl ?_
    rw [div_ofReal_re]
    exact div_pos (lt_of_lt_of_le (by linarith) (hqre z hz w hw)) hd0
  have hFc : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) (K ×ˢ K) :=
    ((quot_cont hψ hρR).div_const _).clog fun p hp => hslit _ hp.1 _ hp.2
  have h1 : ∀ w ∈ K, DifferentiableOn ℂ (fun z => F z w) K := fun w hw =>
    ((quot_diff hψ hρR hw).div_const _).clog fun z hz => hslit z hz w hw
  have h2 : ∀ z ∈ K, DifferentiableOn ℂ (F z) K := by
    intro z hz
    refine (h1 z hz).congr fun w _ => ?_
    simp only [hF]
    rw [quot_symm]
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (a' : ℂ) (2 * ρ)).prod
    (isCompact_closedBall (a' : ℂ) (2 * ρ))).exists_bound_of_continuousOn hFc
  obtain ⟨b, hb, hs⟩ := double_series (F := F) (c := a') (r := 2 * ρ) (M := M) (by linarith) h1 h2 hFc
    fun z hz w hw => hM (z, w) ⟨hz, hw⟩
  have hlin : ∀ z ∈ ball (a' : ℂ) ρ, ∀ w ∈ ball (a' : ℂ) ρ, ψ z - ψ w = (z - w) * quot ψ z w :=
    fun z hz w hw => quot_mul hψ hρR (hsub hz) (hsub hw)
  have hsymψ : ∀ z ∈ ball (a' : ℂ) ρ, ψ (conj z) = conj (ψ z) := fun z hz =>
    hsym z (ball_subset_ball (by linarith : ρ ≤ R) hz)
  -- the symmetrised series
  have hre : ∀ z ∈ ball (a' : ℂ) ρ, ∀ w ∈ ball (a' : ℂ) ρ,
      HasSum (fun p : ℕ × ℕ => (b p).re * ((z - (a' : ℂ)) ^ p.1).re * ((w - (a' : ℂ)) ^ p.2).re)
        (((F z w).re + (F z (conj w)).re) / 2) := by
    intro z hz w hw
    have hb2 : ball (a' : ℂ) ρ ⊆ ball (a' : ℂ) (2 * ρ) := ball_subset_ball (by linarith)
    have s1 := hs z (hb2 hz) w (hb2 hw)
    have s2 := hs z (hb2 hz) _ (hb2 (hcj hw))
    have s3 := hs _ (hb2 (hcj hz)) w (hb2 hw)
    have s4 := hs _ (hb2 (hcj hz)) _ (hb2 (hcj hw))
    have hcpow : ∀ (v : ℂ) (n : ℕ), (conj v - (a' : ℂ)) ^ n = conj ((v - (a' : ℂ)) ^ n) := by
      intro v n
      rw [map_pow, map_sub, hc]
    have hFconj : ∀ u ∈ ball (a' : ℂ) ρ, ∀ v ∈ ball (a' : ℂ) ρ, F (conj u) (conj v) = conj (F u v) := by
      intro u hu v hv
      simp only [hF]
      rw [quot_conj hsym hc hψ hρR (hsub hu) (hsub hv),
        show conj (quot ψ u v) / (d0 : ℂ) = conj (quot ψ u v / (d0 : ℂ)) by
          rw [map_div₀, Complex.conj_ofReal],
        Complex.log_conj _ (slitPlane_arg_ne_pi (hslit u (hsub hu) v (hsub hv)))]
    have h34 : F (conj z) w = conj (F z (conj w)) := by
      have h := hFconj z hz _ (hcj hw)
      rwa [Complex.conj_conj] at h
    have htot := ((s1.add s2).add s3).add s4
    rw [h34, hFconj z hz w hw] at htot
    have hr := Complex.hasSum_re htot
    have e1 : (F z w + F z (conj w) + conj (F z (conj w)) + conj (F z w)).re =
        4 * (((F z w).re + (F z (conj w)).re) / 2) := by
      simp only [add_re, conj_re]; ring
    rw [e1] at hr
    have h4 := hr.mul_left (1 / 4 : ℝ)
    rw [← mul_assoc, show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_mul] at h4
    refine h4.congr_fun fun p => ?_
    have e2 : b p * (z - (a' : ℂ)) ^ p.1 * (w - (a' : ℂ)) ^ p.2 +
          b p * (z - (a' : ℂ)) ^ p.1 * (conj w - (a' : ℂ)) ^ p.2 +
          b p * (conj z - (a' : ℂ)) ^ p.1 * (w - (a' : ℂ)) ^ p.2 +
          b p * (conj z - (a' : ℂ)) ^ p.1 * (conj w - (a' : ℂ)) ^ p.2 =
        b p * ((2 * ((z - (a' : ℂ)) ^ p.1).re : ℝ) : ℂ) * ((2 * ((w - (a' : ℂ)) ^ p.2).re : ℝ) : ℂ) := by
      rw [hcpow, hcpow, ← add_conj, ← add_conj]; ring
    rw [e2, re_mul_ofReal, re_mul_ofReal]
    ring
  have hFre : ∀ z ∈ K, ∀ w ∈ K, (F z w).re = Real.log ‖quot ψ z w‖ - Real.log d0 := by
    intro z hz w hw
    simp only [hF]
    rw [log_re, norm_div, Complex.norm_of_nonneg hd0.le,
      Real.log_div (norm_ne_zero_iff.2 (hq0 z hz w hw)) hd0.ne']
  refine ⟨fun z hz hzi => ?_, fun p => (b p).re, M, fun p => (abs_re_le_norm _).trans (hb p), ?_, ?_⟩
  · have h := hlin z hz _ (hcj hz)
    rw [hsymψ z hz] at h
    have e : (ψ z).im = z.im * (quot ψ z (conj z)).re := by
      have h3 := congrArg Complex.im h
      simp only [sub_im, conj_im, mul_im, sub_re, conj_re, sub_self, zero_mul, add_zero, zero_add] at h3
      linarith
    rw [e]
    exact mul_pos hzi (lt_of_lt_of_le (by linarith) (hqre z (hsub hz) _ (hcjK (hsub hz))))
  · intro z hz w hw hzi hwi hzw
    have hzw' : z ≠ conj w := by
      intro h
      have h3 := congrArg Complex.im h
      rw [conj_im] at h3
      linarith
    have e1 : ‖ψ z - ψ w‖ = ‖z - w‖ * ‖quot ψ z w‖ := by rw [hlin z hz w hw, norm_mul]
    have e2 : ‖ψ z - conj (ψ w)‖ = ‖z - conj w‖ * ‖quot ψ z (conj w)‖ := by
      rw [← hsymψ w hw, hlin z hz _ (hcj hw), norm_mul]
    rw [(hre z hz w hw).tsum_eq, hFre z (hsub hz) w (hsub hw), hFre z (hsub hz) _ (hcjK (hsub hw))]
    unfold MoT.S03F1.kerH
    rw [← starRingEnd_apply, ← starRingEnd_apply, e1, e2,
      Real.log_mul (norm_ne_zero_iff.2 (sub_ne_zero.2 hzw)) (norm_ne_zero_iff.2 (hq0 z (hsub hz) w (hsub hw))),
      Real.log_mul (norm_ne_zero_iff.2 (sub_ne_zero.2 hzw'))
        (norm_ne_zero_iff.2 (hq0 z (hsub hz) _ (hcjK (hsub hw))))]
    ring
  · intro s hs'
    have hsm : (s : ℂ) ∈ ball (a' : ℂ) ρ := by
      rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs]; exact hs'
    have h := hre _ hsm _ hsm
    rw [Complex.conj_ofReal] at h
    have e : ∀ n : ℕ, (((s : ℂ) - (a' : ℂ)) ^ n).re = (s - a') ^ n := by
      intro n
      rw [← ofReal_sub, ← ofReal_pow, ofReal_re]
    simp only [e] at h
    have h2 : HasSum (fun p : ℕ × ℕ => (b p).re * ((s - a') ^ p.1 * (s - a') ^ p.2)) (F s s).re := by
      rw [add_self_div_two] at h
      exact h.congr_fun fun p => by ring
    rw [h2.tsum_eq, hFre _ (hsub hsm) _ (hsub hsm), quot_self,
      Real.log_div (norm_ne_zero_iff.2 (quot_self ψ (s : ℂ) ▸ hq0 _ (hsub hsm) _ (hsub hsm))) hd0.ne']

end Disc

end MoT.N14.Cov
