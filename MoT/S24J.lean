import MoT.S24JA
import MoT.S24JB

/-!
# 24.J2: the lifetime of the excursion to `A(0,l)`

Way (shorter than the plan): the Markov clause of `IsConeExc` with `Φ = 1` and a window of length zero
gives `P(t < ζ) = ∫_G f_t(y) J_ξ(y) / j(r) dy`. In polar coordinates the integral over the angle is `(π/2p) min(s,r)^{2p}/r^{2p}` (`angular2`), and the
rest is the calculus of `radial`. The time `t = 0` is the limit. 2.C3, 2.C8a and the case `t → 0` of the kernels are not needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec2 MoT.S02C9 MoT.Pf.S02_C0
open scoped NNReal ENNReal Real

namespace MoT.S24J

variable {σ ρ : ℝ}

/-- Planar Brownian motion starts at the origin. -/
lemma ae_wienerC_zero : ∀ᵐ w ∂wienerC, w 0 = 0 := by
  have hc : ∀ w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ), Continuous fun t : ℝ≥0 => (w.1 t : ℂ) + (w.2 t : ℂ) * Complex.I := fun w => by fun_prop
  have hm : Measurable fun w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => toC fun t => (w.1 t : ℂ) + (w.2 t : ℂ) * Complex.I := by
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    simp only [S02CE.toC_apply (hc _)]
    have e : Measurable fun x : C(ℝ≥0, ℝ) => x t := (continuous_eval_const t).measurable
    exact (Complex.measurable_ofReal.comp (e.comp measurable_fst)).add ((Complex.measurable_ofReal.comp (e.comp measurable_snd)).mul_const _)
  have h1 : ∀ᵐ p ∂Lev.wiener.prod Lev.wiener, p.1 0 = 0 := Measure.quasiMeasurePreserving_fst.ae S04L1.ae_wiener_zero
  have h2 : ∀ᵐ p ∂Lev.wiener.prod Lev.wiener, p.2 0 = 0 := Measure.quasiMeasurePreserving_snd.ae S04L1.ae_wiener_zero
  refine (ae_map_iff hm.aemeasurable ((continuous_eval_const 0).measurable (measurableSet_singleton 0))).2 ?_
  filter_upwards [h1, h2] with w a b
  rw [S02CE.toC_apply (hc _), a, b]
  simp

/-- The killed motion for the time zero. -/
lemma killedInt_zero {θ : ℝ} {y : ℂ} (hy : y ∈ Lev.sector θ) (f : ℂ → ℝ≥0∞) : killedInt θ 0 y (fun x => f (x 0)) = f y := by
  have hP : IsProbabilityMeasure wienerC := inferInstance
  rw [S02C10B.killedInt_eq]
  have : ∀ᵐ w ∂wienerC, (S02C10B.alive θ 0).indicator (fun x : C(ℝ≥0, ℂ) => f (x 0)) (S02C10B.stp 0 (y, w)) = f y := by
    filter_upwards [ae_wienerC_zero] with w hw
    have e : ∀ u : ℝ≥0, S02C10B.stp 0 (y, w) u = y := fun u => by
      change y + w (min u 0) = y
      rw [min_eq_right zero_le, hw, add_zero]
    rw [indicator_of_mem (show _ ∈ S02C10B.alive θ 0 from fun u _ => by rw [e]; exact hy), e]
  rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]

/-- The whitened end point has the angle `θ`. -/
lemma whiten_ray (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {l : ℝ} (hl : 0 < l) :
    0 < ‖whiten σ ρ (0, l)‖ ∧ whiten σ ρ (0, l) = (‖whiten σ ρ (0, l)‖ : ℂ) * Complex.exp (angle ρ * Complex.I) := by
  obtain ⟨h, h0⟩ := S02C10B.arg_axPt hσ hρ false hl
  change (whiten σ ρ (0, l)).arg = 0 ∨ (whiten σ ρ (0, l)).arg = angle ρ at h
  change whiten σ ρ (0, l) ≠ 0 at h0
  have h1 : (whiten σ ρ (0, l)).arg = angle ρ := h.resolve_left fun h2 => by
    have h3 := (Complex.arg_eq_zero_iff.1 h2).2
    rw [whiten_im] at h3
    exact (div_pos hl hσ).ne' h3
  refine ⟨norm_pos_iff.2 h0, ?_⟩
  rw [← h1, Complex.norm_mul_exp_arg_mul_I]

/-- The integrand in polar coordinates. -/
lemma polar_integrand {θ r t s φ : ℝ} (hθ : θ ∈ Ioo 0 π) (hr : 0 < r) (hs : 0 < s) (hφ : φ ∈ Ioo 0 θ) :
    s * (entrance (π / θ) t ((s : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I)) / exitVertex (π / θ) r *
      exitDens (π / θ) (r * Complex.exp (θ * Complex.I)) ((s : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I))) =
    bConst (π / θ) * t ^ (-(π / θ) - 1) * r ^ (2 * (π / θ)) * (s * Real.exp (-s ^ 2 / (2 * t))) *
      ((s ^ (π / θ)) ^ 2 * Real.sin (π / θ * φ) ^ 2 /
        ((s ^ (π / θ)) ^ 2 + 2 * s ^ (π / θ) * r ^ (π / θ) * Real.cos (π / θ * φ) + (r ^ (π / θ)) ^ 2)) := by
  have hp := Pf.S02_C1.expo_pos hθ
  set p : ℝ := π / θ with hpd
  have hpi := Real.pi_pos
  have hy0 : (s : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I) = s * Complex.exp (φ * Complex.I) := by rw [Complex.exp_mul_I]
  have harg : ((s : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I)).arg = φ :=
    Complex.arg_mul_cos_add_sin_mul_I hs ⟨by linarith [hφ.1], by linarith [hφ.2, hθ.2]⟩
  have hn : ‖(s : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I)‖ = s := by rw [hy0, Pf.S02_C8a.norm_ray hs]
  have hpow : ((s : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I)) ^ (p : ℂ) = ((s ^ p : ℝ) : ℂ) * Complex.exp ((p * φ : ℝ) * Complex.I) := by
    have hne : (s : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I) ≠ 0 := norm_pos_iff.1 (by rw [hn]; exact hs)
    rw [Complex.cpow_def_of_ne_zero hne, Complex.log, harg, hn, Real.rpow_def_of_pos hs, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hD : ‖((s : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I)) ^ (p : ℂ) - ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ (p : ℂ)‖ ^ 2 =
      (s ^ p) ^ 2 + 2 * s ^ p * r ^ p * Real.cos (p * φ) + (r ^ p) ^ 2 := by
    rw [hpow, Pf.S02_C8a.pow_ray hθ hr, ← Complex.normSq_eq_norm_sq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    linear_combination (s ^ p) ^ 2 * Real.sin_sq_add_cos_sq (p * φ)
  have e1 : r ^ (p - 1) / r ^ (-p - 1) = r ^ (2 * p) := by rw [← Real.rpow_sub hr]; congr 1; ring
  have e2 : r ^ (-p - 1) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  rw [exitDens, hD, Pf.S02_C8a.norm_ray hr, entrance, exitVertex, harm, harg, hn, ← e1]
  field_simp

lemma cont_ratio {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hne : a ≠ R) :
    Continuous fun ψ : ℝ => a ^ 2 * Real.sin ψ ^ 2 / (a ^ 2 + 2 * a * R * Real.cos ψ + R ^ 2) := by
  refine Continuous.div (by fun_prop) (by fun_prop) fun ψ => ne_of_gt ?_
  nlinarith [Real.neg_one_le_cos ψ, mul_pos ha hR, sq_pos_of_ne_zero (sub_ne_zero.2 hne),
    mul_nonneg (mul_pos ha hR).le (by linarith [Real.neg_one_le_cos ψ] : 0 ≤ 1 + Real.cos ψ)]

/-- The integral over the angle, at the distance `s ≠ r`. -/
lemma angle_part {θ r s : ℝ} (hθ : θ ∈ Ioo 0 π) (hr : 0 < r) (hs : 0 < s) (hne : s ≠ r) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ φ in Ioo 0 θ, ENNReal.ofReal (c * ((s ^ (π / θ)) ^ 2 * Real.sin (π / θ * φ) ^ 2 /
        ((s ^ (π / θ)) ^ 2 + 2 * s ^ (π / θ) * r ^ (π / θ) * Real.cos (π / θ * φ) + (r ^ (π / θ)) ^ 2))) =
      ENNReal.ofReal (c * (θ / 2 * (min s r ^ (2 * (π / θ)) / r ^ (2 * (π / θ))))) := by
  have hp := Pf.S02_C1.expo_pos hθ
  set p : ℝ := π / θ with hpd
  have ha : 0 < s ^ p := Real.rpow_pos_of_pos hs _
  have hR : 0 < r ^ p := Real.rpow_pos_of_pos hr _
  have hne' : s ^ p ≠ r ^ p := fun h => hne ((Real.rpow_left_inj hs.le hr.le hp.ne').1 h)
  have hcont := cont_ratio ha hR hne'
  have hcont' : Continuous fun φ : ℝ => c * ((s ^ p) ^ 2 * Real.sin (p * φ) ^ 2 / ((s ^ p) ^ 2 + 2 * s ^ p * r ^ p * Real.cos (p * φ) + (r ^ p) ^ 2)) :=
    (hcont.comp (continuous_const.mul continuous_id)).const_mul c
  have hnn : ∀ φ : ℝ, 0 ≤ c * ((s ^ p) ^ 2 * Real.sin (p * φ) ^ 2 / ((s ^ p) ^ 2 + 2 * s ^ p * r ^ p * Real.cos (p * φ) + (r ^ p) ^ 2)) := fun φ => by
    refine mul_nonneg hc (div_nonneg (by positivity) ?_)
    nlinarith [Real.neg_one_le_cos (p * φ), mul_pos ha hR, sq_nonneg (s ^ p - r ^ p),
      mul_nonneg (mul_pos ha hR).le (by linarith [Real.neg_one_le_cos (p * φ)] : 0 ≤ 1 + Real.cos (p * φ))]
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont'.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (Eventually.of_forall hnn),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hθ.1.le, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun ψ => (s ^ p) ^ 2 * Real.sin ψ ^ 2 / ((s ^ p) ^ 2 + 2 * s ^ p * r ^ p * Real.cos ψ + (r ^ p) ^ 2)) hp.ne',
    mul_zero, show p * θ = π by rw [hpd]; exact div_mul_cancel₀ π hθ.1.ne', angular2 ha hR hne']
  have e1 : ∀ x : ℝ, 0 < x → x ^ (2 * p) = (x ^ p) ^ 2 := fun x hx => by rw [mul_comm, Real.rpow_mul hx.le, Real.rpow_two]
  have e2 : min (s ^ p) (r ^ p) = min s r ^ p := by
    rcases le_total s r with h | h
    · rw [min_eq_left h, min_eq_left (Real.rpow_le_rpow hs.le h hp.le)]
    · rw [min_eq_right h, min_eq_right (Real.rpow_le_rpow hr.le h hp.le)]
  have hθ0 := hθ.1.ne'
  have hpi := Real.pi_ne_zero
  rw [e1 _ (lt_min hs hr), e1 r hr, e2, smul_eq_mul, hpd]
  congr 2
  field_simp

/-- **The integral over the sector**: `∫_G f_t(y) J_ξ(y) / j(r) dy`, `ξ = r e^{iθ}`, is the integral of the lifetime density over `(t,∞)`. -/
theorem sector_integral {θ r t : ℝ} (hθ : θ ∈ Ioo 0 π) (hr : 0 < r) (ht : 0 < t) :
    ∫⁻ y in Lev.sector θ, ENNReal.ofReal (entrance (π / θ) t y / exitVertex (π / θ) r) *
        ENNReal.ofReal (exitDens (π / θ) (r * Complex.exp (θ * Complex.I)) y) =
      ∫⁻ u in Ioi t, ENNReal.ofReal (Sk24.lifeDens (π / θ) r u) := by
  have hp1 : 1 ≤ π / θ := Pf.S02_C2i.one_le_expo hθ
  have hp : 0 < π / θ := one_pos.trans_le hp1
  have hm : Measurable fun y : ℂ => ENNReal.ofReal (entrance (π / θ) t y / exitVertex (π / θ) r) *
      ENNReal.ofReal (exitDens (π / θ) (r * Complex.exp (θ * Complex.I)) y) :=
    ((Pf.S02_C3.measurable_entrance _ _).div_const _).ennreal_ofReal.mul
      ((S02C10B.measurable_exitDens₂ _).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hb : 0 < bConst (π / θ) := by
    have := Real.Gamma_pos_of_pos (by linarith : 0 < π / θ + 1)
    have := Real.pi_pos
    unfold bConst
    positivity
  have htp : 0 < t ^ (-(π / θ) - 1) := Real.rpow_pos_of_pos ht _
  have hrp : 0 < r ^ (2 * (π / θ)) := Real.rpow_pos_of_pos hr _
  have hK : 0 ≤ bConst (π / θ) * t ^ (-(π / θ) - 1) * (θ / 2) := by have := hθ.1; positivity
  have hne : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), s ≠ r := ae_restrict_of_ae (Measure.ae_ne volume r)
  have h1 : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ∫⁻ φ in Ioo 0 θ, ENNReal.ofReal s *
      (ENNReal.ofReal (entrance (π / θ) t ((s : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I)) / exitVertex (π / θ) r) *
        ENNReal.ofReal (exitDens (π / θ) (r * Complex.exp (θ * Complex.I)) ((s : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I)))) =
      ENNReal.ofReal (bConst (π / θ) * t ^ (-(π / θ) - 1) * (θ / 2)) *
        ENNReal.ofReal (min s r ^ (2 * (π / θ)) * (s * Real.exp (-s ^ 2 / (2 * t)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with s hs hsr
    have hs : 0 < s := hs
    have hc : 0 ≤ bConst (π / θ) * t ^ (-(π / θ) - 1) * r ^ (2 * (π / θ)) * (s * Real.exp (-s ^ 2 / (2 * t))) := by positivity
    rw [← ENNReal.ofReal_mul hK]
    refine Eq.trans (setLIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_) ((angle_part hθ hr hs hsr hc).trans ?_)
    · have hy : (s : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I) ∈ Lev.sector θ := by
        have harg : ((s : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I)).arg = φ :=
          Complex.arg_mul_cos_add_sin_mul_I hs ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, hθ.2]⟩
        exact ⟨harg.symm ▸ hφ.1, harg.symm ▸ hφ.2⟩
      rw [← polar_integrand hθ hr hs hφ, ENNReal.ofReal_mul hs.le, ENNReal.ofReal_mul' (S02C10B.exitDens_nonneg hθ _ hy)]
    · congr 1
      field_simp
  rw [lintegral_sector hθ hm, lintegral_congr_ae h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, radial hp1 ht hr,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  rw [← ENNReal.ofReal_mul hK, Sk24.lifeDens]
  congr 1
  have e : t ^ (-(π / θ) - 1) * t ^ (π / θ + 1) = 1 := by rw [← Real.rpow_add ht, ← Real.rpow_zero t]; congr 1; ring
  have hθ0 := hθ.1.ne'
  have e2 : θ / 2 * (π / θ) = π / 2 := by field_simp
  linear_combination (bConst (π / θ) * (θ / 2) * (π / θ) * r ^ (2 * (π / θ)) * (u ^ (-(π / θ) - 1) * Real.exp (-r ^ 2 / (2 * u)))) * e +
    (bConst (π / θ) * r ^ (2 * (π / θ)) * (u ^ (-(π / θ) - 1) * Real.exp (-r ^ 2 / (2 * u)))) * e2

/-- The lifetime of any law with the clauses of `IsConeExc`; no existence is used. -/
theorem life_of_isConeExc (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {l : ℝ} (hl : 0 < l) {μ : Measure Mk} (h : IsConeExc σ ρ (0, l) μ) (t : ℝ≥0) :
    μ {q | t < q.2} = ∫⁻ s in Ioi (t : ℝ), ENNReal.ofReal (Sk24.lifeDens (expo ρ) ‖whiten σ ρ (0, l)‖ s) := by
  have hθ := angle_mem hρ
  obtain ⟨hr, hξ⟩ := whiten_ray hσ hρ hl
  have hms : ∀ t : ℝ≥0, MeasurableSet {q : Mk | t < q.2} := fun t => measurableSet_lt measurable_const measurable_snd
  have hpos : ∀ t : ℝ≥0, 0 < t → μ {q | t < q.2} =
      ∫⁻ s in Ioi (t : ℝ), ENNReal.ofReal (Sk24.lifeDens (expo ρ) ‖whiten σ ρ (0, l)‖ s) := fun t ht => by
    have hM := h.markov t 0 ht (fun _ => 1) measurable_const
    simp only [add_zero, one_mul] at hM
    rw [lintegral_indicator (hms t), setLIntegral_one] at hM
    rw [hM, expo, ← sector_integral hθ hr (NNReal.coe_pos.2 ht), ← hξ]
    refine setLIntegral_congr_fun (Pf.S02_C1.isOpen_sector hθ).measurableSet fun y hy => ?_
    rw [killedInt_zero hy fun z => ENNReal.ofReal (exitDens (π / angle ρ) (whiten σ ρ (0, l)) z)]
  rcases eq_or_ne t 0 with rfl | ht
  · -- the time zero is the limit of the times `1/(n+1)`
    let e : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
    have he : ∀ n, 0 < e n := fun n => by positivity
    have hanti : Antitone e := fun m n hmn => one_div_le_one_div_of_le (by positivity) (by gcongr)
    have hlim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hex : ∀ x : ℝ≥0, 0 < x → ∃ n, e n < x := fun x hx => (hlim.eventually (gt_mem_nhds hx)).exists
    have u1 : {q : Mk | (0 : ℝ≥0) < q.2} = ⋃ n, {q : Mk | e n < q.2} := by
      ext q
      simp only [mem_iUnion]
      exact ⟨fun hq => hex _ hq, fun ⟨n, hn⟩ => (he n).trans hn⟩
    have u2 : Ioi (((0 : ℝ≥0) : ℝ)) = ⋃ n, Ioi (e n : ℝ) := by
      ext x
      simp only [mem_iUnion, mem_Ioi, NNReal.coe_zero]
      refine ⟨fun hx => ?_, fun ⟨n, hn⟩ => (NNReal.coe_pos.2 (he n)).trans hn⟩
      obtain ⟨n, hn⟩ := hex ⟨x, hx.le⟩ hx
      exact ⟨n, hn⟩
    have m1 : Monotone fun n => {q : Mk | e n < q.2} := fun m n hmn q hq => lt_of_le_of_lt (hanti hmn) hq
    have m2 : Monotone fun n => Ioi (e n : ℝ) := fun m n hmn => Ioi_subset_Ioi (NNReal.coe_le_coe.2 (hanti hmn))
    rw [← withDensity_apply _ measurableSet_Ioi, u1, u2, m1.measure_iUnion, m2.measure_iUnion]
    refine iSup_congr fun n => ?_
    rw [withDensity_apply _ measurableSet_Ioi]
    exact hpos _ (he n)
  · exact hpos t (pos_iff_ne_zero.2 ht)

/-- **24.J2, the lifetime of the excursion to `A(0,l)`** (; text 34-potential 222-229). It has the density
`(π b_p/2) t^{-p-1} r^{2p} e^{-r²/(2t)}`, `r = |A(0,l)|`. -/
theorem n24_J2 {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) {l : ℝ} (hl : 0 < l) (t : ℝ≥0) :
    coneExc σ ρ (0, l) {q | t < q.2} = ∫⁻ s in Ioi (t : ℝ), ENNReal.ofReal (Sk24.lifeDens (expo ρ) ‖whiten σ ρ (0, l)‖ s) :=
  life_of_isConeExc hσ ⟨by linarith [hρ.1], hρ.2⟩ hl (coneExc_spec hσ hρ (.inr ⟨rfl, hl⟩)) t

end MoT.S24J
