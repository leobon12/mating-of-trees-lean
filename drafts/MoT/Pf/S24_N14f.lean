import MoT.Pf.S24_N14b
import MoT.Anc_3_text2
import LQGMetric.Field.Measurable
import IGBlueprint.Lib.N28_3BoundaryRescale

/-!
# 24.N14: rules for the boundary length

Adding a continuous function to a field multiplies the limit of the length approximants by the exponential of half of
`γ` times the function. The limit survives an insertion at a boundary point whose field has no atom there. The reflection
`z ↦ -z̄` reflects the approximants.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical Distributions ContDiff

namespace MoT.Pf.S24_N14

/-! ## The bump -/

theorem edgeBump_nonneg (z : ℂ) : 0 ≤ edgeBump z := by
  have h : ∀ w : ℂ, 0 ≤ radialMollifier w := fun w => by
    rw [mollifier_eq]
    exact expNegInvGlue.nonneg _
  exact div_nonneg (h _) (integral_nonneg fun w => h _)

theorem edgeBump_supp {z : ℂ} (h : edgeBump z ≠ 0) : ‖z - Complex.I / 2‖ < 1 / 4 := by
  by_contra h'
  apply h
  have h4 : ¬ ‖4 * (z - Complex.I / 2)‖ < 1 := by
    rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    intro h5
    exact h' (by linarith)
  unfold edgeBump radialMollifier
  rw [ite_eq_right h4, zero_div]

theorem edgeBump_int : ∫ z, edgeBump z = 1 := by
  have hm : ∀ w : ℂ, 0 ≤ radialMollifier w := fun w => by
    rw [mollifier_eq]
    exact expNegInvGlue.nonneg _
  have hc : Continuous fun w : ℂ => radialMollifier (4 * (w - Complex.I / 2)) := by
    simp_rw [mollifier_eq]
    exact (expNegInvGlue.contDiff (n := 0)).continuous.comp (by fun_prop : Continuous fun w : ℂ =>
      1 - ‖4 * (w - Complex.I / 2)‖ ^ 2)
  have hcs : HasCompactSupport fun w : ℂ => radialMollifier (4 * (w - Complex.I / 2)) := by
    refine HasCompactSupport.intro (isCompact_closedBall (Complex.I / 2) (1 / 4)) fun w hw => ?_
    have h4 : ¬ ‖4 * (w - Complex.I / 2)‖ < 1 := by
      rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
      intro h5
      apply hw
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith
    unfold radialMollifier
    rw [ite_eq_right h4]
  have hpos : 0 < ∫ w : ℂ, radialMollifier (4 * (w - Complex.I / 2)) := by
    refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hcs (fun w => hm _) (x := Complex.I / 2) ?_
    rw [sub_self, mul_zero]
    unfold radialMollifier
    rw [ite_eq_left (by rw [norm_zero]; exact one_pos)]
    exact (Real.exp_pos _).ne'
  unfold edgeBump
  rw [integral_div, div_self hpos.ne']

theorem atScale_nonneg (x : ℂ) (s : ℝ) (w : ℂ) : 0 ≤ atScale edgeBump x s w :=
  mul_nonneg (sq_nonneg _) (edgeBump_nonneg _)

theorem atScale_supp {x : ℝ} {s : ℝ} {w : ℂ} (h : atScale edgeBump x s w ≠ 0) :
    ‖w - ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I)‖ < Real.exp (-s) / 4 := by
  have h1 := edgeBump_supp (right_ne_zero_of_mul h)
  have h3 : (Real.exp s : ℂ) * (Real.exp (-s) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have h2 : (Real.exp s : ℂ) * (w - (x : ℂ)) - Complex.I / 2 =
      (Real.exp s : ℂ) * (w - ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I)) := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat]
    linear_combination (Complex.I / 2) * h3
  rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le] at h1
  have h4 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h5 := mul_lt_mul_of_pos_left h1 (Real.exp_pos (-s))
  rw [← mul_assoc, mul_comm (Real.exp (-s)), h4, one_mul] at h5
  linarith

theorem atScale_up {x s : ℝ} {w : ℂ} (h : atScale edgeBump x s w ≠ 0) :
    w ∈ points hWin ∧ ‖w - x‖ < Real.exp (-s) := by
  have h1 := atScale_supp h
  have hr := Real.exp_pos (-s)
  set c : ℂ := (x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I with hc
  constructor
  · have h2 : |(w - c).im| < Real.exp (-s) / 4 := (Complex.abs_im_le_norm _).trans_lt h1
    have h3 : (w - c).im = w.im - Real.exp (-s) / 2 := by
      rw [hc, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    rw [h3] at h2
    have := (abs_lt.1 h2).1
    show 0 < w.im
    linarith
  · have h2 : ‖c - (x : ℂ)‖ = Real.exp (-s) / 2 := by
      rw [show c - (x : ℂ) = ((Real.exp (-s) / 2 : ℝ) : ℂ) * Complex.I by rw [hc]; ring, norm_mul, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h3 := norm_add_le (w - c) (c - (x : ℂ))
    rw [sub_add_sub_cancel] at h3
    linarith

theorem atScale_int (x : ℂ) (s : ℝ) : ∫ w, atScale edgeBump x s w = 1 := by
  unfold atScale
  rw [integral_const_mul, integral_sub_right_eq_self (fun v => edgeBump ((Real.exp s : ℂ) * v)) x]
  have h : ∫ v : ℂ, edgeBump ((Real.exp s : ℂ) * v) = (Real.exp s ^ 2)⁻¹ := by
    simp_rw [← Complex.real_smul]
    rw [Measure.integral_comp_smul volume edgeBump (Real.exp s), Complex.finrank_real_complex, edgeBump_int,
      abs_of_nonneg (by positivity), smul_eq_mul, mul_one]
  rw [h, mul_inv_cancel₀ (pow_ne_zero _ (Real.exp_pos s).ne')]

theorem atScale_smooth (x : ℂ) (s : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (atScale edgeBump x s) := by
  unfold atScale
  exact contDiff_const.mul (edgeBump_smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

theorem tst_ex (x s : ℝ) : ∃ φ : HTest, ∀ z, φ z = atScale edgeBump x s z := by
  refine exists_test (atScale_smooth x s)
    (isCompact_closedBall ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I) (Real.exp (-s) / 4)) (fun w hw => ?_)
    fun w hw => ?_
  · rw [Metric.mem_closedBall, dist_eq_norm]
    exact (atScale_supp hw).le
  · rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have h2 := (Complex.abs_im_le_norm _).trans hw
    have h3 : (w - ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I)).im = w.im - Real.exp (-s) / 2 := by
      rw [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    rw [h3] at h2
    have := (abs_le.1 h2).1
    have := Real.exp_pos (-s)
    show 0 < w.im
    linarith

def tst (x s : ℝ) : HTest := asTest hWin (atScale edgeBump x s)

theorem tst_apply (x s : ℝ) (z : ℂ) : tst x s z = atScale edgeBump x s z :=
  Classical.epsilon_spec (p := fun ψ : HTest => ∀ z, ψ z = atScale edgeBump x s z) (tst_ex x s) z

/-! ## Continuity of the approximants -/

theorem pair_contAt (h : HField) (p0 : ℝ × ℝ) : ContinuousAt (fun q : ℝ × ℝ => h (tst q.1 q.2)) p0 := by
  obtain ⟨x0, s0⟩ := p0
  set A := Real.exp (-(s0 - 1)) with hA
  set a := Real.exp (-(s0 + 1)) with ha
  have ha0 : 0 < a := Real.exp_pos _
  set R : Set ℂ := Icc (x0 - 1 - A) (x0 + 1 + A) ×ℂ Icc (a / 4) A with hR
  have hRc : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hRU : R ⊆ points hWin := fun z hz => by
    have := hz.2.1
    show 0 < z.im
    linarith
  set c1 : ℝ → ℝ := fun x => max (x0 - 1) (min x (x0 + 1)) with hc1
  set c2 : ℝ → ℝ := fun s => max (s0 - 1) (min s (s0 + 1)) with hc2
  have hb1 (x : ℝ) : c1 x ∈ Icc (x0 - 1) (x0 + 1) :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hb2 (s : ℝ) : c2 s ∈ Icc (s0 - 1) (s0 + 1) :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  set Ψ : ℝ × ℝ → ℂ → ℝ := fun q => atScale edgeBump (c1 q.1) (c2 q.2) with hΨ
  have hs (q : ℝ × ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Ψ q) := atScale_smooth _ _
  have hK (q : ℝ × ℝ) : ∀ y ∉ ((⟨R, hRc⟩ : Compacts ℂ) : Set ℂ), Ψ q y = 0 := by
    intro y hy
    by_contra hne
    apply hy
    have h1 := atScale_supp hne
    set x := c1 q.1
    set s := c2 q.2
    have hx := hb1 q.1
    have hs' := hb2 q.2
    have hr1 : Real.exp (-s) ≤ A := Real.exp_le_exp.2 (by linarith [hs'.1])
    have hr2 : a ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith [hs'.2])
    have h2 := (Complex.abs_re_le_norm _).trans_lt h1
    have h3 := (Complex.abs_im_le_norm _).trans_lt h1
    have e1 : (y - ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I)).re = y.re - x := by
      rw [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
    have e2 : (y - ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I)).im = y.im - Real.exp (-s) / 2 := by
      rw [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    rw [e1] at h2
    rw [e2] at h3
    have h4 := abs_lt.1 h2
    have h5 := abs_lt.1 h3
    have := Real.exp_pos (-s)
    exact ⟨⟨by linarith [h4.1, hx.1], by linarith [h4.2, hx.2]⟩, ⟨by linarith [h5.1], by linarith [h5.2]⟩⟩
  have hD (i : ℕ) : Continuous fun p : (ℝ × ℝ) × ℂ => iteratedFDeriv ℝ i (Ψ p.1) p.2 := by
    set Φ : ℂ → ℂ → ℝ := fun p w => atScale edgeBump (p.re : ℂ) p.im w with hΦ
    have hΦs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry Φ) := by
      have hre : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℂ × ℂ => q.1.re :=
        Complex.reCLM.contDiff.comp contDiff_fst
      have him : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℂ × ℂ => q.1.im :=
        Complex.imCLM.contDiff.comp contDiff_fst
      have he : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℂ × ℂ => Real.exp q.1.im := him.exp
      show ContDiff ℝ _ fun q : ℂ × ℂ =>
        Real.exp q.1.im ^ 2 * edgeBump ((Real.exp q.1.im : ℂ) * (q.2 - (q.1.re : ℂ)))
      exact (he.pow 2).mul (edgeBump_smooth.comp ((Complex.ofRealCLM.contDiff.comp he).mul
        (contDiff_snd.sub (Complex.ofRealCLM.contDiff.comp hre))))
    have hm : Continuous fun p : (ℝ × ℝ) × ℂ => (((c1 p.1.1 : ℂ) + (c2 p.1.2 : ℂ) * Complex.I), p.2) := by
      have h1 : Continuous c1 := continuous_const.max (continuous_id.min continuous_const)
      have h2 : Continuous c2 := continuous_const.max (continuous_id.min continuous_const)
      exact ((Complex.continuous_ofReal.comp (h1.comp (continuous_fst.comp continuous_fst))).add
        ((Complex.continuous_ofReal.comp (h2.comp (continuous_snd.comp continuous_fst))).mul
          continuous_const)).prodMk continuous_snd
    have he : (fun p : (ℝ × ℝ) × ℂ => iteratedFDeriv ℝ i (Ψ p.1) p.2) =
        (fun p : ℂ × ℂ => iteratedFDeriv ℝ i (Φ p.1) p.2) ∘
          fun p : (ℝ × ℝ) × ℂ => (((c1 p.1.1 : ℂ) + (c2 p.1.2 : ℂ) * Complex.I), p.2) := by
      funext p
      have : Φ ((c1 p.1.1 : ℂ) + (c2 p.1.2 : ℂ) * Complex.I) = Ψ p.1 := by
        funext w
        simp [hΦ, hΨ]
      simp only [Function.comp_apply, this]
    rw [he]
    exact (LQGMetric.continuous_iteratedFDeriv_snd hΦs i).comp hm
  have hc := LQGMetric.continuous_testFamK (⟨R, hRc⟩ : Compacts ℂ) Ψ hs hK hD
  have hRU' : ((⟨R, hRc⟩ : Compacts ℂ) : Set ℂ) ⊆ points hWin := hRU
  have hc2' : Continuous fun q : ℝ × ℝ =>
      h (TestFunction.ofSupportedIn hRU' (LQGMetric.testFamK (⟨R, hRc⟩ : Compacts ℂ) Ψ hs hK q)) :=
    h.continuous.comp ((TestFunction.continuous_ofSupportedIn hRU').comp hc)
  refine hc2'.continuousAt.congr ?_
  have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (x0, s0), q.1 ∈ Ioo (x0 - 1) (x0 + 1) ∧ q.2 ∈ Ioo (s0 - 1) (s0 + 1) :=
    (continuous_fst.tendsto (x0, s0)).eventually (Ioo_mem_nhds (by simp) (by simp)) |>.and
      ((continuous_snd.tendsto (x0, s0)).eventually (Ioo_mem_nhds (by simp) (by simp)))
  filter_upwards [h1] with q hq
  congr 1
  ext z
  rw [tst_apply]
  show atScale edgeBump (c1 q.1) (c2 q.2) z = atScale edgeBump q.1 q.2 z
  have e1 : c1 q.1 = q.1 := by
    show max (x0 - 1) (min q.1 (x0 + 1)) = q.1
    rw [min_eq_left hq.1.2.le, max_eq_right hq.1.1.le]
  have e2 : c2 q.2 = q.2 := by
    show max (s0 - 1) (min q.2 (s0 + 1)) = q.2
    rw [min_eq_left hq.2.2.le, max_eq_right hq.2.1.le]
  rw [e1, e2]

theorem dens_cont (γ : ℝ) (h : HField) : Continuous fun q : ℝ × ℝ => lenDens γ h q.2 q.1 := by
  have h1 : Continuous fun q : ℝ × ℝ => h (tst q.1 q.2) := continuous_iff_continuousAt.2 (pair_contAt h)
  show Continuous fun q : ℝ × ℝ => Real.exp (-(γ ^ 2 / 4) * (q.2 + logEnergy (evenPart edgeBump))) *
    Real.exp (γ / 2 * h (tst q.1 q.2))
  exact (Real.continuous_exp.comp (continuous_const.mul (continuous_snd.add continuous_const))).mul
    (Real.continuous_exp.comp (continuous_const.mul h1))

/-- The density of the `n`-th length approximant. -/
def avD (γ : ℝ) (h : HField) (n : ℕ) (x : ℝ) : ℝ := (n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), lenDens γ h s x

theorem avD_cont (γ : ℝ) (h : HField) (n : ℕ) : Continuous (avD γ h n) := by
  refine continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)
  exact (dens_cont γ h)

theorem two_n (n : ℕ) : (n : ℝ) ≤ 2 * n := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  linarith

theorem dens_int (γ : ℝ) (h : HField) (x a b : ℝ) : IntervalIntegrable (fun s => lenDens γ h s x) volume a b :=
  ((dens_cont γ h).comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b

theorem dens_nonneg (γ : ℝ) (h : HField) (s x : ℝ) : 0 ≤ lenDens γ h s x :=
  mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

theorem avD_nonneg (γ : ℝ) (h : HField) (n : ℕ) (x : ℝ) : 0 ≤ avD γ h n x :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (intervalIntegral.integral_nonneg (two_n n) fun s _ => dens_nonneg γ h s x)

theorem len_int (γ : ℝ) (h : HField) (n : ℕ) (f : ℝ → ℝ) : ∫ t, f t ∂lenApp γ h n = ∫ t, avD γ h n t * f t := by
  show ∫ t, f t ∂volume.withDensity (fun x => ENNReal.ofReal (avD γ h n x)) = _
  rw [integral_withDensity_eq_integral_toReal_smul (avD_cont γ h n).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  show (ENNReal.ofReal (avD γ h n t)).toReal • f t = _
  rw [ENNReal.toReal_ofReal (avD_nonneg γ h n t), smul_eq_mul]

/-! ## Adding a continuous function -/

theorem up_open : IsOpen (points hWin) := isOpen_lt continuous_const Complex.continuous_im

theorem loc_up {u : ℂ → ℝ} (hu : ContinuousOn u (points hWin)) : LocallyIntegrableOn u (points hWin) :=
  hu.locallyIntegrableOn up_open.measurableSet

theorem mul_tst_int {u : ℂ → ℝ} (hu : ContinuousOn u (points hWin)) (x s : ℝ) :
    Integrable fun z => u z * tst x s z := by
  have hsup : HasCompactSupport (tst x s : ℂ → ℝ) := (tst x s).hasCompactSupport
  refine Continuous.integrable_of_hasCompactSupport ?_ (hsup.mul_left)
  refine continuous_of_tsupport fun z hz => ?_
  have hz' : z ∈ points hWin := (tst x s).tsupport_subset
    (closure_mono (Function.support_mul_subset_right _ _) hz)
  exact (hu.continuousAt (up_open.mem_nhds hz')).mul (tst x s).continuous.continuousAt

theorem dens_add (γ : ℝ) (h : HField) {u : ℂ → ℝ} (hu : ContinuousOn u (points hWin)) (s x : ℝ) :
    lenDens γ (h + regular hWin u) s x = lenDens γ h s x * Real.exp (γ / 2 * ∫ z, u z * tst x s z) := by
  have e : (h + regular hWin u) (tst x s) = h (tst x s) + ∫ z, u z * tst x s z := by
    show h (tst x s) + regular hWin u (tst x s) = _
    rw [IGBlueprint.Lib.N25_2.regular_apply (loc_up hu)]
  change Real.exp _ * Real.exp (γ / 2 * (h + regular hWin u) (tst x s)) =
    Real.exp _ * Real.exp (γ / 2 * h (tst x s)) * _
  rw [e, mul_add (γ / 2), Real.exp_add]
  ring

theorem tst_mass (x s : ℝ) : ∫ z, tst x s z = 1 := by
  rw [show (tst x s : ℂ → ℝ) = atScale edgeBump x s from funext (tst_apply x s)]
  exact atScale_int x s

theorem unif_at {S : Set ℂ} {u : ℂ → ℝ} (hu : ContinuousOn u S) {K : Set ℝ} (hK : IsCompact K)
    (hKS : ∀ x ∈ K, (x : ℂ) ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ z ∈ S, ‖z - x‖ < δ → |u z - u x| < ε := by
  have h1 : ∀ x ∈ K, ∃ r > 0, ∀ z ∈ S, ‖z - x‖ < r → |u z - u x| < ε / 2 := by
    intro x hx
    obtain ⟨r, hr, h⟩ := Metric.continuousWithinAt_iff.1 (hu x (hKS x hx)) (ε / 2) (half_pos hε)
    refine ⟨r, hr, fun z hz hzx => ?_⟩
    have := h hz (by rwa [dist_eq_norm])
    rwa [Real.dist_eq] at this
  choose! r hr h using h1
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun x => Metric.ball x (r x / 2))
    fun x hx => Metric.ball_mem_nhds _ (half_pos (hr x hx))
  rcases t.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    have := ht hx
    simp [he] at this
  refine ⟨t.inf' hne fun x => r x / 2, (Finset.lt_inf'_iff _).2 fun x hx => half_pos (hr x (htK x hx)),
    fun y hy z hz hzy => ?_⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
  have hxK := htK x hx
  have hyx' : ‖(y : ℂ) - x‖ < r x / 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
    exact hyx
  have h2 : ‖z - x‖ < r x := by
    have h3 := norm_add_le (z - y) ((y : ℂ) - x)
    rw [sub_add_sub_cancel] at h3
    have h4 : ‖z - y‖ < r x / 2 := hzy.trans_le (Finset.inf'_le _ hx)
    linarith
  have e1 := h x hxK z hz h2
  have e2 := h x hxK y (hKS y hy) (hyx'.trans (half_lt_self (hr x hxK)))
  have e3 := abs_sub_le (u z) (u x) (u y)
  rw [abs_sub_comm (u x)] at e3
  linarith

theorem small_exp : Tendsto (fun k : ℕ => Real.exp (-((2 ^ k : ℕ) : ℝ))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))

theorem line_cont {u : ℂ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hu : ContinuousOn u (points hWin ∪ onLine I)) :
    ContinuousOn (fun x : ℝ => u x) I :=
  hu.comp Complex.continuous_ofReal.continuousOn fun x hx => Or.inr ⟨x, hx, rfl⟩

theorem len_add (γ : ℝ) {h : HField} {I : Set ℝ} (hI : IsOpen I) {ν : Measure ℝ}
    (hν : QuantumZipper.IsVagueLimitOnR I (lenSeq γ h) ν) {u : ℂ → ℝ}
    (hu : ContinuousOn u (points hWin ∪ onLine I)) (hum : Measurable fun x : ℝ => u x) :
    QuantumZipper.IsVagueLimitOnR I (lenSeq γ (h + regular hWin u))
      (ν.withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x))) := by
  have huU : ContinuousOn u (points hWin) := hu.mono subset_union_left
  have hE : ContinuousOn (fun x : ℝ => Real.exp (γ / 2 * u x)) I :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (line_cont hI hu))
  have hEm : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (γ / 2 * u x)) :=
    ((hum.const_mul _).exp).ennreal_ofReal
  refine ⟨withDensity_absolutelyContinuous _ _ hν.1, fun K hK hKI => ?_, fun f hf hfc hfs => ?_⟩
  · obtain ⟨M, hM⟩ := (hK.image_of_continuousOn (hE.mono hKI)).bddAbove
    rw [withDensity_apply _ hK.isClosed.measurableSet]
    refine lt_of_le_of_lt (setLIntegral_mono measurable_const fun x hx =>
      ENNReal.ofReal_le_ofReal (hM (mem_image_of_mem _ hx))) ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hν.2.1 K hK hKI)
  set g : ℝ → ℝ := fun x => Real.exp (γ / 2 * u x) * f x with hg
  have hgs : tsupport g ⊆ tsupport f := closure_mono (Function.support_mul_subset_right _ _)
  have hgc : Continuous g := by
    refine continuous_of_tsupport fun x hx => ?_
    exact (hE.continuousAt (hI.mem_nhds (hfs (hgs hx)))).mul hf.continuousAt
  have hgcs : HasCompactSupport g := hfc.of_isClosed_subset (isClosed_tsupport _) hgs
  have htar : ∫ t, f t ∂ν.withDensity (fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x))) = ∫ t, g t ∂ν := by
    rw [integral_withDensity_eq_integral_toReal_smul hEm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    show (ENNReal.ofReal _).toReal • f t = _
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  rw [htar]
  have hgl := hν.2.2 g hgc hgcs (hgs.trans hfs)
  have habsc : Continuous fun x => |f x| := hf.abs
  have habs := hν.2.2 (fun x => |f x|) habsc (hfc.comp_left abs_zero)
    (by
      have : Function.support (fun x => |f x|) = Function.support f := by
        ext x
        simp
      unfold tsupport
      rw [this]
      exact hfs)
  have hdiff : Tendsto (fun k => (∫ t, f t ∂lenSeq γ (h + regular hWin u) k) - ∫ t, g t ∂lenSeq γ h k)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set A := ∫ t, |f t| ∂ν with hA
    have hA0 : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
    set K := tsupport f with hKdef
    have hK : IsCompact K := hfc
    obtain ⟨M0, hM0⟩ := (hK.image_of_continuousOn (hE.mono hfs)).bddAbove
    set M := max M0 0 with hMdef
    have hM0' : 0 ≤ M := le_max_right _ _
    set ε' := ε / (2 * (A + 1)) with hε'
    have hε'0 : 0 < ε' := by positivity
    have hcont : ContinuousAt (fun t : ℝ => Real.exp (γ / 2 * t)) 0 := by fun_prop
    obtain ⟨η, hη, hηe⟩ := Metric.continuousAt_iff.1 hcont (ε' / (M + 1)) (by positivity)
    obtain ⟨δ, hδ, hδu⟩ := unif_at hu hK (fun x hx => Or.inr ⟨x, hfs hx, rfl⟩) (half_pos hη)
    have hsm := (small_exp.eventually_lt_const hδ)
    have hA1 : ∀ᶠ k in atTop, ∫ t, |f t| ∂lenSeq γ h k < A + 1 := habs.eventually_lt_const (lt_add_one _)
    filter_upwards [hsm, hA1] with k hk hk1
    set n : ℕ := 2 ^ k with hn
    have hpt (x : ℝ) : |avD γ (h + regular hWin u) n x * f x - avD γ h n x * g x| ≤
        ε' * (avD γ h n x * |f x|) := by
      by_cases hx : x ∈ K
      swap
      · have : f x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [hg, this]
      set E := Real.exp (γ / 2 * u x) with hEdef
      have hEM : E ≤ M := (hM0 (mem_image_of_mem _ hx)).trans (le_max_left _ _)
      have hfac : ∀ s ∈ Icc (n : ℝ) (2 * n),
          |Real.exp (γ / 2 * ∫ z, u z * tst x s z) - E| ≤ ε' := by
        intro s hs
        have hsx : Real.exp (-s) < δ := (Real.exp_le_exp.2 (neg_le_neg hs.1)).trans_lt hk
        set w := ∫ z, u z * tst x s z with hw
        have hwu : |w - u x| ≤ η / 2 := by
          have e : w - u x = ∫ z, (u z - u x) * tst x s z := by
            have h2 : Integrable fun z => u x * tst x s z :=
              (tst x s).continuous.integrable_of_hasCompactSupport (tst x s).hasCompactSupport |>.const_mul _
            simp_rw [sub_mul]
            rw [integral_sub (mul_tst_int huU x s) h2, integral_const_mul, tst_mass, mul_one]
          rw [e, ← Real.norm_eq_abs]
          have h3 : Integrable fun z => η / 2 * tst x s z :=
            (tst x s).continuous.integrable_of_hasCompactSupport (tst x s).hasCompactSupport |>.const_mul _
          refine (norm_integral_le_of_norm_le h3 (ae_of_all _ fun z => ?_)).trans_eq
            (by rw [integral_const_mul, tst_mass, mul_one])
          rcases eq_or_ne (atScale edgeBump x s z) 0 with h0 | h0
          · rw [tst_apply, h0, mul_zero, mul_zero, norm_zero]
          · obtain ⟨hzU, hzx⟩ := atScale_up h0
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, tst_apply, abs_of_nonneg (atScale_nonneg _ _ _)]
            exact mul_le_mul_of_nonneg_right (hδu x hx z (Or.inl hzU) (hzx.trans hsx)).le
              (atScale_nonneg _ _ _)
        have h4 : Real.exp (γ / 2 * w) - E = E * (Real.exp (γ / 2 * (w - u x)) - 1) := by
          rw [mul_sub, mul_one, hEdef, ← Real.exp_add]
          congr 2
          ring
        have h5 : |Real.exp (γ / 2 * (w - u x)) - 1| ≤ ε' / (M + 1) := by
          have := @hηe (w - u x) (by
            rw [Real.dist_eq, sub_zero]
            linarith)
          rw [Real.dist_eq, mul_zero, Real.exp_zero] at this
          exact this.le
        rw [h4, abs_mul, abs_of_pos (Real.exp_pos _ : 0 < E)]
        calc E * |Real.exp (γ / 2 * (w - u x)) - 1| ≤ M * (ε' / (M + 1)) :=
              mul_le_mul hEM h5 (abs_nonneg _) hM0'
          _ ≤ ε' := by
              rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
              nlinarith
      have hD : |avD γ (h + regular hWin u) n x - E * avD γ h n x| ≤ ε' * avD γ h n x := by
        have hi1 := dens_int γ (h + regular hWin u) x n (2 * n)
        have hi2 := dens_int γ h x n (2 * n)
        have e : avD γ (h + regular hWin u) n x - E * avD γ h n x =
            (n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), (lenDens γ (h + regular hWin u) s x - E * lenDens γ h s x) := by
          unfold avD
          rw [intervalIntegral.integral_sub hi1 (hi2.const_mul E), intervalIntegral.integral_const_mul]
          ring
        have e2 : ε' * avD γ h n x = (n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), ε' * lenDens γ h s x := by
          unfold avD
          rw [intervalIntegral.integral_const_mul]
          ring
        rw [e, e2, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)), ← Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg n))
        refine intervalIntegral.norm_integral_le_of_norm_le (two_n n) (ae_of_all _ fun s hs => ?_)
          (hi2.const_mul ε')
        rw [dens_add γ h huU, mul_comm E, ← mul_sub, norm_mul, Real.norm_of_nonneg (dens_nonneg _ _ _ _),
          Real.norm_eq_abs, mul_comm ε']
        exact mul_le_mul_of_nonneg_left (hfac s (Ioc_subset_Icc_self hs)) (dens_nonneg _ _ _ _)
      have e : avD γ (h + regular hWin u) n x * f x - avD γ h n x * g x =
          (avD γ (h + regular hWin u) n x - E * avD γ h n x) * f x := by
        simp only [hg, ← hEdef]
        ring
      rw [e, abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hD (abs_nonneg _)
    have i1 : Integrable fun x => avD γ (h + regular hWin u) n x * f x :=
      ((avD_cont _ _ _).mul hf).integrable_of_hasCompactSupport hfc.mul_left
    have i2 : Integrable fun x => avD γ h n x * g x :=
      ((avD_cont _ _ _).mul hgc).integrable_of_hasCompactSupport hgcs.mul_left
    have i3 : Integrable fun x => avD γ h n x * |f x| :=
      ((avD_cont _ _ _).mul habsc).integrable_of_hasCompactSupport (hfc.comp_left abs_zero).mul_left
    have hmain : ‖(∫ t, f t ∂lenApp γ (h + regular hWin u) n) - ∫ t, g t ∂lenApp γ h n‖ ≤
        ε' * ∫ t, |f t| ∂lenApp γ h n := by
      rw [len_int, len_int, len_int, ← integral_sub i1 i2, ← integral_const_mul]
      exact norm_integral_le_of_norm_le (i3.const_mul ε') (ae_of_all _ hpt)
    rw [dist_zero_right]
    refine lt_of_le_of_lt hmain ?_
    calc ε' * ∫ t, |f t| ∂lenApp γ h n ≤ ε' * (A + 1) := mul_le_mul_of_nonneg_left hk1.le hε'0.le
      _ = ε / 2 := by
          rw [hε']
          field_simp
      _ < ε := half_lt_self hε
  have := hdiff.add hgl
  rw [zero_add] at this
  exact this.congr fun k => sub_add_cancel _ _

/-! ## Gluing at an insertion point -/

theorem len_glue {γ : ℝ} (hγ : 0 ≤ γ) {h : HField} {ν : Measure ℝ}
    (hν : QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ h) ν) {x0 : ℝ} (hx0 : x0 ≠ 0) (hat : ν {x0} = 0)
    {u : ℂ → ℝ} (hu : ContinuousOn u (points hWin ∪ onLine ({0}ᶜ \ {x0})))
    (hum : Measurable fun x : ℝ => u x) {M r : ℝ} (hr : 0 < r)
    (hM : ∀ z ∈ points hWin ∪ onLine ({0}ᶜ \ {x0}), ‖z - x0‖ < r → u z ≤ M) :
    QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ (h + regular hWin u))
      (ν.withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x))) := by
  set I : Set ℝ := {0}ᶜ \ {x0} with hIdef
  have hI : IsOpen I := isOpen_compl_singleton.sdiff isClosed_singleton
  have huU : ContinuousOn u (points hWin) := hu.mono subset_union_left
  have hEm : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (γ / 2 * u x)) :=
    ((hum.const_mul _).exp).ennreal_ofReal
  have hνI : ν Iᶜ = 0 := by
    have : Iᶜ = ({0}ᶜ : Set ℝ)ᶜ ∪ {x0} := by
      ext x
      simp only [hIdef, mem_compl_iff, Set.mem_sdiff, mem_union]
      tauto
    rw [this]
    exact measure_union_null hν.1 hat
  have hIlim : QuantumZipper.IsVagueLimitOnR I (lenSeq γ h) ν :=
    ⟨hνI, fun K hK hKI => hν.2.1 K hK (hKI.trans sdiff_subset),
      fun f hf hfc hfs => hν.2.2 f hf hfc (hfs.trans sdiff_subset)⟩
  have hadd := len_add γ hI hIlim hu hum
  have hae : ∀ᵐ x ∂ν, x ≠ x0 := by
    rw [ae_iff]
    simpa using hat
  set C := Real.exp (γ / 2 * M) with hC
  have hnear : ∀ x : ℝ, x ∈ I → |x - x0| < r → Real.exp (γ / 2 * u x) ≤ C := by
    intro x hx hxr
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hM _ (Or.inr ⟨x, hx, rfl⟩) ?_) (by linarith))
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hbdd : ∀ K : Set ℝ, IsCompact K → K ⊆ {0}ᶜ → ∃ B : ℝ, ∀ᵐ x ∂ν, x ∈ K → Real.exp (γ / 2 * u x) ≤ B := by
    intro K hK hK0
    set K' := K \ Metric.ball x0 r with hK'
    have hK'c : IsCompact K' := hK.diff Metric.isOpen_ball
    have hK'I : K' ⊆ I := fun x hx =>
      ⟨hK0 hx.1, fun he => hx.2 (by rw [mem_singleton_iff.1 he]; exact Metric.mem_ball_self hr)⟩
    have hE : ContinuousOn (fun x : ℝ => Real.exp (γ / 2 * u x)) I :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (line_cont hI hu))
    obtain ⟨M0, hM0⟩ := (hK'c.image_of_continuousOn (hE.mono hK'I)).bddAbove
    refine ⟨max M0 C, hae.mono fun x hxne hxK => ?_⟩
    by_cases hb : x ∈ Metric.ball x0 r
    · rw [Metric.mem_ball, Real.dist_eq] at hb
      exact (hnear x ⟨hK0 hxK, hxne⟩ hb).trans (le_max_right _ _)
    · exact (hM0 (mem_image_of_mem _ (show x ∈ K' from ⟨hxK, hb⟩))).trans (le_max_left _ _)
  refine ⟨withDensity_absolutelyContinuous _ _ hν.1, fun K hK hK0 => ?_, fun f hf hfc hfs => ?_⟩
  · obtain ⟨B, hB⟩ := hbdd K hK hK0
    rw [withDensity_apply _ hK.isClosed.measurableSet]
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => ENNReal.ofReal B)
      ((ae_restrict_iff' hK.isClosed.measurableSet).2 (hB.mono fun x hx hxK =>
        ENNReal.ofReal_le_ofReal (hx hxK)))) ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hν.2.1 K hK hK0)
  set lim := ν.withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x)) with hlimdef
  have hlimint : ∀ φ : ℝ → ℝ, ∫ t, φ t ∂lim = ∫ t : ℝ, Real.exp (γ / 2 * u t) * φ t ∂ν := by
    intro φ
    rw [hlimdef, integral_withDensity_eq_integral_toReal_smul hEm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    show (ENNReal.ofReal _).toReal • φ t = _
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  have hfint : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ {0}ᶜ →
      Integrable (fun t : ℝ => Real.exp (γ / 2 * u t) * φ t) ν := by
    intro φ hφ hφc hφs
    obtain ⟨B, hB⟩ := hbdd _ hφc hφs
    obtain ⟨F, hF⟩ := hφ.bounded_above_of_compact_support hφc
    have hφi : Integrable ((tsupport φ).indicator fun _ => B * F) ν := by
      rw [integrable_indicator_iff (isClosed_tsupport _).measurableSet]
      exact integrableOn_const (hν.2.1 _ hφc hφs).ne
    refine hφi.mono' (((hum.const_mul _).exp).mul hφ.measurable).aestronglyMeasurable (hB.mono fun x hx => ?_)
    by_cases hxs : x ∈ tsupport φ
    · rw [indicator_of_mem hxs, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (hx hxs) (hF x) (norm_nonneg _) ((Real.exp_pos _).le.trans (hx hxs))
    · rw [indicator_of_notMem hxs, image_eq_zero_of_notMem_tsupport hxs, mul_zero, norm_zero]
  obtain ⟨F, hF⟩ := hf.bounded_above_of_compact_support hfc
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ρ := min (r / 4) (|x0| / 4) with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) (by have := abs_pos.2 hx0; linarith)
  have hρr : ρ ≤ r / 4 := min_le_left _ _
  have hρx : ρ ≤ |x0| / 4 := min_le_right _ _
  have hball0 : ∀ d : ℝ, d ≤ 2 * ρ → Metric.closedBall x0 d ⊆ ({0}ᶜ : Set ℝ) := by
    intro d hd x hx h0
    rw [mem_singleton_iff] at h0
    rw [h0, Metric.mem_closedBall, Real.dist_eq, zero_sub, abs_neg] at hx
    have := abs_pos.2 hx0
    linarith
  set B : ℕ → Set ℝ := fun j => Metric.closedBall x0 (2 * ρ / (j + 1)) with hB
  have hBρ (j : ℕ) : 2 * ρ / (j + 1) ≤ 2 * ρ :=
    div_le_self (by linarith) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hBfin : ν (B 0) < ⊤ := hν.2.1 _ (isCompact_closedBall _ _) (hball0 _ (hBρ 0))
  have hBt : Tendsto (fun j => ν (B j)) atTop (𝓝 0) := by
    have hanti : Antitone B := fun i j hij => Metric.closedBall_subset_closedBall
      (div_le_div_of_nonneg_left (by linarith) (by positivity) (by exact_mod_cast Nat.succ_le_succ hij))
    have hInt : ⋂ j, B j = {x0} := by
      refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 (mem_iInter.2 fun j =>
        Metric.mem_closedBall_self (div_nonneg (by linarith) (by positivity))))
      have h1 : Tendsto (fun j : ℕ => 2 * ρ / (j + 1)) atTop (𝓝 0) := by
        have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * ρ)
        rw [mul_zero] at this
        exact this.congr fun j => by ring
      have h2 : dist x x0 ≤ 0 := ge_of_tendsto' h1 fun j => Metric.mem_closedBall.1 (mem_iInter.1 hx j)
      exact dist_le_zero.1 h2
    have := tendsto_measure_iInter_atTop (μ := ν) (s := B)
      (fun j => measurableSet_closedBall.nullMeasurableSet) hanti ⟨0, hBfin.ne⟩
    rw [hInt, hat] at this
    exact this
  set c := ε / (4 * (F + 1) * (C + 1)) with hc
  have hC0 : 0 < C := Real.exp_pos _
  have hc0 : 0 < c := by positivity
  obtain ⟨j, hj⟩ := (hBt.eventually_lt_const (u := ENNReal.ofReal c) (ENNReal.ofReal_pos.2 hc0)).exists
  set δ := ρ / (j + 1) with hδ
  have hδ0 : 0 < δ := div_pos hρ0 (by positivity)
  have hδρ : δ ≤ ρ := div_le_self hρ0.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have h2δ : 2 * δ = 2 * ρ / (j + 1) := by rw [hδ, mul_div_assoc]
  have hBj : ν (Metric.closedBall x0 (2 * δ)) < ENNReal.ofReal c := by
    rw [h2δ]
    exact hj
  have hBjr : ν.real (Metric.closedBall x0 (2 * δ)) ≤ c := ENNReal.toReal_le_of_le_ofReal hc0.le hBj.le
  set χ : ℝ → ℝ := fun x => max 0 (min 1 (2 - |x - x0| / δ)) with hχ
  have hχc : Continuous χ := by
    simp only [hχ]
    fun_prop
  have hχ0 (x : ℝ) : 0 ≤ χ x := le_max_left _ _
  have hχ1 (x : ℝ) : χ x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hχs (x : ℝ) (hx : χ x ≠ 0) : |x - x0| < 2 * δ := by
    by_contra hcon
    apply hx
    have h1 : 2 ≤ |x - x0| / δ := (le_div_iff₀ hδ0).2 (not_lt.1 hcon)
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hχt : tsupport χ ⊆ Metric.closedBall x0 (2 * δ) :=
    closure_minimal (fun x hx => Metric.mem_closedBall.2 (by rw [Real.dist_eq]; exact (hχs x hx).le))
      Metric.isClosed_closedBall
  have hχcs : HasCompactSupport χ :=
    (isCompact_closedBall x0 (2 * δ)).of_isClosed_subset (isClosed_tsupport _) hχt
  have hχ00 : tsupport χ ⊆ {0}ᶜ := hχt.trans (hball0 _ (by linarith))
  set f1 : ℝ → ℝ := fun x => f x * (1 - χ x) with hf1
  set f2 : ℝ → ℝ := fun x => f x * χ x with hf2
  have hf1c : Continuous f1 := hf.mul (continuous_const.sub hχc)
  have hf2c : Continuous f2 := hf.mul hχc
  have hf1cs : HasCompactSupport f1 := hfc.mul_right
  have hf2cs : HasCompactSupport f2 := hfc.mul_right
  have hf1s0 : tsupport f1 ⊆ tsupport f := closure_mono (Function.support_mul_subset_left _ _)
  have hf2s0 : tsupport f2 ⊆ tsupport f := closure_mono (Function.support_mul_subset_left _ _)
  have hf1s : tsupport f1 ⊆ I := by
    intro x hx
    refine ⟨hfs (hf1s0 hx), fun he => ?_⟩
    rw [mem_singleton_iff] at he
    have hz : f1 =ᶠ[𝓝 x] 0 := by
      filter_upwards [Metric.ball_mem_nhds x hδ0] with y hy
      rw [Metric.mem_ball, Real.dist_eq, he] at hy
      have h1 : |y - x0| / δ ≤ 1 := (div_le_one hδ0).2 hy.le
      have h2 : χ y = 1 := by
        show max 0 (min 1 (2 - |y - x0| / δ)) = 1
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      simp [hf1, h2]
    exact (notMem_tsupport_iff_eventuallyEq.2 hz) hx
  have hgood := hadd.2.2 f1 hf1c hf1cs hf1s
  have hχlim := hν.2.2 χ hχc hχcs hχ00
  have hχν : ∫ t, χ t ∂ν ≤ c := by
    have h1 : ∫ t, χ t ∂ν ≤ ∫ t, (Metric.closedBall x0 (2 * δ)).indicator (fun _ => (1 : ℝ)) t ∂ν := by
      refine integral_mono_of_nonneg (ae_of_all _ hχ0) ?_ (ae_of_all _ fun x => ?_)
      · rw [integrable_indicator_iff measurableSet_closedBall]
        exact integrableOn_const (hBj.trans ENNReal.ofReal_lt_top).ne
      by_cases hx : χ x = 0
      · rw [hx]
        exact indicator_nonneg (fun _ _ => zero_le_one) _
      · rw [indicator_of_mem (Metric.mem_closedBall.2 (by rw [Real.dist_eq]; exact (hχs x hx).le))]
        exact hχ1 x
    rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_one] at h1
    exact h1.trans hBjr
  have hsplit_lim : ∫ t, f t ∂lim = (∫ t, f1 t ∂lim) + ∫ t, f2 t ∂lim := by
    rw [hlimint, hlimint, hlimint, ← integral_add (hfint f1 hf1c hf1cs (hf1s0.trans hfs))
      (hfint f2 hf2c hf2cs (hf2s0.trans hfs))]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [hf1, hf2]
    ring
  have hlim2 : ‖∫ t, f2 t ∂lim‖ ≤ F * C * c := by
    rw [hlimint]
    have hi : Integrable ((Metric.closedBall x0 (2 * δ)).indicator fun _ => F * C) ν := by
      rw [integrable_indicator_iff measurableSet_closedBall]
      exact integrableOn_const (hBj.trans ENNReal.ofReal_lt_top).ne
    refine (norm_integral_le_of_norm_le hi (hae.mono fun x hxne => ?_)).trans ?_
    · by_cases hx : f2 x = 0
      · rw [hx, mul_zero, norm_zero]
        exact indicator_nonneg (fun _ _ => mul_nonneg hF0 hC0.le) _
      have hxχ := hχs x (right_ne_zero_of_mul hx)
      have hxf : x ∈ tsupport f := subset_tsupport _ (left_ne_zero_of_mul hx)
      have hxI : x ∈ I := ⟨hfs hxf, hxne⟩
      rw [indicator_of_mem (Metric.mem_closedBall.2 (by rw [Real.dist_eq]; exact hxχ.le)), norm_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm F]
      refine mul_le_mul (hnear x hxI (by linarith)) ?_ (norm_nonneg _) hC0.le
      simp only [hf2, norm_mul, Real.norm_of_nonneg (hχ0 x)]
      exact (mul_le_mul (hF x) (hχ1 x) (hχ0 x) hF0).trans_eq (mul_one _)
    · rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hBjr (mul_nonneg hF0 hC0.le)
  have hsm := small_exp.eventually_lt_const (show (0 : ℝ) < r / 4 by linarith)
  have hχev : ∀ᶠ k in atTop, ∫ t, χ t ∂lenSeq γ h k < 2 * c :=
    hχlim.eventually_lt_const (lt_of_le_of_lt hχν (by linarith))
  have h1ev := Metric.tendsto_nhds.1 hgood (ε / 4) (by linarith)
  filter_upwards [hsm, hχev, h1ev] with k hk hkχ hk1
  set n : ℕ := 2 ^ k with hn
  set h' := h + regular hWin u with hh'
  have i1 : Integrable fun x => avD γ h' n x * f1 x :=
    ((avD_cont _ _ _).mul hf1c).integrable_of_hasCompactSupport hf1cs.mul_left
  have i2 : Integrable fun x => avD γ h' n x * f2 x :=
    ((avD_cont _ _ _).mul hf2c).integrable_of_hasCompactSupport hf2cs.mul_left
  have i3 : Integrable fun x => avD γ h n x * χ x :=
    ((avD_cont _ _ _).mul hχc).integrable_of_hasCompactSupport hχcs.mul_left
  have hsplit : ∫ t, f t ∂lenSeq γ h' k = (∫ t, f1 t ∂lenSeq γ h' k) + ∫ t, f2 t ∂lenSeq γ h' k := by
    show ∫ t, f t ∂lenApp γ h' n = (∫ t, f1 t ∂lenApp γ h' n) + ∫ t, f2 t ∂lenApp γ h' n
    rw [len_int, len_int, len_int, ← integral_add i1 i2]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [hf1, hf2]
    ring
  have h2 : ‖∫ t, f2 t ∂lenSeq γ h' k‖ ≤ F * C * (2 * c) := by
    show ‖∫ t, f2 t ∂lenApp γ h' n‖ ≤ _
    rw [len_int]
    have hpt (x : ℝ) : ‖avD γ h' n x * f2 x‖ ≤ F * C * (avD γ h n x * χ x) := by
      by_cases hx : χ x = 0
      · simp [hf2, hx]
      have hxχ := hχs x hx
      have hD : avD γ h' n x ≤ C * avD γ h n x := by
        have hi1 := dens_int γ h' x n (2 * n)
        have hi2 := dens_int γ h x n (2 * n)
        unfold avD
        rw [show C * ((n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), lenDens γ h s x) =
          (n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), C * lenDens γ h s x by
            rw [intervalIntegral.integral_const_mul]; ring]
        refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (two_n n) hi1 (hi2.const_mul C)
          fun s hs => ?_) (inv_nonneg.2 (Nat.cast_nonneg n))
        rw [hh', dens_add γ h huU, mul_comm C]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by linarith)))
          (dens_nonneg _ _ _ _)
        have hsx : Real.exp (-s) < r / 4 := (Real.exp_le_exp.2 (neg_le_neg hs.1)).trans_lt hk
        have hi3 : Integrable fun z => M * tst x s z :=
          (tst x s).continuous.integrable_of_hasCompactSupport (tst x s).hasCompactSupport |>.const_mul _
        refine (integral_mono (mul_tst_int huU x s) hi3 fun z => ?_).trans_eq
          (by rw [integral_const_mul, tst_mass, mul_one])
        show u z * tst x s z ≤ M * tst x s z
        rcases eq_or_ne (atScale edgeBump x s z) 0 with h0 | h0
        · rw [tst_apply, h0, mul_zero, mul_zero]
        obtain ⟨hzU, hzx⟩ := atScale_up h0
        rw [tst_apply]
        refine mul_le_mul_of_nonneg_right (hM z (Or.inl hzU) ?_) (atScale_nonneg _ _ _)
        have h3 := norm_add_le (z - x) ((x : ℂ) - x0)
        rw [sub_add_sub_cancel, ← Complex.ofReal_sub x, Complex.norm_real, Real.norm_eq_abs] at h3
        linarith
      rw [norm_mul, Real.norm_of_nonneg (avD_nonneg _ _ _ _)]
      have h4 : ‖f2 x‖ ≤ F * χ x := by
        simp only [hf2, norm_mul, Real.norm_of_nonneg (hχ0 x)]
        exact mul_le_mul_of_nonneg_right (hF x) (hχ0 x)
      refine (mul_le_mul hD h4 (norm_nonneg _) (mul_nonneg hC0.le (avD_nonneg _ _ _ _))).trans_eq ?_
      ring
    refine (norm_integral_le_of_norm_le (i3.const_mul _) (ae_of_all _ hpt)).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hF0 hC0.le)
    rw [← len_int]
    exact hkχ.le
  have hfin : F * C * (2 * c) + F * C * c < 3 * ε / 4 := by
    have h1 : F * C * c ≤ (F + 1) * (C + 1) * c :=
      mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (by linarith) hC0.le (by linarith)) hc0.le
    have h2 : (F + 1) * (C + 1) * c = ε / 4 := by
      rw [hc]
      field_simp
    have e : F * C * (2 * c) + F * C * c = 3 * (F * C * c) := by ring
    rw [e]
    rcases lt_or_ge (F * C * c) (ε / 4) with h3 | h3
    · linarith
    exfalso
    have h4 : F * C * c < (F + 1) * (C + 1) * c :=
      mul_lt_mul_of_pos_right (mul_lt_mul'' (lt_add_one F) (lt_add_one C) hF0 hC0.le) hc0
    linarith
  rw [hsplit, hsplit_lim, dist_eq_norm]
  have hk1' : ‖(∫ t, f1 t ∂lenSeq γ h' k) - ∫ t, f1 t ∂lim‖ < ε / 4 := by
    rwa [dist_eq_norm] at hk1
  have e : (∫ t, f1 t ∂lenSeq γ h' k) + (∫ t, f2 t ∂lenSeq γ h' k) -
      ((∫ t, f1 t ∂lim) + ∫ t, f2 t ∂lim) =
      ((∫ t, f1 t ∂lenSeq γ h' k) - ∫ t, f1 t ∂lim) +
        ((∫ t, f2 t ∂lenSeq γ h' k) - ∫ t, f2 t ∂lim) := by ring
  rw [e]
  refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))) ?_
  linarith

/-! ## Reflection -/

def rho : ℂ ≃L[ℝ] ℂ := Complex.conjCLE.trans (ContinuousLinearEquiv.neg ℝ)

theorem rho_apply (z : ℂ) : rho z = -star z := rfl

theorem rho_up (z : ℂ) : rho z ∈ points hWin ↔ z ∈ points hWin := by
  show 0 < (rho z).im ↔ 0 < z.im
  rw [rho_apply, Complex.neg_im, show (star z).im = -z.im from Complex.conj_im z, neg_neg]

def refl (h : HField) : HField := h.comp (IGBlueprint.Lib.N28_3.halfPlaneComp rho rho_up)

theorem refl_apply (h : HField) (φ : HTest) :
    refl h φ = h (IGBlueprint.Lib.N28_3.halfPlaneComp rho rho_up φ) := rfl

theorem edgeBump_rho (w : ℂ) : edgeBump (-star w) = edgeBump w := by
  unfold edgeBump
  have h : ‖4 * (-star w - Complex.I / 2)‖ = ‖4 * (w - Complex.I / 2)‖ := by
    have e : -star w - Complex.I / 2 = -star (w - Complex.I / 2) := by
      rw [star_sub, show star (Complex.I / 2) = -(Complex.I / 2) by
        rw [star_div₀, show star Complex.I = -Complex.I from Complex.conj_I, star_ofNat, neg_div]]
      ring
    rw [e, norm_mul, norm_mul, norm_neg, norm_star]
  unfold radialMollifier
  rw [h]

theorem atScale_rho (x s : ℝ) (z : ℂ) :
    atScale edgeBump x s (-star z) = atScale edgeBump ((-x : ℝ) : ℂ) s z := by
  unfold atScale
  have e : (Real.exp s : ℂ) * (-star z - x) = -star ((Real.exp s : ℂ) * (z - ((-x : ℝ) : ℂ))) := by
    rw [star_mul', star_sub, show star (Real.exp s : ℂ) = Real.exp s from Complex.conj_ofReal _,
      show star ((-x : ℝ) : ℂ) = ((-x : ℝ) : ℂ) from Complex.conj_ofReal _, Complex.ofReal_neg]
    ring
  rw [e, edgeBump_rho]

theorem tst_rho (x s : ℝ) : IGBlueprint.Lib.N28_3.halfPlaneComp rho rho_up (tst x s) = tst (-x) s := by
  ext z
  rw [IGBlueprint.Lib.N28_3.halfPlaneComp_apply, tst_apply, tst_apply, rho_apply, atScale_rho]

theorem dens_refl (γ : ℝ) (h : HField) (s x : ℝ) : lenDens γ (refl h) s x = lenDens γ h s (-x) := by
  show Real.exp _ * Real.exp (γ / 2 * refl h (tst x s)) = Real.exp _ * Real.exp (γ / 2 * h (tst (-x) s))
  rw [refl_apply, tst_rho]

theorem refl_lim (γ : ℝ) {h : HField} {ν : Measure ℝ}
    (hν : QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ h) ν) :
    QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ (refl h)) (ν.map (Homeomorph.neg ℝ)) := by
  have hpre : ∀ s : Set ℝ, ν.map (Homeomorph.neg ℝ) s = ν (Neg.neg ⁻¹' s) :=
    fun s => (Homeomorph.neg ℝ).toMeasurableEquiv.map_apply s
  have h00 : Neg.neg ⁻¹' ({0}ᶜ : Set ℝ) = {0}ᶜ := by
    ext x
    simp
  refine ⟨?_, fun K hK hK0 => ?_, fun f hf hfc hfs => ?_⟩
  · rw [hpre, preimage_compl, h00]
    exact hν.1
  · rw [hpre]
    refine hν.2.1 _ ((Homeomorph.neg ℝ).isCompact_preimage.2 hK) ?_
    rw [← h00]
    exact preimage_mono hK0
  set g : ℝ → ℝ := fun x => f (-x) with hg
  have hgc : Continuous g := hf.comp continuous_neg
  have hgcs : HasCompactSupport g := hfc.comp_homeomorph (Homeomorph.neg ℝ)
  have hgs : tsupport g ⊆ {0}ᶜ := by
    have : tsupport g = (Homeomorph.neg ℝ) ⁻¹' tsupport f := tsupport_comp_eq_preimage f (Homeomorph.neg ℝ)
    rw [this, ← h00]
    exact preimage_mono hfs
  have htar : ∫ t, f t ∂ν.map (Homeomorph.neg ℝ) = ∫ t, g t ∂ν :=
    (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding.integral_map f
  rw [htar]
  refine (hν.2.2 g hgc hgcs hgs).congr fun k => ?_
  show ∫ t, g t ∂lenApp γ h (2 ^ k) = ∫ t, f t ∂lenApp γ (refl h) (2 ^ k)
  rw [len_int, len_int]
  have e : ∀ x, avD γ (refl h) (2 ^ k) x = avD γ h (2 ^ k) (-x) := by
    intro x
    unfold avD
    simp_rw [dens_refl]
  simp_rw [e]
  rw [← integral_neg_eq_self (fun t => avD γ h (2 ^ k) t * g t) volume]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [hg, neg_neg]

theorem flip_refl (h : HField) : flipFld h = refl h := by
  have key : ∀ φ : HTest, refl h φ = h (asTest hWin fun z => φ (-star z)) := by
    intro φ
    have e : asTest hWin (fun z => φ (-star z)) = IGBlueprint.Lib.N28_3.halfPlaneComp rho rho_up φ :=
      by
        have hex : ∃ ψ : HTest, ∀ z, ψ z = φ (-star z) :=
          ⟨IGBlueprint.Lib.N28_3.halfPlaneComp rho rho_up φ, fun z => rfl⟩
        ext z
        exact Classical.epsilon_spec (p := fun ψ : HTest => ∀ z, ψ z = φ (-star z)) hex z
    rw [refl_apply, e]
  have h2 := Classical.epsilon_spec (p := fun k : HField => ∀ φ : HTest, k φ = h (asTest hWin fun z => φ (-star z)))
    ⟨refl h, key⟩
  refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
  rw [key]
  exact h2 φ

end MoT.Pf.S24_N14
