import MoT.Pf.S17_N17_3
import LQGMetric.Field.MeasurableAvg

/-!
# 23.T9, the radial part: the first-hit chart of the cone fixes the scale

A field of the cone, moved by `z ↦ c z`, is again in the first-hit chart only if `|c| = 1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib TopologicalSpace
open scoped NNReal ENNReal Real Distributions

namespace MoT.Pf.S23_T9

open MoT MoT.Sfc MoT.Anc MoT.Pf.S17_N17_3b MoT.Pf.S17_N17_3

/-! ## Radial test functions -/

def bmp (n : ℕ) : ContDiffBump (1 : ℝ) :=
  ⟨((n : ℝ) + 3)⁻¹ / 2, ((n : ℝ) + 3)⁻¹, by positivity, by
    have : (0 : ℝ) < ((n : ℝ) + 3)⁻¹ := by positivity
    linarith⟩

theorem bmp_rOut (n : ℕ) : (bmp n).rOut = ((n : ℝ) + 3)⁻¹ := rfl

theorem rOut_le (n : ℕ) : (bmp n).rOut ≤ 1 / 3 := by
  rw [bmp_rOut, one_div]
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact inv_anti₀ (by norm_num) (by linarith)

def raw (n : ℕ) (z : ℂ) : ℝ := bmp n (‖z‖ ^ 2)

theorem contDiff_raw (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (raw n) :=
  (bmp n).contDiff.comp (contDiff_norm_sq ℝ)

theorem raw_ne {n : ℕ} {z : ℂ} (h : raw n z ≠ 0) : |‖z‖ ^ 2 - 1| < (bmp n).rOut := by
  have : ‖z‖ ^ 2 ∈ Function.support (bmp n) := h
  rwa [(bmp n).support_eq, mem_ball, Real.dist_eq] at this

theorem raw_bounds {n : ℕ} {z : ℂ} (h : raw n z ≠ 0) : 1 / 2 < ‖z‖ ∧ ‖z‖ < 2 := by
  have h1 := abs_lt.1 ((raw_ne h).trans_le (rOut_le n))
  have h0 := norm_nonneg z
  constructor <;> nlinarith [h1.1, h1.2]

theorem raw_nonneg (n : ℕ) (z : ℂ) : 0 ≤ raw n z := (bmp n).nonneg

theorem compact_of_bounds {f : ℂ → ℝ} {r : ℝ} (h : ∀ z, f z ≠ 0 → ‖z‖ ≤ r) : HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) r) fun z hz => by
    by_contra hne
    exact hz (mem_closedBall_zero_iff.2 (h z hne))

def nrm (n : ℕ) : ℝ := ∫ z, raw n z

theorem nrm_pos (n : ℕ) : 0 < nrm n := by
  refine (contDiff_raw n).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
    (compact_of_bounds fun z h => (raw_bounds h).2.le) (fun z => raw_nonneg n z) ?_
  show bmp n (‖(1 : ℂ)‖ ^ 2) ≠ 0
  rw [norm_one, one_pow, (bmp n).one_of_mem_closedBall (mem_closedBall_self (bmp n).rIn_pos.le)]
  exact one_ne_zero

def base (n : ℕ) (z : ℂ) : ℝ := raw n z / nrm n

theorem base_nonneg (n : ℕ) (z : ℂ) : 0 ≤ base n z := div_nonneg (raw_nonneg n z) (nrm_pos n).le

theorem base_bounds {n : ℕ} {z : ℂ} (h : base n z ≠ 0) : 1 / 2 < ‖z‖ ∧ ‖z‖ < 2 :=
  raw_bounds fun h0 => h (by rw [base, h0, zero_div])

theorem contDiff_base (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (base n) := (contDiff_raw n).div_const _

theorem integral_base (n : ℕ) : ∫ z, base n z = 1 := by
  unfold base
  rw [integral_div]
  exact div_self (nrm_pos n).ne'

theorem base_radial (n : ℕ) {y z : ℂ} (h : ‖y‖ = ‖z‖) : base n y = base n z := by
  simp [base, raw, h]

/-- The radial test function at radius `e^s`. -/
def fam (n : ℕ) (s : ℝ) (z : ℂ) : ℝ := Real.exp (-2 * s) * base n ((Real.exp (-s) : ℂ) * z)

theorem norm_exp_mul (s : ℝ) (z : ℂ) : ‖(Real.exp s : ℂ) * z‖ = Real.exp s * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem fam_bound {n : ℕ} {s : ℝ} {z : ℂ} (h : fam n s z ≠ 0) : ‖z‖ ≤ 2 * Real.exp s := by
  have hb : base n ((Real.exp (-s) : ℂ) * z) ≠ 0 := fun h0 => h (by rw [fam, h0, mul_zero])
  have h1 := (base_bounds hb).2
  rw [norm_exp_mul, Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _)] at h1
  linarith

theorem contDiff_fam2 (n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry fun (p z : ℂ) => fam n p.re z) := by
  have hre : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℂ × ℂ => q.1.re :=
    Complex.reCLM.contDiff.comp contDiff_fst
  have he : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℂ × ℂ => (Real.exp (-q.1.re) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp hre.neg.exp
  exact ((contDiff_const.mul hre).exp).mul ((contDiff_base n).comp (he.mul contDiff_snd))

theorem contDiff_fam (n : ℕ) (s : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fam n s) :=
  contDiff_const.mul ((contDiff_base n).comp (contDiff_const.mul contDiff_id))

def tst (n : ℕ) (s : ℝ) : Test (⊤ : Window) :=
  ⟨fam n s, contDiff_fam n s, compact_of_bounds fun _ h => fam_bound h, subset_univ _⟩

theorem tst_apply (n : ℕ) (s : ℝ) (z : ℂ) : tst n s z = fam n s z := rfl

theorem continuous_tst (n : ℕ) : Continuous (tst n) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  set M := s₀ + 1 with hM
  let K : Compacts ℂ := ⟨closedBall 0 (2 * Real.exp M), isCompact_closedBall _ _⟩
  have hs : ∀ s : Iic M, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fam n s) := fun s => contDiff_fam n s
  have hK : ∀ s : Iic M, ∀ y ∉ (K : Set ℂ), fam n s y = 0 := by
    intro s y hy
    by_contra h
    refine hy (mem_closedBall_zero_iff.2 ((fam_bound h).trans ?_))
    have := Real.exp_le_exp.2 (show (s : ℝ) ≤ M from s.2)
    linarith
  have hD : ∀ i : ℕ, Continuous fun p : Iic M × ℂ => iteratedFDeriv ℝ i (fam n p.1) p.2 := by
    intro i
    have h := LQGMetric.continuous_iteratedFDeriv_snd (contDiff_fam2 n) i
    exact h.comp (f := fun p : Iic M × ℂ => (((p.1 : ℝ) : ℂ), p.2))
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  have : WeaklyLocallyCompactSpace (Iic M) := isClosed_Iic.isClosedEmbedding_subtypeVal.weaklyLocallyCompactSpace
  have hc := LQGMetric.continuous_testFamK K (fun (s : Iic M) z => fam n s z) hs hK hD
  have e : (fun s : Iic M => tst n s) = LQGMetric.ofSuppC K ∘ LQGMetric.testFamK K _ hs hK := by
    funext s
    ext y
    rfl
  have h2 : Continuous fun s : Iic M => tst n s := by
    rw [e]; exact (LQGMetric.ofSuppC K).continuous.comp hc
  exact (continuousOn_iff_continuous_domRestrict.2 h2).continuousAt (Iic_mem_nhds (by linarith))

/-! ## Averages of the radial function -/

/-- The average of `X` near `s` against the `n`-th weight. -/
def av (X : ℝ → ℝ) (n : ℕ) (s : ℝ) : ℝ := ∫ u, base n u * X (s + Real.log ‖u‖)

def lg (n : ℕ) : ℝ := ∫ u, base n u * Real.log ‖u‖

theorem cont_weighted (n : ℕ) {f : ℂ → ℝ} (hf : ContinuousOn f {0}ᶜ) : Continuous fun u => base n u * f u := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  by_cases h : u = 0
  · have : (fun v => base n v * f v) =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      subst h
      filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with v hv
      have : base n v = 0 := by
        by_contra hne
        exact absurd (mem_ball_zero_iff.1 hv) (not_lt.2 (base_bounds hne).1.le)
      simp [this]
    exact continuousAt_const.congr this.symm
  · exact (contDiff_base n).continuous.continuousAt.mul (hf.continuousAt (isOpen_compl_singleton.mem_nhds h))

theorem int_weighted (n : ℕ) {f : ℂ → ℝ} (hf : ContinuousOn f {0}ᶜ) : Integrable fun u => base n u * f u :=
  (cont_weighted n hf).integrable_of_hasCompactSupport
    (compact_of_bounds (r := 2) fun z h => (base_bounds fun h0 => h (by rw [h0, zero_mul])).2.le)

theorem cont_log : ContinuousOn (fun u : ℂ => Real.log ‖u‖) {0}ᶜ :=
  continuous_norm.continuousOn.log fun _ hz => norm_ne_zero_iff.2 hz

theorem integral_fam_mul (n : ℕ) (s : ℝ) (g : ℂ → ℝ) :
    ∫ z, g z * fam n s z = ∫ u, base n u * g ((Real.exp s : ℂ) * u) := by
  have h := Measure.integral_comp_smul (volume : Measure ℂ) (fun z => g z * fam n s z) (Real.exp s)
  rw [Complex.finrank_real_complex] at h
  have e : ∀ u : ℂ, g (Real.exp s • u) * fam n s (Real.exp s • u) =
      (Real.exp s ^ 2)⁻¹ * (base n u * g ((Real.exp s : ℂ) * u)) := by
    intro u
    have h1 : (Real.exp (-s) : ℂ) * (Real.exp s • u) = u := by
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        Complex.ofReal_one, one_mul]
    have h2 : Real.exp (-2 * s) = (Real.exp s ^ 2)⁻¹ := by
      rw [sq, ← Real.exp_add, ← Real.exp_neg]; ring_nf
    rw [fam, h1, h2, Complex.real_smul]
    ring
  simp only [e] at h
  rw [integral_const_mul, abs_of_pos (by positivity), smul_eq_mul] at h
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 (Real.exp_pos s).ne')) h).symm

theorem integral_fam (n : ℕ) (s : ℝ) : ∫ z, fam n s z = 1 := by
  have h := integral_fam_mul n s (fun _ => 1)
  simpa only [one_mul, mul_one, integral_base] using h

theorem integral_gR (γ : ℝ) {X : ℝ → ℝ} (hX : Continuous X) (n : ℕ) (s : ℝ) :
    ∫ z, gR γ X z * fam n s z = av X n s - Q γ * (s + lg n) := by
  rw [integral_fam_mul]
  have e : ∀ u : ℂ, base n u * gR γ X ((Real.exp s : ℂ) * u) =
      base n u * X (s + Real.log ‖u‖) - Q γ * (s * base n u + base n u * Real.log ‖u‖) := by
    intro u
    by_cases hu : u = 0
    · have : base n u = 0 := by
        by_contra hne
        have := (base_bounds hne).1
        rw [hu, norm_zero] at this
        norm_num at this
      simp [this]
    · have h1 : Real.log ‖(Real.exp s : ℂ) * u‖ = s + Real.log ‖u‖ := by
        rw [norm_exp_mul, Real.log_mul (Real.exp_pos s).ne' (norm_ne_zero_iff.2 hu), Real.log_exp]
      rw [gR, h1]; ring
  simp only [e]
  have i1 : Integrable fun u => base n u * X (s + Real.log ‖u‖) :=
    int_weighted n (hX.comp_continuousOn (continuousOn_const.add cont_log))
  have i2 : Integrable fun u => s * base n u := by
    have := int_weighted n (f := fun _ => 1) continuousOn_const
    simp only [mul_one] at this
    exact this.const_mul s
  have i3 : Integrable fun u => base n u * Real.log ‖u‖ := int_weighted n cont_log
  have i4 : Integrable fun u => Q γ * (s * base n u + base n u * Real.log ‖u‖) := (i2.add i3).const_mul (Q γ)
  rw [integral_sub i1 i4, integral_const_mul, integral_add i2 i3, integral_const_mul, integral_base, mul_one]
  rfl

theorem tendsto_av {X : ℝ → ℝ} (hX : Continuous X) (M : ℝ) :
    TendstoUniformlyOn (fun n s => av X n s) X atTop (Ioo (-M) M) := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  have hu : UniformContinuousOn X (Icc (-M - 1) (M + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hX.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu (ε / 2) (half_pos hε)
  have hl : ContinuousAt (fun x : ℝ => Real.log x / 2) 1 :=
    (Real.continuousAt_log one_ne_zero).div_const 2
  obtain ⟨η, hη, h'⟩ := Metric.continuousAt_iff.1 hl (min δ 1) (lt_min hδ one_pos)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
  refine eventually_atTop.2 ⟨N, fun n hn s hs => ?_⟩
  have hr : (bmp n).rOut < η := by
    refine lt_of_le_of_lt ?_ hN
    rw [bmp_rOut, one_div]
    have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
    exact inv_anti₀ (by positivity) (by linarith)
  have hpt : ∀ u : ℂ, ‖base n u * (X (s + Real.log ‖u‖) - X s)‖ ≤ (ε / 2) * base n u := by
    intro u
    by_cases hb : base n u = 0
    · simp [hb]
    have h1 := raw_ne (n := n) (z := u) fun h0 => hb (by simp [base, h0])
    have h2 := h' (x := ‖u‖ ^ 2) (by rw [Real.dist_eq]; exact h1.trans hr)
    rw [Real.log_one, zero_div, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero,
      Real.dist_0_eq_abs] at h2
    have h4 := abs_lt.1 (h2.trans_le (min_le_right _ _))
    have h3 := h (s + Real.log ‖u‖) ⟨by linarith [hs.1, h4.1], by linarith [hs.2, h4.2]⟩ s
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
      (by rw [Real.dist_eq, add_sub_cancel_left]; exact h2.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at h3
    rw [norm_mul, Real.norm_of_nonneg (base_nonneg n u), Real.norm_eq_abs, mul_comm (ε / 2)]
    exact mul_le_mul_of_nonneg_left h3.le (base_nonneg n u)
  have i1 : Integrable fun u => base n u * X (s + Real.log ‖u‖) :=
    int_weighted n (hX.comp_continuousOn (continuousOn_const.add cont_log))
  have i0 : Integrable (base n) := by
    have := int_weighted n (f := fun _ => 1) continuousOn_const
    simpa only [mul_one] using this
  have e : av X n s - X s = ∫ u, base n u * (X (s + Real.log ‖u‖) - X s) := by
    simp only [mul_sub]
    rw [integral_sub i1 (i0.mul_const _), integral_mul_const, integral_base, one_mul]
    rfl
  rw [dist_comm, Real.dist_eq, e, ← Real.norm_eq_abs]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (i0.const_mul (ε / 2)) (ae_of_all _ hpt)) ?_
  rw [integral_const_mul, integral_base, mul_one]
  exact half_lt_self hε

/-! ## The change `z ↦ c z` -/

theorem chg_tst (γ : ℝ) {c : ℂ} (hc : c ≠ 0) (h : PlaneField) (n : ℕ) (s : ℝ) :
    chg γ ⊤ (mulChart c) h (tst n s) = h (tst n (s + Real.log ‖c‖)) + Q γ * Real.log ‖c‖ := by
  set f : ℂ → ℂ := mulChart c with hf
  have hinj : Function.Injective f := fun x y hxy => mul_left_cancel₀ hc hxy
  have huniv : points (⊤ : Window) = univ := rfl
  have himg : f '' points (⊤ : Window) = univ := by
    rw [huniv]
    exact eq_univ_of_forall fun y => ⟨c⁻¹ * y, mem_univ _, mul_inv_cancel_left₀ hc y⟩
  have hinv : Function.invFunOn f (points (⊤ : Window)) = fun y => c⁻¹ * y := by
    funext y
    have h1 : ∃ x ∈ points (⊤ : Window), f x = y := ⟨c⁻¹ * y, mem_univ _, mul_inv_cancel_left₀ hc y⟩
    exact hinj ((Function.invFunOn_eq h1).trans (mul_inv_cancel_left₀ hc y).symm)
  have hderiv : ∀ z, deriv f z = c := fun z => by
    have := ((hasDerivAt_id z).const_mul c).deriv
    rw [mul_one] at this
    exact this
  obtain ⟨P, hP, -, hform⟩ := PlaneTurn.pullAdd_formula_with_testValues (U := (⊤ : Window)) (V := (⊤ : Window))
    (f := f) (differentiable_id.const_mul c).differentiableOn hinj.injOn (mapsTo_univ _ _)
  have hcorr : corr γ f = fun _ => Q γ * Real.log ‖c‖ := by
    funext z; rw [corr, hderiv]
  have hPt : P (tst n s) = tst n (s + Real.log ‖c‖) := by
    ext y
    rw [hP, himg, indicator_of_mem (mem_univ _), hinv]
    have h3 : deriv (fun y => c⁻¹ * y) y = c⁻¹ := by simpa using ((hasDerivAt_id y).const_mul c⁻¹).deriv
    have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
    have h4 : base n ((Real.exp (-s) : ℂ) * (c⁻¹ * y)) =
        base n ((Real.exp (-(s + Real.log ‖c‖)) : ℂ) * y) := by
      refine base_radial n ?_
      rw [norm_exp_mul, norm_exp_mul, norm_mul, norm_inv, neg_add, Real.exp_add, Real.exp_neg (Real.log ‖c‖),
        Real.exp_log hc0, mul_assoc]
    have h5 : ‖c⁻¹‖ ^ 2 * Real.exp (-2 * s) = Real.exp (-2 * (s + Real.log ‖c‖)) := by
      rw [show -2 * (s + Real.log ‖c‖) = -2 * s + (-Real.log ‖c‖ + -Real.log ‖c‖) by ring, Real.exp_add,
        Real.exp_add (-Real.log ‖c‖), Real.exp_neg (Real.log ‖c‖), Real.exp_log hc0, norm_inv]
      ring
    rw [h3, tst_apply, tst_apply, fam, fam, h4, ← mul_assoc, h5]
  unfold chg
  rw [hform _ (by rw [hcorr]; exact continuousOn_const) h, hPt, hcorr]
  simp only
  rw [integral_const_mul]
  simp only [tst_apply, integral_fam, mul_one]

/-! ## The lateral field does not see radial functions -/

theorem int_latC (n : ℕ) (s : ℝ) (z : ℂ) : Integrable fun w => latC z w * fam n s w := by
  have hf := (contDiff_fam n s).continuous
  have hfc : HasCompactSupport (fam n s) := compact_of_bounds fun _ h => fam_bound h
  have h1 : Integrable fun w => Real.log ‖z - w‖ * fam n s w := by
    have hl : LocallyIntegrable fun w : ℂ => Real.log ‖w - z‖ := by
      have := QuantumZipper.K3.locallyIntegrable_log_norm
      refine locallyIntegrable_iff.2 fun K hK => ?_
      have h := this.integrableOn_isCompact (hK.image (continuous_id.sub (continuous_const (y := z))))
      exact ((measurePreserving_sub_right volume z).integrableOn_image
        (Homeomorph.subRight z).measurableEmbedding).1 h
    have := hl.integrable_smul_right_of_hasCompactSupport hf hfc
    refine this.congr (ae_of_all _ fun w => ?_)
    simp only [smul_eq_mul, norm_sub_rev]
  have h2 : Integrable fun w => Real.log (max ‖z‖ ‖w‖) * fam n s w := by
    have h0 : ∀ w, ‖w‖ < Real.exp s / 2 → fam n s w = 0 := by
      intro w hw
      by_contra h
      have hb : base n ((Real.exp (-s) : ℂ) * w) ≠ 0 := fun h0 => h (by rw [fam, h0, mul_zero])
      have h1 := (base_bounds hb).1
      rw [norm_exp_mul, Real.exp_neg, ← div_eq_inv_mul, lt_div_iff₀ (Real.exp_pos _)] at h1
      linarith
    have hcont : Continuous fun w => Real.log (max ‖z‖ ‖w‖) * fam n s w := by
      refine continuous_iff_continuousAt.2 fun w => ?_
      by_cases h : w = 0
      · have : (fun v => Real.log (max ‖z‖ ‖v‖) * fam n s v) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
          subst h
          filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < Real.exp s / 2 by positivity)] with v hv
          rw [h0 v (mem_ball_zero_iff.1 hv), mul_zero]
        exact continuousAt_const.congr this.symm
      · refine ContinuousAt.mul (ContinuousAt.log (by fun_prop) ?_) hf.continuousAt
        exact (lt_max_of_lt_right (norm_pos_iff.2 h)).ne'
    exact hcont.integrable_of_hasCompactSupport hfc.mul_left
  refine (h2.sub h1).congr (ae_of_all _ fun w => ?_)
  simp only [Pi.sub_apply, latC]
  ring

theorem angle_latC (z w : ℂ) (hw : w ≠ 0) :
    ∫ θ in (0 : ℝ)..2 * π, latC z (Complex.exp (θ * Complex.I) * w) = 0 := by
  set r := ‖w‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hw
  set F : ℝ → ℝ := fun θ => Real.log ‖circleMap 0 r θ - z‖ with hF
  have hper : Function.Periodic F (2 * π) := fun θ => by
    simp only [hF, (periodic_circleMap 0 r) θ]
  have e : ∀ θ : ℝ, latC z (Complex.exp (θ * Complex.I) * w) = -F (θ + Complex.arg w) + Real.log (max ‖z‖ r) := by
    intro θ
    have h1 : Complex.exp (θ * Complex.I) * w = circleMap 0 r (θ + Complex.arg w) := by
      rw [circleMap_zero]
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
      rw [← hr, Complex.ofReal_add, add_mul, Complex.exp_add]
      ring
    have h2 : ‖Complex.exp (θ * Complex.I) * w‖ = r := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [latC, h2, hF]
    simp only
    rw [← h1, norm_sub_rev]
  have hav : Real.circleAverage (fun x => Real.log ‖x - z‖) 0 r = Real.log (max ‖z‖ r) := by
    rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr0.ne', zero_sub, norm_neg]
    rcases le_total ‖z‖ r with h | h
    · rw [max_eq_right h, Real.posLog_eq_zero_iff _ |>.2, add_zero]
      rw [abs_of_nonneg (by positivity), inv_mul_le_iff₀ hr0, mul_one]
      exact h
    · have hz0 : 0 < ‖z‖ := hr0.trans_le h
      rw [max_eq_left h, Real.posLog_eq_log, Real.log_mul (inv_ne_zero hr0.ne') hz0.ne', Real.log_inv,
        add_neg_cancel_left]
      rw [abs_of_nonneg (by positivity), le_inv_mul_iff₀ hr0, mul_one]
      exact h
  have hint : IntervalIntegrable F volume 0 (2 * π) := by
    have := circleIntegrable_log_norm_meromorphicOn (f := fun x : ℂ => x - z) (c := 0) (R := r)
      (fun x _ => (analyticAt_id.sub analyticAt_const).meromorphicAt)
    exact this
  have hint' : IntervalIntegrable (fun θ => F (θ + Complex.arg w)) volume 0 (2 * π) := by
    have h := (hper.intervalIntegrable₀ Real.two_pi_pos.ne' hint (Complex.arg w) (2 * π + Complex.arg w)).comp_add_right
      (Complex.arg w)
    simpa using h
  have hshift : ∫ θ in (0 : ℝ)..2 * π, F (θ + Complex.arg w) = ∫ θ in (0 : ℝ)..2 * π, F θ := by
    rw [intervalIntegral.integral_comp_add_right F, zero_add, add_comm (2 * π)]
    simpa using hper.intervalIntegral_add_eq (Complex.arg w) 0
  simp only [e]
  rw [intervalIntegral.integral_add (f := fun θ => -F (θ + Complex.arg w)) hint'.neg intervalIntegrable_const, intervalIntegral.integral_neg, hshift,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← hav, Real.circleAverage_def, smul_eq_mul, ← hF,
    mul_inv_cancel_left₀ Real.two_pi_pos.ne', neg_add_cancel]

theorem integral_latC (n : ℕ) (s : ℝ) (z : ℂ) : ∫ w, latC z w * fam n s w = 0 := by
  set G : ℂ → ℝ := fun w => latC z w * fam n s w with hG
  have hGi : Integrable G := int_latC n s z
  have hrad : ∀ (θ : ℝ) (w : ℂ), fam n s (Complex.exp (θ * Complex.I) * w) = fam n s w := by
    intro θ w
    rw [fam, fam]
    congr 1
    refine base_radial n ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hrot : ∀ θ : ℝ, MeasurePreserving (fun w : ℂ => Complex.exp (θ * Complex.I) * w) volume volume ∧
      MeasurableEmbedding fun w : ℂ => Complex.exp (θ * Complex.I) * w := by
    intro θ
    have e : (fun w : ℂ => Complex.exp (θ * Complex.I) * w) = rotation (Circle.exp θ) := by
      funext w; rw [rotation_apply, Circle.coe_exp]
    rw [e]
    exact ⟨(rotation (Circle.exp θ)).measurePreserving, (rotation (Circle.exp θ)).toHomeomorph.measurableEmbedding⟩
  have hI : ∀ θ : ℝ, ∫ w, G (Complex.exp (θ * Complex.I) * w) = ∫ w, G w := fun θ =>
    (hrot θ).1.integral_comp (hrot θ).2 G
  set ν : Measure ℝ := volume.restrict (Ioc 0 (2 * π)) with hν
  have hGm : Measurable G := by
    have h1 : Measurable fun w => latC z w := by unfold latC; fun_prop
    exact h1.mul (contDiff_fam n s).continuous.measurable
  have hm : Measurable fun p : ℝ × ℂ => G (Complex.exp (p.1 * Complex.I) * p.2) :=
    hGm.comp (by fun_prop)
  have hint : Integrable (fun p : ℝ × ℂ => G (Complex.exp (p.1 * Complex.I) * p.2)) (ν.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2
      ⟨ae_of_all _ fun θ => ((hrot θ).1.integrable_comp_emb (hrot θ).2).2 hGi, ?_⟩
    have e : (fun θ : ℝ => ∫ w, ‖G (Complex.exp (θ * Complex.I) * w)‖) = fun _ => ∫ w, ‖G w‖ := by
      funext θ
      exact (hrot θ).1.integral_comp (hrot θ).2 fun w => ‖G w‖
    rw [e]
    exact integrable_const _
  have h1 : ∫ θ, ∫ w, G (Complex.exp (θ * Complex.I) * w) ∂volume ∂ν = (2 * π) * ∫ w, G w := by
    simp only [hI]
    rw [integral_const, hν, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le Real.two_pi_pos.le,
      sub_zero, smul_eq_mul]
  have h2 : ∫ w, ∫ θ, G (Complex.exp (θ * Complex.I) * w) ∂ν ∂volume = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℂ))] with w hw
    have e : ∀ θ : ℝ, G (Complex.exp (θ * Complex.I) * w) =
        latC z (Complex.exp (θ * Complex.I) * w) * fam n s w := by
      intro θ; simp only [hG, hrad]
    simp only [e, Pi.zero_apply]
    rw [integral_mul_const, hν, ← intervalIntegral.integral_of_le Real.two_pi_pos.le, angle_latC z w hw, zero_mul]
  have h3 := integral_integral_swap (f := fun θ w => G (Complex.exp (θ * Complex.I) * w)) (μ := ν) (ν := volume) hint
  rw [h1, h2] at h3
  exact (mul_eq_zero.1 h3).resolve_left Real.two_pi_pos.ne'

theorem ae_lat_zero (n : ℕ) (s : ℝ) : ∀ᵐ Y ∂gaussField ⊤ latC, Y (tst n s) = 0 := by
  have hm : Measurable fun Y : PlaneField => Y (tst n s) :=
    IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id _
  by_cases H : ∃ P, IsGaussField ⊤ latC P
  swap
  · unfold gaussField
    rw [dite_eq_right H]
    exact (ae_dirac_iff (hm (measurableSet_singleton 0))).2 rfl
  have hs := MoT.gaussField_spec H
  have hlaw : (gaussField ⊤ latC).map (fun Y => Y (tst n s)) = Measure.dirac 0 := by
    have := hs.1
    have : IsProbabilityMeasure ((gaussField ⊤ latC).map fun Y => Y (tst n s)) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    refine Measure.ext_of_charFun ?_
    funext t
    have h := hs.2 (t • tst n s)
    have h0 : ∫ z, ∫ w, latC z w * (t • tst n s) z * (t • tst n s) w = 0 := by
      have e : ∀ z w : ℂ, latC z w * (t • tst n s) z * (t • tst n s) w =
          (t * t * fam n s z) * (latC z w * fam n s w) := by
        intro z w
        show latC z w * (t * fam n s z) * (t * fam n s w) = _
        ring
      simp only [e, integral_const_mul, integral_latC, mul_zero, integral_zero]
    rw [h0] at h
    have e2 : charGaussian 0 0 = 1 := by simp [charGaussian]
    rw [e2] at h
    rw [charFun_dirac, inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, charFun_apply_real,
      integral_map hm.aemeasurable (by fun_prop), ← h]
    refine integral_congr_ae (ae_of_all _ fun Y => ?_)
    show Complex.exp ((t : ℂ) * (Y (tst n s) : ℂ) * Complex.I) = cis (Y (t • tst n s))
    rw [map_smul, smul_eq_mul, cis]
    push_cast
    ring_nf
  have h : ∀ᵐ x ∂(gaussField ⊤ latC).map (fun Y => Y (tst n s)), x = 0 := by
    rw [hlaw, ae_dirac_eq]
    exact rfl
  exact ae_of_ae_map hm.aemeasurable h

theorem ae_lat_all : ∀ᵐ Y ∂gaussField ⊤ latC, ∀ n s, Y (tst n s) = 0 := by
  refine ae_all_iff.2 fun n => ?_
  have hc : ∀ Y : PlaneField, Continuous fun s => Y (tst n s) := fun Y => (map_continuous Y).comp (continuous_tst n)
  have hm : Measurable fun p : ℝ × PlaneField => p.2 (tst n p.1) := by
    have := measurable_uncurry_of_continuous_of_measurable (u := fun (s : ℝ) (Y : PlaneField) => Y (tst n s)) hc
      (fun s => IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id _)
    exact this
  have h1 : ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ Y ∂gaussField ⊤ latC, Y (tst n s) = 0 :=
    ae_of_all _ fun s => ae_lat_zero n s
  rw [Measure.ae_ae_comm (p := fun (s : ℝ) (Y : PlaneField) => Y (tst n s) = 0)
    (hm (measurableSet_singleton 0))] at h1
  filter_upwards [h1] with Y hY
  intro s
  exact congr_fun (((hc Y).ae_eq_iff_eq volume continuous_const).1 hY) s


/-! ## The first-hit chart as a measurable property of the field -/

/-- The radial part read off the field with the `n`-th weight. -/
def fn (γ : ℝ) (h : PlaneField) (n : ℕ) (s : ℝ) : ℝ := h (tst n s) + Q γ * (s + lg n)

theorem cont_fn (γ : ℝ) (h : PlaneField) (n : ℕ) : Continuous (fn γ h n) :=
  ((map_continuous h).comp (continuous_tst n)).add (by fun_prop)

theorem meas_fn (γ : ℝ) (n : ℕ) (s : ℝ) : Measurable fun h : PlaneField => fn γ h n s :=
  (IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id _).add_const _

/-- The field is in the first-hit chart: its radial part converges locally uniformly, is not positive before time `0`, and is
positive at arbitrarily small positive times. -/
def Rad (γ : ℝ) (h : PlaneField) : Prop :=
  (∀ M j : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ q : ℚ, |(q : ℝ)| ≤ M → |fn γ h n q - fn γ h m q| ≤ 1 / (j + 1)) ∧
  (∀ q : ℚ, (q : ℝ) < 0 → ∀ j : ℕ, ∃ N : ℕ, ∀ n ≥ N, fn γ h n q ≤ 1 / (j + 1)) ∧
  (∀ k : ℕ, ∃ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) (1 / (k + 1)) ∧ ∃ j N : ℕ, ∀ n ≥ N, 1 / ((j : ℝ) + 1) ≤ fn γ h n q)

theorem measurable_Rad (γ : ℝ) : MeasurableSet {h : PlaneField | Rad γ h} := by
  unfold Rad
  simp only [setOf_and, setOf_forall, setOf_exists]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · refine MeasurableSet.iInter fun M => MeasurableSet.iInter fun j => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun m =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le ((meas_fn γ n q).sub (meas_fn γ m q)).norm measurable_const
  · refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun j =>
      MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le (meas_fn γ n q) measurable_const
  · refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun q => MeasurableSet.inter (MeasurableSet.const _)
      (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
        MeasurableSet.iInter fun _ => ?_)
    exact measurableSet_le measurable_const (meas_fn γ n q)

theorem rad_lim {γ : ℝ} {h : PlaneField} (H : Rad γ h) : ∃ f : ℝ → ℝ, Continuous f ∧
    (∀ s, Tendsto (fun n => fn γ h n s) atTop (𝓝 (f s))) ∧ (∀ t < 0, f t ≤ 0) ∧
    ∀ k : ℕ, ∃ t ∈ Ioo (0 : ℝ) (1 / (k + 1)), 0 < f t := by
  obtain ⟨H1, H2, H3⟩ := H
  have hC : ∀ M : ℕ, UniformCauchySeqOn (fun n s => fn γ h n s) atTop (Ioo (-(M : ℝ)) M) := by
    intro M
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := H1 M j
    refine ⟨N, fun n hn m hm s hs => lt_of_le_of_lt ?_ hj⟩
    have hcl : IsClosed {s : ℝ | |fn γ h n s - fn γ h m s| ≤ 1 / (j + 1)} :=
      isClosed_le ((cont_fn γ h n).sub (cont_fn γ h m)).abs continuous_const
    have hsub : Ioo (-(M : ℝ)) M ∩ range ((↑) : ℚ → ℝ) ⊆ {s : ℝ | |fn γ h n s - fn γ h m s| ≤ 1 / (j + 1)} := by
      rintro _ ⟨hq, q, rfl⟩
      exact hN n hn m hm q (abs_le.2 ⟨hq.1.le, hq.2.le⟩)
    rw [Real.dist_eq]
    exact hcl.closure_subset_iff.2 hsub (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo hs)
  have hmem : ∀ s : ℝ, ∃ M : ℕ, s ∈ Ioo (-(M : ℝ)) M := fun s => by
    obtain ⟨M, hM⟩ := exists_nat_gt |s|
    exact ⟨M, abs_lt.1 hM⟩
  have ht : ∀ s, Tendsto (fun n => fn γ h n s) atTop (𝓝 (limUnder atTop fun n => fn γ h n s)) := by
    intro s
    obtain ⟨M, hM⟩ := hmem s
    exact ((hC M).cauchySeq hM).tendsto_limUnder
  set f : ℝ → ℝ := fun s => limUnder atTop fun n => fn γ h n s with hf
  have hfc : Continuous f := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    obtain ⟨M, hM⟩ := hmem s
    have hu := (hC M).tendstoUniformlyOn_of_tendsto (f := f) fun x _ => ht x
    exact (hu.continuousOn (Frequently.of_forall fun n => (cont_fn γ h n).continuousOn)).continuousAt
      (isOpen_Ioo.mem_nhds hM)
  refine ⟨f, hfc, ht, fun t ht0 => ?_, fun k => ?_⟩
  · have hsub : Iio (0 : ℝ) ∩ range ((↑) : ℚ → ℝ) ⊆ {s | f s ≤ 0} := by
      rintro _ ⟨hq, q, rfl⟩
      show f q ≤ 0
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := H2 q hq j
      rw [zero_add]
      exact lt_of_le_of_lt (le_of_tendsto (ht q) (eventually_atTop.2 ⟨N, hN⟩)) hj
    exact (isClosed_le hfc continuous_const).closure_subset_iff.2 hsub
      (Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio ht0)
  · obtain ⟨q, hq, j, N, hN⟩ := H3 k
    exact ⟨q, hq, lt_of_lt_of_le (by positivity) (ge_of_tendsto (ht q) (eventually_atTop.2 ⟨N, hN⟩))⟩

/-- The first-hit chart fixes the scale. -/
theorem rad_unique {γ : ℝ} {h : PlaneField} {c : ℂ} (hc : c ≠ 0) (H1 : Rad γ h)
    (H2 : Rad γ (chg γ ⊤ (mulChart c) h)) : ‖c‖ = 1 := by
  obtain ⟨f, -, ht, hn, hp⟩ := rad_lim H1
  obtain ⟨g, -, ht', hn', hp'⟩ := rad_lim H2
  set l := Real.log ‖c‖ with hl
  have e : ∀ n s, fn γ (chg γ ⊤ (mulChart c) h) n s = fn γ h n (s + l) := by
    intro n s
    rw [fn, fn, chg_tst γ hc, ← hl]
    ring
  have hg : ∀ s, g s = f (s + l) := fun s => by
    have h1 := ht' s
    simp only [e] at h1
    exact tendsto_nhds_unique h1 (ht (s + l))
  have hl0 : l = 0 := by
    rcases lt_trichotomy l 0 with h0 | h0 | h0
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (neg_pos.2 h0)
      obtain ⟨t, htk, hpos⟩ := hp' k
      have h1 := hn (t + l) (by linarith [htk.2])
      rw [← hg] at h1
      exact absurd hpos (not_lt.2 h1)
    · exact h0
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt h0
      obtain ⟨t, htk, hpos⟩ := hp k
      have h1 := hn' (t - l) (by linarith [htk.2])
      rw [hg, sub_add_cancel] at h1
      exact absurd hpos (not_lt.2 h1)
  exact Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 hc) hl0

/-! ## Brownian motion with drift is positive at arbitrarily small times -/

theorem ae_small (d : ℝ) : ∀ᵐ b ∂wiener, ∀ k : ℕ, ∃ t ∈ Ioo (0 : ℝ) (1 / (k + 1)), 0 < b t.toNNReal + d * t := by
  have hB := isWiener_wiener.toIsPreBrownianReal
  set τ : ℕ → ℝ≥0 := fun j => (2 : ℝ≥0)⁻¹ ^ j ^ 2 with hτ
  have hτ0 : ∀ j, 0 < τ j := fun j => by rw [hτ]; positivity
  have hτs : ∀ j, (τ (j + 1) : ℝ) = (τ j : ℝ) * (2 : ℝ)⁻¹ ^ (2 * j + 1) := by
    intro j
    simp only [hτ, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat, ← pow_add]
    ring_nf
  have hτh : ∀ j, (τ (j + 1) : ℝ) ≤ (τ j : ℝ) / 2 := by
    intro j
    rw [hτs, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    calc (2 : ℝ)⁻¹ ^ (2 * j + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = (2 : ℝ)⁻¹ := pow_one _
  have hτa : Antitone τ := antitone_nat_of_succ_le fun j => by
    rw [← NNReal.coe_le_coe]
    have := hτh j
    have := NNReal.coe_nonneg (τ j)
    linarith
  have hm : ∀ t : ℝ≥0, Measurable fun b : HalfPath => b t := fun t => ContinuousMap.measurable_eval t
  set Δ : ℕ → HalfPath → ℝ := fun j b => b (τ j) - b (τ (j + 1)) with hΔ
  have hΔm : ∀ j, Measurable (Δ j) := fun j => (hm _).sub (hm _)
  have hind : iIndepFun Δ wiener := by
    refine iIndepFun_iff_finset.2 fun s => ?_
    set N := s.sup id + 1 with hN
    have hlt : ∀ j ∈ s, j < N := fun j hj => Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
    have hu : Monotone fun i : Fin (N + 1) => τ (N - i) := fun a b hab =>
      hτa (Nat.sub_le_sub_left (show (a : ℕ) ≤ b from hab) N)
    have h1 := hB.hasIndepIncrements N _ hu
    have h2 := h1.precomp (g := fun j : s => Fin.rev ⟨j.1, hlt _ j.2⟩) (fun a b hab => by
      have := Fin.rev_injective hab
      exact Subtype.ext (Fin.mk.inj_iff.1 this))
    have e : (s.restrict Δ) = fun (j : s) (b : HalfPath) =>
        b (τ (N - (Fin.rev (⟨j.1, hlt _ j.2⟩ : Fin N)).succ)) -
          b (τ (N - (Fin.rev (⟨j.1, hlt _ j.2⟩ : Fin N)).castSucc)) := by
      funext j b
      have hj := hlt _ j.2
      have a1 : N - ((Fin.rev (⟨j.1, hj⟩ : Fin N)).succ : ℕ) = j.1 := by
        simp only [Fin.val_succ, Fin.val_rev]; omega
      have a2 : N - ((Fin.rev (⟨j.1, hj⟩ : Fin N)).castSucc : ℕ) = j.1 + 1 := by
        simp only [Fin.val_castSucc, Fin.val_rev]; omega
      simp only [Finset.restrict, hΔ, a1, a2]
    rw [e]
    exact h2
  set A : ℕ → Set HalfPath := fun j => Δ j ⁻¹' Ioi (√(τ j)) with hA
  have hAm : ∀ j, MeasurableSet (A j) := fun j => hΔm j measurableSet_Ioi
  have hAi : iIndepSet A wiener := by
    refine (iIndepSet_iff_meas_biInter hAm).2 fun s => ?_
    exact iIndepFun_iff_measure_inter_preimage_eq_mul.1 hind s fun j _ => measurableSet_Ioi
  have hc : gaussianReal 0 1 (Ioi 2) ≠ 0 := fun h0 => by
    have h1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    rw [Real.volume_Ioi] at h1
    exact ENNReal.top_ne_zero h1
  have hAp : ∀ j, gaussianReal 0 1 (Ioi 2) ≤ wiener (A j) := by
    intro j
    set v : ℝ≥0 := nndist (τ j).1 (τ (j + 1)).1 with hv
    have hlaw : HasLaw (Δ j) (gaussianReal 0 v) wiener := hB.hasLaw_sub (τ j) (τ (j + 1))
    have hvr : (v : ℝ) = (τ j : ℝ) - τ (j + 1) := by
      rw [hv, coe_nndist, Real.dist_eq]
      have := hτh j
      have := NNReal.coe_nonneg (τ j)
      exact abs_of_nonneg (show (0 : ℝ) ≤ (τ j : ℝ) - τ (j + 1) by linarith)
    have htj : (0 : ℝ) < τ j := hτ0 j
    have hv2 : (τ j : ℝ) / 2 ≤ v := by rw [hvr]; linarith [hτh j]
    have hvp : (0 : ℝ) < v := by linarith
    have hg : gaussianReal 0 v = (gaussianReal 0 1).map (√v * ·) := by
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1
      rw [mul_one]
      exact NNReal.eq (by simp [Real.sq_sqrt hvp.le])
    have e : wiener (A j) = gaussianReal 0 v (Ioi (√(τ j))) := by
      rw [← hlaw.map_eq, Measure.map_apply (hΔm j) measurableSet_Ioi]
    rw [e, hg, Measure.map_apply (by fun_prop) measurableSet_Ioi]
    refine measure_mono fun x (hx : 2 < x) => ?_
    show √(τ j) < √v * x
    have h1 : √(τ j) ≤ √v * 2 := by
      have h2 : √(τ j) ≤ √(v * 4) := Real.sqrt_le_sqrt (by linarith)
      rwa [Real.sqrt_mul hvp.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two] at h2
    exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left hx (Real.sqrt_pos.2 hvp))
  set B : ℕ → Set HalfPath := fun j => {b | √(τ j) / 2 ≤ |b (τ (j + 1))|} with hBd
  have hBp : ∀ j, wiener (B j) ≤ ENNReal.ofReal (4 * (2 : ℝ)⁻¹ ^ j) := by
    intro j
    have hlaw := hB.hasLaw_eval (τ (j + 1))
    have htj : (0 : ℝ) < τ j := hτ0 j
    have e : wiener (B j) = gaussianReal 0 (τ (j + 1)) {x | √(τ j) / 2 ≤ |x - ∫ y, y ∂gaussianReal 0 (τ (j + 1))|} := by
      rw [integral_id_gaussianReal, ← hlaw.map_eq, Measure.map_apply (hm _)
        (measurableSet_le measurable_const (by fun_prop))]
      simp only [sub_zero]
      rfl
    have h1 := meas_ge_le_variance_div_sq (μ := gaussianReal 0 (τ (j + 1))) (X := fun x => x)
      (memLp_id_gaussianReal 2) (show 0 < √(τ j) / 2 from div_pos (Real.sqrt_pos.2 htj) two_pos)
    rw [e]
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [variance_fun_id_gaussianReal, div_pow, Real.sq_sqrt htj.le, hτs]
    have h2 : (2 : ℝ)⁻¹ ^ (2 * j + 1) ≤ (2 : ℝ)⁻¹ ^ j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h3 : (τ j : ℝ) * (2 : ℝ)⁻¹ ^ (2 * j + 1) / ((τ j : ℝ) / 2 ^ 2) = 4 * (2 : ℝ)⁻¹ ^ (2 * j + 1) := by
      field_simp
      ring
    rw [h3]
    linarith
  have hBs : ∑' j, wiener (B j) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hBp)
    have hs : Summable fun j : ℕ => 4 * (2 : ℝ)⁻¹ ^ j :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  have hAs : ∑' j, wiener (A j) = ∞ := by
    refine top_le_iff.1 (le_trans ?_ (ENNReal.tsum_le_tsum hAp))
    rw [ENNReal.tsum_const_eq_top_of_ne_zero hc]
  have h1 := measure_limsup_eq_one hAm hAi hAs
  have h2 : ∀ᵐ b ∂wiener, b ∈ limsup A atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hAm)).2 h1
  filter_upwards [h2, ae_eventually_notMem hBs] with b hbA hbB k
  have hlim : Tendsto (fun j => (τ j : ℝ)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun j : ℕ => (2 : ℝ)⁻¹ ^ j ^ 2) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_pow_atTop two_ne_zero)
    simpa [hτ] using h3
  have hε : (0 : ℝ) < min (1 / ((k : ℝ) + 1)) (1 / (4 * (d ^ 2 + 1))) := lt_min (by positivity) (by positivity)
  obtain ⟨j, hjA, hjB, hjt⟩ := ((mem_limsup_iff_frequently_mem.1 hbA).and_eventually
    (hbB.and (hlim.eventually (gt_mem_nhds hε)))).exists
  have htj : (0 : ℝ) < τ j := hτ0 j
  refine ⟨τ j, ⟨htj, hjt.trans_le (min_le_left _ _)⟩, ?_⟩
  rw [Real.toNNReal_coe]
  have a1 : √(τ j) < b (τ j) - b (τ (j + 1)) := hjA
  have a2 : |b (τ (j + 1))| < √(τ j) / 2 := not_le.1 hjB
  have a3 : |d| * √(τ j) < 1 / 2 := by
    have h4 := hjt.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h4
    have h5 : (|d| * √(τ j)) ^ 2 < (1 / 2) ^ 2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt htj.le]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h5
  have a4 : |d| * (τ j : ℝ) ≤ √(τ j) / 2 := by
    calc |d| * (τ j : ℝ) = |d| * √(τ j) * √(τ j) := by rw [mul_assoc, Real.mul_self_sqrt htj.le]
      _ ≤ 1 / 2 * √(τ j) := mul_le_mul_of_nonneg_right a3.le (Real.sqrt_nonneg _)
      _ = √(τ j) / 2 := by ring
  have a5 := mul_le_mul_of_nonneg_right (neg_abs_le d) htj.le
  have a6 := (abs_lt.1 a2).1
  linarith

/-! ## The cone is in the first-hit chart -/

theorem rad_of {γ : ℝ} {h : PlaneField} {X : ℝ → ℝ} (hX : Continuous X) (hn : ∀ t < 0, X t ≤ 0)
    (hp : ∀ k : ℕ, ∃ t ∈ Ioo (0 : ℝ) (1 / (k + 1)), 0 < X t) (e : ∀ n s, fn γ h n s = av X n s) : Rad γ h := by
  have hu : ∀ M : ℕ, TendstoUniformlyOn (fun n s => fn γ h n s) X atTop (Ioo (-((M : ℝ) + 1)) (M + 1)) := by
    intro M
    have := tendsto_av hX ((M : ℝ) + 1)
    simpa only [e] using this
  have ht : ∀ s, Tendsto (fun n => fn γ h n s) atTop (𝓝 (X s)) := by
    intro s
    obtain ⟨M, hM⟩ := exists_nat_gt |s|
    exact (hu M).tendsto_at (abs_lt.1 (hM.trans (lt_add_one _)))
  refine ⟨fun M j => ?_, fun q hq j => ?_, fun k => ?_⟩
  · have hε : (0 : ℝ) < 1 / (j + 1) / 2 := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 (hu M) _ hε)
    refine ⟨N, fun n hn' m hm q hq => ?_⟩
    have hq' : (q : ℝ) ∈ Ioo (-((M : ℝ) + 1)) (M + 1) := abs_lt.1 (hq.trans_lt (lt_add_one _))
    have h1 := hN n hn' q hq'
    have h2 := hN m hm q hq'
    rw [← Real.dist_eq]
    have := dist_triangle_left (fn γ h n q) (fn γ h m q) (X q)
    linarith
  · have h1 : ∀ᶠ n in atTop, fn γ h n q < 1 / (j + 1) :=
      (ht q).eventually (gt_mem_nhds (lt_of_le_of_lt (hn q hq) (by positivity)))
    obtain ⟨N, hN⟩ := eventually_atTop.1 h1
    exact ⟨N, fun n hn' => (hN n hn').le⟩
  · obtain ⟨t, htk, hpos⟩ := hp k
    have hO : IsOpen (Ioo (0 : ℝ) (1 / (k + 1)) ∩ X ⁻¹' Ioi 0) := isOpen_Ioo.inter (isOpen_Ioi.preimage hX)
    obtain ⟨q, hq, hqp⟩ := Rat.denseRange_cast.exists_mem_open hO ⟨t, htk, hpos⟩
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < X q from hqp)
    have h1 : ∀ᶠ n in atTop, 1 / ((j : ℝ) + 1) < fn γ h n q := (ht q).eventually (lt_mem_nhds hj)
    obtain ⟨N, hN⟩ := eventually_atTop.1 h1
    exact ⟨q, hq, j, N, fun n hn' => (hN n hn').le⟩

theorem ae_rad (γ : ℝ) : ∀ᵐ h ∂coneField γ (4 - γ ^ 2), Rad γ h := by
  obtain ⟨F, hF, he⟩ := aemeas_coneF γ
  rw [coneField_eq, Measure.map_congr he, ae_map_iff hF.aemeasurable (measurable_Rad γ)]
  have h1 : ∀ᵐ b ∂twoSided, Start b ∧ IntegrableOn (gR γ (R γ b)) (closedBall 0 1) ∧
      ∀ k : ℕ, ∃ t ∈ Ioo (0 : ℝ) (1 / (k + 1)), 0 < b.1 t.toNNReal + dr γ * t := by
    refine ae_start.and ((ae_int γ).and ?_)
    exact mp_fst.quasiMeasurePreserving.ae (ae_small (dr γ))
  have h2 : ∀ᵐ p ∂twoSided.prod (gaussField ⊤ latC), Rad γ (coneF γ p) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1, Measure.quasiMeasurePreserving_snd.ae ae_lat_all]
      with p hp hY
    obtain ⟨hs, hi, hk⟩ := hp
    have hX : Continuous (R γ p.1) := cont_R γ hs
    have hpos : ∀ t : ℝ, 0 ≤ t → R γ p.1 t = p.1.1 t.toNNReal + dr γ * t := by
      intro t ht
      rw [R, firstHit, if_pos ht, Real.sqrt_one, one_mul]
    refine rad_of hX (fun t ht => ?_) (fun k => ?_) (fun n s => ?_)
    · rw [R, firstHit, if_neg (not_le.2 ht)]
      exact neg_nonpos.2 (condPos_nonneg _ _ _ _)
    · obtain ⟨t, htk, hpt⟩ := hk k
      exact ⟨t, htk, by rw [hpos t htk.1.le]; exact hpt⟩
    · have hloc : LocallyIntegrableOn (gR γ (R γ p.1)) (points (⊤ : Window)) :=
        (locInt (contOn_gR γ hX) hi).locallyIntegrableOn _
      have e : coneF γ p (tst n s) = p.2 (tst n s) + regular ⊤ (gR γ (R γ p.1)) (tst n s) := rfl
      rw [fn, e, hY n s, IGBlueprint.Lib.N25_2.regular_apply hloc, zero_add]
      simp only [tst_apply]
      rw [integral_gR γ hX]
      ring
  refine (show ∀ᵐ p ∂fieldSample ⊤ latC, Rad γ (coneF γ p) from h2).mp (he.mono fun p hp h => ?_)
  rwa [← hp]

end MoT.Pf.S23_T9
