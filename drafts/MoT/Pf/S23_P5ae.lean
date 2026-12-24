import MoT.Pf.S23_P5ab
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Mean values of harmonic functions against a radial weight

A radial smooth weight `eta` reproduces harmonic functions.  Pairing the gradient of a harmonic
function with a square-integrable vector field supported in the disk of radius five is pairing the
function with the divergence of the smoothed field.
-/

namespace MoT.Pf.S23_P5a

open MeasureTheory Filter Topology Metric Set InnerProductSpace
open scoped Real Convolution

noncomputable def eta0 (y : ℂ) : ℝ := expNegInvGlue (1 / 4 - ‖y‖ ^ 2)

lemma contDiff_eta0 : ContDiff ℝ (⊤ : ℕ∞) eta0 :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

lemma eta0_nonneg (y : ℂ) : 0 ≤ eta0 y := expNegInvGlue.nonneg _

lemma eta0_eq_zero {y : ℂ} (hy : 1 / 2 ≤ ‖y‖) : eta0 y = 0 := by
  refine expNegInvGlue.zero_of_nonpos ?_
  nlinarith

lemma hasCompactSupport_eta0 : HasCompactSupport eta0 :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (1 / 2)) fun y hy => by
    rw [mem_closedBall_zero_iff, not_le] at hy
    exact eta0_eq_zero hy.le

lemma integral_eta0_pos : 0 < ∫ y, eta0 y := by
  refine integral_pos_of_integrable_nonneg_nonzero (x := 0) contDiff_eta0.continuous
    (contDiff_eta0.continuous.integrable_of_hasCompactSupport hasCompactSupport_eta0)
    eta0_nonneg ?_
  have : 0 < eta0 0 := expNegInvGlue.pos_of_pos (by norm_num)
  exact this.ne'

/-- The radial weight of integral one, supported in the disk of radius one half. -/
noncomputable def eta (y : ℂ) : ℝ := eta0 y / ∫ z, eta0 z

lemma contDiff_eta : ContDiff ℝ (⊤ : ℕ∞) eta := contDiff_eta0.div_const _

lemma eta_nonneg (y : ℂ) : 0 ≤ eta y := div_nonneg (eta0_nonneg y) integral_eta0_pos.le

lemma eta_eq_zero {y : ℂ} (hy : 1 / 2 ≤ ‖y‖) : eta y = 0 := by simp [eta, eta0_eq_zero hy]

lemma hasCompactSupport_eta : HasCompactSupport eta :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (1 / 2)) fun y hy => by
    rw [mem_closedBall_zero_iff, not_le] at hy
    exact eta_eq_zero hy.le

lemma integrable_eta : Integrable eta :=
  contDiff_eta.continuous.integrable_of_hasCompactSupport hasCompactSupport_eta

lemma integral_eta : ∫ y, eta y = 1 := by
  unfold eta
  rw [integral_div, div_self integral_eta0_pos.ne']

lemma eta_radial {y z : ℂ} (h : ‖y‖ = ‖z‖) : eta y = eta z := by simp [eta, eta0, h]

lemma eta_neg (y : ℂ) : eta (-y) = eta y := eta_radial (norm_neg y)

/-! ## The mean value property -/

lemma mean_eta {g : ℂ → ℝ} {w : ℂ} (hg : HarmonicOnNhd g (closedBall w (1 / 2))) :
    ∫ y, g (w + y) * eta y = g w := by
  have hcont : Continuous fun y => g (w + y) * eta y := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : ‖y‖ ≤ 1 / 2
    · have : w + y ∈ closedBall w (1 / 2) := by simpa [mem_closedBall, dist_eq_norm] using hy
      exact (((hg _ this).1.continuousAt).comp (continuousAt_const.add continuousAt_id)).mul
        contDiff_eta.continuous.continuousAt
    · have : ∀ᶠ z in 𝓝 y, g (w + z) * eta z = 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.1 hy)]
          with z hz
        rw [eta_eq_zero (le_of_lt hz), mul_zero]
      exact (continuousAt_const (y := (0 : ℝ))).congr (this.mono fun z hz => hz.symm)
  have hsupp : HasCompactSupport fun y => g (w + y) * eta y := hasCompactSupport_eta.mul_left
  set ρ : ℝ → ℝ := fun r => eta (r : ℂ) with hρ
  -- polar coordinates
  have polar : ∀ (f : ℂ → ℝ), Continuous f → HasCompactSupport f →
      ∫ y, f y = ∫ r in Ioi (0 : ℝ), r * ∫ θ in Ioo (-π) π, f (circleMap 0 r θ) := by
    intro f hf hfs
    rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
    have e : ∀ p : ℝ × ℝ, p.1 • f (Complex.polarCoord.symm p) =
        p.1 * f (circleMap 0 p.1 p.2) := by
      intro p
      rw [smul_eq_mul, Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I]
      simp
    simp_rw [e]
    have hint : IntegrableOn (fun p : ℝ × ℝ => p.1 * f (circleMap 0 p.1 p.2))
        (Ioi 0 ×ˢ Ioo (-π) π) := by
      obtain ⟨R, hR⟩ := hfs.isCompact.isBounded.subset_closedBall (0 : ℂ)
      have c : Continuous fun p : ℝ × ℝ => p.1 * f (circleMap 0 p.1 p.2) := by
        refine continuous_fst.mul (hf.comp ?_)
        simp only [circleMap, zero_add]
        fun_prop
      have cK : IsCompact (Icc (0 : ℝ) (max R 0) ×ˢ Icc (-π) π) := isCompact_Icc.prod isCompact_Icc
      refine IntegrableOn.of_forall_sdiff_eq_zero (s := Icc (0 : ℝ) (max R 0) ×ˢ Icc (-π) π)
        (c.continuousOn.integrableOn_compact cK) (measurableSet_Ioi.prod measurableSet_Ioo) ?_
      rintro ⟨r, θ⟩ ⟨⟨hr, hθ⟩, hn⟩
      have : R < r := by
        by_contra h
        exact hn ⟨⟨le_of_lt hr, le_max_of_le_left (not_lt.1 h)⟩, Ioo_subset_Icc_self hθ⟩
      have : f (circleMap 0 r θ) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h => ?_
        have := hR h
        rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos hr] at this
        linarith
      simp [this]
    rw [Measure.volume_eq_prod, setIntegral_prod _ hint]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ => integral_const_mul _ _
  have hrad : ∀ (r θ : ℝ), 0 < r → eta (circleMap 0 r θ) = ρ r := by
    intro r θ hr
    refine eta_radial ?_
    rw [norm_circleMap_zero, Complex.norm_real, Real.norm_eq_abs]
  have circ : ∀ r ∈ Ioi (0 : ℝ),
      r * ∫ θ in Ioo (-π) π, g (w + circleMap 0 r θ) * eta (circleMap 0 r θ) =
        g w * (r * ∫ θ in Ioo (-π) π, eta (circleMap 0 r θ)) := by
    intro r hr
    have hr' : 0 < r := hr
    simp_rw [hrad r _ hr', integral_mul_const]
    by_cases h : 1 / 2 < r
    · have : ρ r = 0 := eta_eq_zero (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr']; exact h.le)
      simp [this]
    have mv : Real.circleAverage g w r = g w := by
      refine InnerProductSpace.HarmonicOnNhd.circleAverage_eq (hg.mono (closedBall_subset_closedBall ?_))
      rw [abs_of_pos hr']; exact not_lt.1 h
    have per : ∫ θ in Ioo (-π) π, g (w + circleMap 0 r θ) =
        ∫ θ in (0 : ℝ)..2 * π, g (circleMap w r θ) := by
      have p : Function.Periodic (fun θ => g (circleMap w r θ)) (2 * π) := fun θ => by
        show g (circleMap w r (θ + 2 * π)) = g (circleMap w r θ)
        rw [periodic_circleMap w r θ]
      have q := p.intervalIntegral_add_eq (-π) 0
      rw [zero_add, show -π + 2 * π = π by ring] at q
      rw [← q, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
      simp [circleMap]
    have val : ∫ θ in (0 : ℝ)..2 * π, g (circleMap w r θ) = 2 * π * g w := by
      rw [Real.circleAverage_def, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (by positivity)] at mv
      exact mv
    rw [per, val]
    simp [Real.pi_pos.le]
    ring
  have key : ∫ y, g (w + y) * eta y = g w * ∫ y, eta y := by
    rw [polar _ hcont hsupp, polar _ contDiff_eta.continuous hasCompactSupport_eta,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi circ
  rw [key, integral_eta, mul_one]

/-! ## Harmonic functions read through an affine map, and their derivatives -/

lemma harmonicAt_affine {g : ℂ → ℝ} (c a : ℂ) {w : ℂ} (hg : ∀ᶠ z in 𝓝 (c + a * w), HarmonicAt g z) :
    HarmonicAt (fun y => g (c + a * y)) w := by
  obtain ⟨R, hR, h⟩ := Metric.eventually_nhds_iff_ball.1 hg
  obtain ⟨F, hF, e⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (f := g) (z := c + a * w)
    (R := R) h
  have hA : AnalyticAt ℂ (fun y => F (c + a * y)) w :=
    (hF _ (mem_ball_self hR)).comp_of_eq (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) rfl
  refine (harmonicAt_congr_nhds ?_).1 hA.harmonicAt_re
  have cont : ContinuousAt (fun y => c + a * y) w := by fun_prop
  filter_upwards [cont.preimage_mem_nhds (ball_mem_nhds _ hR)] with y hy using e hy

/-- The derivative in the direction `1` or `I`. -/
noncomputable def dir (g : ℂ → ℝ) (v : ℂ) (x : ℂ) : ℝ := fderiv ℝ g x v

lemma harmonicOnNhd_dir {g : ℂ → ℝ} {U : Set ℂ} (hg : HarmonicOnNhd g U) {v : ℂ}
    (hv : v = 1 ∨ v = Complex.I) : HarmonicOnNhd (dir g v) U := by
  intro x hx
  have hA := HarmonicAt.analyticAt_complex_partial (hg x hx)
  rcases hv with rfl | rfl
  · refine (harmonicAt_congr_nhds (Eventually.of_forall fun z => ?_)).1 hA.harmonicAt_re
    simp [dir]
  · have := (analyticAt_const (v := Complex.I)).mul hA
    refine (harmonicAt_congr_nhds (Eventually.of_forall fun z => ?_)).1 this.harmonicAt_re
    simp [dir]

end MoT.Pf.S23_P5a
