import MoT.Pf.S20_N20_3a

/-!
# A quantity which scales under lateral shifts of the cone field vanishes

Around a point `y ≠ 0` there are lateral functions with `f y = 1` and arbitrarily small energy (the logarithmic
trick: an average of bumps at many scales, made odd under `z ↦ -z`). A function of the field which is multiplied by
`exp (γ / 2)` by every such shift, and which lies below a measurable finite function, is therefore zero. No
measurability of the function itself is needed. Used in 20.N20.3.

Open statements used: those of `MoT/Pf/S20_N20_3a.lean`.

Main statements: `exists_lateral_bumps`, `eq_zero_of_scaling`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped NNReal ENNReal Real Classical Laplacian

namespace MoT.Pf.S20_N20_3b

open MoT.Pf.S20_N20_3a

/-! ### The bumps -/

private def rho : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The bump at the scale `8 ^ (-k) * r` around `y`. -/
private def bump (y : ℂ) (r : ℝ) (k : ℕ) (z : ℂ) : ℝ := rho ((8 ^ k / r : ℝ) • (z - y))

private theorem contDiff_bump (y : ℂ) (r : ℝ) (k : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bump y r k) :=
  rho.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)

private theorem bump_center (y : ℂ) (r : ℝ) (k : ℕ) : bump y r k y = 1 := by
  unfold bump
  rw [sub_self, smul_zero]
  exact rho.one_of_mem_closedBall (Metric.mem_closedBall_self rho.rIn_pos.le)

private theorem norm_scaled {y z : ℂ} {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ‖(8 ^ k / r : ℝ) • (z - y)‖ = 8 ^ k / r * ‖z - y‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]

private theorem tsupport_bump {y : ℂ} {r : ℝ} (hr : 0 < r) (k : ℕ) :
    tsupport (bump y r k) ⊆ Metric.closedBall y (2 * r) := by
  refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
  have h : (8 ^ k / r : ℝ) • (z - y) ∈ Metric.ball (0 : ℂ) 2 := by
    have : (8 ^ k / r : ℝ) • (z - y) ∈ Function.support rho := hz
    rwa [rho.support_eq] at this
  rw [mem_ball_zero_iff, norm_scaled hr] at h
  rw [Metric.mem_closedBall, dist_eq_norm]
  rw [div_mul_eq_mul_div, div_lt_iff₀ hr] at h
  have h1 : (1 : ℝ) ≤ 8 ^ k := one_le_pow₀ (by norm_num)
  nlinarith [norm_nonneg (z - y)]

private theorem annulus_of_fderiv_ne {y z : ℂ} {r : ℝ} (hr : 0 < r) {k : ℕ} (h : fderiv ℝ (bump y r k) z ≠ 0) :
    r ≤ 8 ^ k * ‖z - y‖ ∧ 8 ^ k * ‖z - y‖ ≤ 2 * r := by
  constructor
  · by_contra hlt
    rw [not_le] at hlt
    refine h ?_
    have he : bump y r k =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      have ho : IsOpen {w : ℂ | 8 ^ k * ‖w - y‖ < r} :=
        isOpen_lt (by fun_prop) continuous_const
      filter_upwards [ho.mem_nhds hlt] with w hw
      refine rho.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, norm_scaled hr, div_mul_eq_mul_div, div_le_iff₀ hr]
      change 8 ^ k * ‖w - y‖ ≤ 1 * r
      rw [one_mul]
      exact le_of_lt hw
    rw [he.fderiv_eq]
    exact fderiv_const_apply 1
  · have h1 : z ∈ tsupport (bump y r k) := support_fderiv_subset ℝ h
    have h2 : (8 ^ k / r : ℝ) • (z - y) ∈ tsupport rho := by
      have hc : Continuous fun w : ℂ => (8 ^ k / r : ℝ) • (w - y) := by fun_prop
      exact tsupport_comp_subset_preimage rho hc h1
    rw [rho.tsupport_eq, mem_closedBall_zero_iff, norm_scaled hr, div_mul_eq_mul_div, div_le_iff₀ hr] at h2
    exact h2

private theorem eq_of_fderiv_ne {y z : ℂ} {r : ℝ} (hr : 0 < r) {j k : ℕ} (hj : fderiv ℝ (bump y r j) z ≠ 0)
    (hk : fderiv ℝ (bump y r k) z ≠ 0) : j = k := by
  have key : ∀ a b : ℕ, a < b → fderiv ℝ (bump y r a) z ≠ 0 → fderiv ℝ (bump y r b) z ≠ 0 → False := by
    intro a b hab ha hb
    have h1 := (annulus_of_fderiv_ne hr ha).1
    have h2 := (annulus_of_fderiv_ne hr hb).2
    have h3 : (8 : ℝ) * 8 ^ a ≤ 8 ^ b := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) hab
    have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (z - y))
    nlinarith
  rcases lt_trichotomy j k with h | h | h
  · exact (key j k h hj hk).elim
  · exact h
  · exact (key k j h hk hj).elim

/-- The integral of the squared gradient of one bump does not depend on its scale. -/
private theorem integral_bump_sq (y : ℂ) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∫ z, ‖fderiv ℝ (bump y r k) z‖ ^ 2 = ∫ z, ‖fderiv ℝ rho z‖ ^ 2 := by
  set a : ℝ := 8 ^ k / r with ha
  have ha0 : 0 < a := by positivity
  have hd : ∀ z, fderiv ℝ (bump y r k) z = a • fderiv ℝ rho (a • (z - y)) := by
    intro z
    have h1 : HasFDerivAt (fun w : ℂ => a • (w - y)) (a • ContinuousLinearMap.id ℝ ℂ) z :=
      ((hasFDerivAt_id z).sub_const y).const_smul a
    have h2 : HasFDerivAt rho (fderiv ℝ rho (a • (z - y))) (a • (z - y)) :=
      ((rho.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt
    have h3 := h2.comp z h1
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at h3
    exact h3.fderiv
  simp only [hd, norm_smul, mul_pow, Real.norm_of_nonneg ha0.le]
  rw [integral_const_mul]
  rw [integral_sub_right_eq_self (fun z => ‖fderiv ℝ rho (a • z)‖ ^ 2) y]
  rw [Measure.integral_comp_smul volume (fun z => ‖fderiv ℝ rho z‖ ^ 2) a, Complex.finrank_real_complex,
    abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 ha0.ne'), one_mul]

/-- The average of the bumps at the first `n + 1` scales. -/
private def avgBump (y : ℂ) (r : ℝ) (n : ℕ) (z : ℂ) : ℝ := (n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), bump y r k z

private theorem contDiff_avgBump (y : ℂ) (r : ℝ) (n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (avgBump y r n) :=
  contDiff_const.mul (ContDiff.sum fun k _ => contDiff_bump y r k)

private theorem avgBump_eq_zero {y z : ℂ} {r : ℝ} (hr : 0 < r) (hz : z ∉ Metric.closedBall y (2 * r)) (n : ℕ) :
    avgBump y r n z = 0 := by
  unfold avgBump
  rw [Finset.sum_eq_zero fun k _ => ?_, mul_zero]
  exact image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_bump hr k h)

private theorem fderiv_avgBump (y : ℂ) (r : ℝ) (n : ℕ) (z : ℂ) :
    fderiv ℝ (avgBump y r n) z = (n + 1 : ℝ)⁻¹ • ∑ k ∈ Finset.range (n + 1), fderiv ℝ (bump y r k) z := by
  have hb : ∀ k, DifferentiableAt ℝ (bump y r k) z := fun k =>
    ((contDiff_bump y r k).differentiable (by simp)) z
  have h : HasFDerivAt (avgBump y r n)
      ((n + 1 : ℝ)⁻¹ • ∑ k ∈ Finset.range (n + 1), fderiv ℝ (bump y r k) z) z :=
    (HasFDerivAt.fun_sum fun k _ => (hb k).hasFDerivAt).const_mul _
  exact h.fderiv

private theorem norm_sq_fderiv_avgBump {y : ℂ} {r : ℝ} (hr : 0 < r) (n : ℕ) (z : ℂ) :
    ‖fderiv ℝ (avgBump y r n) z‖ ^ 2
      = (n + 1 : ℝ)⁻¹ ^ 2 * ∑ k ∈ Finset.range (n + 1), ‖fderiv ℝ (bump y r k) z‖ ^ 2 := by
  rw [fderiv_avgBump, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)]
  congr 1
  by_cases h : ∃ k ∈ Finset.range (n + 1), fderiv ℝ (bump y r k) z ≠ 0
  · obtain ⟨k, hk, hne⟩ := h
    have h0 : ∀ j ∈ Finset.range (n + 1), j ≠ k → fderiv ℝ (bump y r j) z = 0 := fun j _ hj => by
      by_contra hc
      exact hj (eq_of_fderiv_ne hr hc hne)
    rw [Finset.sum_eq_single_of_mem k hk h0, Finset.sum_eq_single_of_mem k hk]
    intro j hj hjk
    rw [h0 j hj hjk, norm_zero]
    ring
  · simp only [not_exists, not_and, not_not] at h
    rw [Finset.sum_eq_zero h, Finset.sum_eq_zero fun k hk => by rw [h k hk, norm_zero]; ring, norm_zero]
    ring

private theorem integrable_sq_fderiv {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable (fun z : ℂ => ‖fderiv ℝ f z‖ ^ 2) volume := by
  have h1 : Continuous fun z : ℂ => fderiv ℝ f z := hf.continuous_fderiv one_ne_zero
  have h2 : Continuous fun z : ℂ => ‖fderiv ℝ f z‖ ^ 2 := by fun_prop
  refine h2.integrable_of_hasCompactSupport (HasCompactSupport.intro hc fun z hz => ?_)
  rw [fderiv_of_notMem_tsupport ℝ hz, norm_zero]
  exact zero_pow two_ne_zero

private theorem compact_bump {y : ℂ} {r : ℝ} (hr : 0 < r) (k : ℕ) : HasCompactSupport (bump y r k) :=
  (isCompact_closedBall y (2 * r)).of_isClosed_subset (isClosed_tsupport _) (tsupport_bump hr k)

private theorem compact_avgBump {y : ℂ} {r : ℝ} (hr : 0 < r) (n : ℕ) : HasCompactSupport (avgBump y r n) :=
  HasCompactSupport.intro (isCompact_closedBall y (2 * r)) fun _ hz => avgBump_eq_zero hr hz n

private theorem integral_avgBump_sq (y : ℂ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∫ z, ‖fderiv ℝ (avgBump y r n) z‖ ^ 2 = (n + 1 : ℝ)⁻¹ * ∫ z, ‖fderiv ℝ rho z‖ ^ 2 := by
  simp only [norm_sq_fderiv_avgBump hr]
  rw [integral_const_mul, integral_finsetSum _ fun k _ => integrable_sq_fderiv
    ((contDiff_bump y r k).of_le (by exact_mod_cast le_top)) (compact_bump hr k)]
  simp only [integral_bump_sq y hr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### The odd function -/

private def oddBump (y : ℂ) (r : ℝ) (n : ℕ) (z : ℂ) : ℝ := avgBump y r n z - avgBump y r n (-z)

private theorem lateral_oddBump {y : ℂ} {r : ℝ} (hr : 0 < r) (n : ℕ) : Lateral (oddBump y r n) where
  smooth := (contDiff_avgBump y r n).sub ((contDiff_avgBump y r n).comp contDiff_neg)
  compact := by
    refine (compact_avgBump hr n).sub ?_
    exact (compact_avgBump hr n).comp_homeomorph (Homeomorph.neg ℂ)
  avg := by
    intro ρ
    set g : ℝ → ℝ := fun θ => avgBump y r n (circleMap 0 ρ θ) with hg
    have hgc : Continuous g := (contDiff_avgBump y r n).continuous.comp (continuous_circleMap 0 ρ)
    have hper : Function.Periodic g (2 * π) := fun θ => by simp only [hg, periodic_circleMap 0 ρ θ]
    have hneg : ∀ θ, avgBump y r n (-circleMap 0 ρ θ) = g (θ + π) := fun θ => by
      simp only [hg, circleMap, zero_add]
      congr 1
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    have hshift : ∫ θ in (0 : ℝ)..2 * π, g (θ + π) = ∫ θ in (0 : ℝ)..2 * π, g θ := by
      rw [intervalIntegral.integral_comp_add_right g π, zero_add, add_comm (2 * π) π]
      simpa using hper.intervalIntegral_add_eq π 0
    simp only [oddBump, hneg]
    have hi : IntervalIntegrable (fun θ => g (θ + π)) volume 0 (2 * π) :=
      (hgc.comp (by fun_prop)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hgc.intervalIntegrable _ _) hi, hshift, sub_self]

private theorem energy_eq_integral_sq {f : ℂ → ℝ} (hf : Lateral f) :
    S20_N20_3a.energy f = (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
  have h2 : ContDiff ℝ 2 f := hf.smooth.of_le (WithTop.coe_le_coe.2 le_top)
  rw [QuantumZipper.K3.integral_norm_fderiv_sq_eq_neg_integral_mul_laplacian h2 hf.compact,
    S20_N20_3a.energy, ← integral_neg, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [dens]
  ring

private theorem apart {y z : ℂ} {r : ℝ} (hry : 4 * r ≤ ‖y‖) (hr : 0 < r) (hz : z ∈ Metric.closedBall y (2 * r)) :
    -z ∉ Metric.closedBall y (2 * r) := by
  intro h
  rw [Metric.mem_closedBall, dist_eq_norm] at hz h
  have h2 : ‖y + y‖ ≤ ‖z - y‖ + ‖-z - y‖ := by
    have he : y + y = -(z - y) + -(-z - y) := by ring
    rw [he]
    exact (norm_add_le _ _).trans (by rw [norm_neg, norm_neg])
  have h3 : ‖y + y‖ = 2 * ‖y‖ := by
    rw [← two_mul, norm_mul, Complex.norm_two]
  linarith

private theorem integral_oddBump_sq {y : ℂ} {r : ℝ} (hry : 4 * r ≤ ‖y‖) (hr : 0 < r) (n : ℕ) :
    ∫ z, ‖fderiv ℝ (oddBump y r n) z‖ ^ 2 = 2 * ((n + 1 : ℝ)⁻¹ * ∫ z, ‖fderiv ℝ rho z‖ ^ 2) := by
  set g := avgBump y r n with hg
  have hgd : Differentiable ℝ g := (contDiff_avgBump y r n).differentiable (by simp)
  have hd : ∀ z, fderiv ℝ (oddBump y r n) z = fderiv ℝ g z + fderiv ℝ g (-z) := by
    intro z
    have h1 : HasFDerivAt (fun w => g (-w)) ((fderiv ℝ g (-z)).comp (-ContinuousLinearMap.id ℝ ℂ)) z :=
      (hgd (-z)).hasFDerivAt.comp z (hasFDerivAt_id z).neg
    have h2 := (hgd z).hasFDerivAt.sub h1
    rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id, sub_neg_eq_add] at h2
    exact h2.fderiv
  have hout : ∀ z, z ∉ Metric.closedBall y (2 * r) → fderiv ℝ g z = 0 := by
    intro z hz
    have he : g =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
      exact avgBump_eq_zero hr hw n
    rw [he.fderiv_eq]
    exact fderiv_const_apply 0
  have hsq : ∀ z, ‖fderiv ℝ (oddBump y r n) z‖ ^ 2 = ‖fderiv ℝ g z‖ ^ 2 + ‖fderiv ℝ g (-z)‖ ^ 2 := by
    intro z
    rw [hd]
    by_cases hz : z ∈ Metric.closedBall y (2 * r)
    · rw [hout (-z) (apart hry hr hz), add_zero, norm_zero]
      ring
    · rw [hout z hz, zero_add, norm_zero]
      ring
  have hint : Integrable fun z => ‖fderiv ℝ g z‖ ^ 2 :=
    integrable_sq_fderiv ((contDiff_avgBump y r n).of_le (by exact_mod_cast le_top)) (compact_avgBump hr n)
  simp only [hsq]
  rw [integral_add hint hint.comp_neg, integral_neg_eq_self (fun z => ‖fderiv ℝ g z‖ ^ 2) volume, hg,
    integral_avgBump_sq y hr]
  ring

/-- Around a point `y ≠ 0` there are lateral functions with value `1` at `y` and energy tending to `0`. -/
theorem exists_lateral_bumps {y : ℂ} (hy : y ≠ 0) :
    ∃ f : ℕ → ℂ → ℝ, (∀ n, Lateral (f n)) ∧ (∀ n, f n y = 1) ∧
      Tendsto (fun n => S20_N20_3a.energy (f n)) atTop (𝓝 0) := by
  set r := ‖y‖ / 4 with hrdef
  have hr : 0 < r := by have := norm_pos_iff.2 hy; positivity
  have hry : 4 * r ≤ ‖y‖ := by rw [hrdef]; linarith
  refine ⟨oddBump y r, lateral_oddBump hr, fun n => ?_, ?_⟩
  · have h1 : avgBump y r n y = 1 := by
      have : (n + 1 : ℝ) ≠ 0 := by positivity
      simp [avgBump, bump_center, this]
    have h2 : avgBump y r n (-y) = 0 :=
      avgBump_eq_zero hr (apart hry hr (Metric.mem_closedBall_self (by positivity))) n
    rw [oddBump, h1, h2, sub_zero]
  · have he : (fun n => S20_N20_3a.energy (oddBump y r n))
        = fun n : ℕ => ((2 * π)⁻¹ * 2 * ∫ z, ‖fderiv ℝ rho z‖ ^ 2) * (1 / (n + 1 : ℝ)) := by
      funext n
      rw [energy_eq_integral_sq (lateral_oddBump hr n), integral_oddBump_sq hry hr, one_div]
      ring
    rw [he]
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
      ((2 * π)⁻¹ * 2 * ∫ z, ‖fderiv ℝ rho z‖ ^ 2)

/-! ### The vanishing -/

/-- The translation of the fields by a fixed field. -/
private def addField (g : PlaneField) : PlaneField ≃ᵐ PlaneField where
  toEquiv := Equiv.addRight g
  measurable_toFun := LQGMetric.measurable_distOn_iff.2 fun φ =>
    (LQGMetric.measurable_distOn_apply φ).add_const (g φ)
  measurable_invFun := LQGMetric.measurable_distOn_iff.2 fun φ =>
    (LQGMetric.measurable_distOn_apply φ).add_const ((-g) φ)

private theorem le_add_tv {α : Type} [MeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (S : Set α) : μ S ≤ ν S + ENNReal.ofReal (IGBlueprint.tv μ ν) := by
  have hm := measurableSet_toMeasurable ν S
  have h1 : |(μ (toMeasurable ν S)).toReal - (ν (toMeasurable ν S)).toReal| ≤ IGBlueprint.tv μ ν := by
    refine le_csSup ⟨1, ?_⟩ ⟨_, hm, rfl⟩
    rintro x ⟨A, -, rfl⟩
    have ha : (μ A).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := A))
    have hb : (ν A).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := ν) (s := A))
    rw [abs_sub_le_iff]
    constructor <;> linarith [ENNReal.toReal_nonneg (a := μ A), ENNReal.toReal_nonneg (a := ν A)]
  calc μ S ≤ μ (toMeasurable ν S) := measure_mono (subset_toMeasurable _ _)
    _ = ENNReal.ofReal (μ (toMeasurable ν S)).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal ((ν (toMeasurable ν S)).toReal + IGBlueprint.tv μ ν) :=
        ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 h1).2])
    _ = ν S + ENNReal.ofReal (IGBlueprint.tv μ ν) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ((abs_nonneg _).trans h1),
          ENNReal.ofReal_toReal (measure_ne_top _ _), measure_toMeasurable]

/-- A function of the cone field which every lateral shift with value `1` at `y ≠ 0` multiplies by `exp (γ / 2)`, and
which lies below a measurable finite function, is zero almost surely. It need not be measurable. -/
theorem eq_zero_of_scaling {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {y : ℂ} (hy : y ≠ 0)
    (A B : PlaneField → ℝ≥0∞) (hB : AEMeasurable B (coneField γ W))
    (hBfin : ∀ᵐ h ∂coneField γ W, B h < ⊤) (hAB : ∀ᵐ h ∂coneField γ W, A h ≤ B h)
    (hscale : ∀ f, Lateral f → f y = 1 →
      ∀ᵐ h ∂coneField γ W, A (h + regular ⊤ f) = ENNReal.ofReal (Real.exp (γ / 2)) * A h) :
    ∀ᵐ h ∂coneField γ W, A h = 0 := by
  set μ := coneField γ W with hμ
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ / 2)) with hc
  have hc1 : 1 < c := by
    rw [hc, ENNReal.one_lt_ofReal, Real.one_lt_exp_iff]
    linarith [hγ.1]
  have hc0 : c ≠ 0 := (zero_lt_one.trans hc1).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨f, hf, hfy, hE⟩ := exists_lateral_bumps hy
  have htv : Tendsto (fun n => ENNReal.ofReal (Real.sqrt (Real.exp (S20_N20_3a.energy (f n)) - 1))) atTop (𝓝 0) := by
    have hcont : Continuous fun x : ℝ => ENNReal.ofReal (Real.sqrt (Real.exp x - 1)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa [Function.comp_def] using (hcont.tendsto 0).comp hE
  have h1 : ∀ t, μ {h | t < c * A h} ≤ μ {h | t < A h} := by
    intro t
    have hn : ∀ n, μ {h | t < c * A h}
        ≤ μ {h | t < A h} + ENNReal.ofReal (Real.sqrt (Real.exp (S20_N20_3a.energy (f n)) - 1)) := by
      intro n
      set T := addField (regular ⊤ (f n)) with hT
      have : IsProbabilityMeasure (μ.map T) := ⟨by rw [T.map_apply, preimage_univ, measure_univ]⟩
      have e1 : μ {h | t < c * A h} = μ.map T {h | t < A h} := by
        rw [T.map_apply]
        refine measure_congr ?_
        filter_upwards [hscale (f n) (hf n) (hfy n)] with h hh
        change (t < c * A h) = (t < A (h + regular ⊤ (f n)))
        rw [hh]
      rw [e1]
      refine (le_add_tv (μ.map T) μ _).trans ?_
      gcongr
      exact cone_shift_tv hγ hW (hf n)
    have hlim := (tendsto_const_nhds (x := μ {h | t < A h})).add htv
    rw [add_zero] at hlim
    exact ge_of_tendsto' hlim hn
  have h2 : ∀ t, μ {h | t / c < A h} = μ {h | t < A h} := by
    intro t
    refine le_antisymm (le_trans (measure_mono fun h hh => ?_) (h1 t)) (measure_mono fun h hh => ?_)
    · exact (ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hct)).1 hh |>.trans_eq (mul_comm _ _)
    · have : t / c ≤ t := ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' hc1.le)
      exact this.trans_lt hh
  have h3 : ∀ (n : ℕ) t, μ {h | t / c ^ n < A h} = μ {h | t < A h} := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro t
      have he : t / c ^ (n + 1) = t / c ^ n / c := by
        rw [pow_succ, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
          ENNReal.mul_inv (Or.inl (pow_ne_zero _ hc0)) (Or.inl (ENNReal.pow_ne_top hct)), mul_assoc]
      rw [he, h2, ih]
  have h4 : ∀ t : ℝ≥0∞, 0 < t → t ≠ ⊤ → μ {h | 0 < A h} = μ {h | t < A h} := by
    intro t ht0 ht
    have hlim : Tendsto (fun n : ℕ => t / c ^ n) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (ENNReal.inv_lt_one.2 hc1)) (a := t) (Or.inr ht)
      simpa [div_eq_mul_inv, ENNReal.inv_pow] using this
    have hmono : Monotone fun n : ℕ => {h | t / c ^ n < A h} := by
      intro m n hmn h hh
      exact (ENNReal.div_le_div_left (pow_le_pow_right₀ hc1.le hmn) t).trans_lt hh
    have hU : {h | 0 < A h} = ⋃ n : ℕ, {h | t / c ^ n < A h} := by
      ext h
      simp only [mem_ofPred_eq, mem_iUnion]
      refine ⟨fun hh => (hlim.eventually_lt_const hh).exists, fun ⟨n, hn⟩ => ?_⟩
      exact pos_of_gt hn
    rw [hU, hmono.measure_iUnion]
    simp only [h3, ciSup_const]
  have h5 : Tendsto (fun k : ℕ => μ {h | (k + 1 : ℝ≥0∞) < B h}) atTop (𝓝 0) := by
    have hs : ∀ k : ℕ, NullMeasurableSet {h | (k + 1 : ℝ≥0∞) < B h} μ := fun k =>
      nullMeasurableSet_lt aemeasurable_const hB
    have hanti : Antitone fun k : ℕ => {h | (k + 1 : ℝ≥0∞) < B h} := by
      intro m n hmn h hh
      have : (m + 1 : ℝ≥0∞) ≤ n + 1 := by gcongr
      exact this.trans_lt hh
    have h0 : μ (⋂ k : ℕ, {h | (k + 1 : ℝ≥0∞) < B h}) = 0 := by
      refine measure_mono_null (fun h hh => ?_) (ae_iff.1 hBfin)
      simp only [mem_iInter, mem_ofPred_eq] at hh ⊢
      intro hlt
      obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hlt.ne
      exact absurd ((hh k).trans hk) (not_lt.2 le_self_add)
    have := tendsto_measure_iInter_atTop hs hanti ⟨0, measure_ne_top _ _⟩
    rwa [h0] at this
  have h6 : μ {h | 0 < A h} = 0 := by
    refine le_antisymm (ge_of_tendsto' h5 fun k => ?_) bot_le
    rw [h4 (k + 1) (by positivity) (by finiteness)]
    refine measure_mono_ae ?_
    filter_upwards [hAB] with h hh hk
    exact lt_of_lt_of_le hk hh
  rw [ae_iff]
  simpa only [← pos_iff_ne_zero] using h6

end MoT.Pf.S20_N20_3b
