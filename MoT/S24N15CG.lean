import MoT.S24N15CB
import MoT.S24N15CD

/-!
# 24.N15c, part G: the hypotheses of `conv` for one sample, area and length (`fit_area`, `fit_len`)

`P` is the area (length) of the field `k` in the coordinate `e^L (ζ - e)`, divided by `R²` (by `R`); `A` that of the disk field with maximum `D + m`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N15C

open MoT.Anc MoT.For MoT.Sk24t MoT.S06O2

variable {γ : ℝ}

theorem fit_of {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {μ A₀ A₀' : Measure E} {χ : E → E}
    (hχ : Measurable χ) {X : Set E} {g G' : E → ℝ} {L Y r c₀ : ℝ} (hr : 0 < r)
    (h1 : (μ.map χ).restrict (Metric.ball 0 (Real.exp L)) = ((ENNReal.ofReal (r * Real.exp Y) • A₀).restrict (Metric.ball 0 (Real.exp L))).withDensity
      fun x => ENNReal.ofReal (Real.exp (g (Real.exp (-L) • x))))
    (h2 : (μ.map χ).restrict (Metric.ball 0 (Real.exp L)) = ((ENNReal.ofReal (r * Real.exp Y) • A₀').restrict (Metric.ball 0 (Real.exp L))).withDensity
      fun x => ENNReal.ofReal (Real.exp (G' x)))
    (hG' : ∀ x ∈ Metric.ball 0 (Real.exp L), G' x ≤ c₀) (hs : A₀ Xᶜ = 0) :
    Fit (ENNReal.ofReal r⁻¹ • μ.map χ) (ENNReal.ofReal (Real.exp Y) • A₀) (ENNReal.ofReal (Real.exp Y) • A₀') X g L (Real.exp c₀)
      (ENNReal.ofReal r⁻¹ * μ (χ ⁻¹' (Metric.ball 0 (Real.exp L))ᶜ)) := by
  have hN : MeasurableSet (Metric.ball (0 : E) (Real.exp L)) := measurableSet_ball
  have hc : ENNReal.ofReal r⁻¹ * ENNReal.ofReal (r * Real.exp Y) = ENNReal.ofReal (Real.exp Y) := by
    rw [← ENNReal.ofReal_mul (inv_pos.2 hr).le, inv_mul_cancel_left₀ hr.ne']
  have key : ∀ {B : Measure E} {d : E → ℝ≥0∞}, (μ.map χ).restrict (Metric.ball 0 (Real.exp L)) =
      ((ENNReal.ofReal (r * Real.exp Y) • B).restrict (Metric.ball 0 (Real.exp L))).withDensity d →
      (ENNReal.ofReal r⁻¹ • μ.map χ).restrict (Metric.ball 0 (Real.exp L)) =
        ((ENNReal.ofReal (Real.exp Y) • B).restrict (Metric.ball 0 (Real.exp L))).withDensity d := fun {B d} h => by
    rw [Measure.restrict_smul, h, Measure.restrict_smul, Measure.restrict_smul, withDensity_smul_measure, withDensity_smul_measure, smul_smul, hc]
  refine ⟨key h1, fun B hB hBm => ?_, ?_, ?_⟩
  · have e : (ENNReal.ofReal r⁻¹ • μ.map χ) B = (ENNReal.ofReal r⁻¹ • μ.map χ).restrict (Metric.ball 0 (Real.exp L)) B := by
      rw [Measure.restrict_apply hBm, inter_eq_left.2 hB]
    rw [e, key h2, withDensity_apply _ hBm, Measure.restrict_restrict hBm, inter_eq_left.2 hB, ← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hG' x (hB hx)))
  · rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hχ hN.compl]
  · rw [Measure.smul_apply, hs, smul_zero]

/-! ## The two functions -/

/-- `ε(z) = -b log|1 + z/e|`. -/
def epsF (γ : ℝ) (z : ℂ) : ℝ := -(γ / 2 * Real.log ‖1 + (Real.exp (-1) : ℂ) * z‖)

theorem half_le {z : ℂ} (hz : ‖z‖ < 1) : 1 / 2 ≤ ‖1 + (Real.exp (-1) : ℂ) * z‖ := by
  have h1 : ‖(Real.exp (-1) : ℂ) * z‖ ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp 1])
    nlinarith [norm_nonneg z, Real.exp_pos (-1)]
  have h3 := norm_sub_norm_le (1 : ℂ) (-((Real.exp (-1) : ℂ) * z))
  rw [norm_neg, norm_one, sub_neg_eq_add] at h3
  linarith

theorem eps_le (hγ : 0 < γ) {z : ℂ} (hz : ‖z‖ < 1) : epsF γ z ≤ γ / 2 * Real.log 2 := by
  have h1 := Real.log_le_log (by norm_num) (half_le hz)
  rw [one_div, Real.log_inv] at h1
  unfold epsF
  nlinarith

theorem eps_cont (γ : ℝ) : ContinuousOn (epsF γ) (Metric.ball 0 1) := by
  unfold epsF
  refine (continuousOn_const.mul (ContinuousOn.log (Continuous.continuousOn (by fun_prop)) fun z hz => ?_)).neg
  have := half_le (mem_ball_zero_iff.1 hz)
  intro h; rw [h] at this; linarith

/-- The closed half-plane without `0`. -/
def halfX : Set ℂ := {z | 0 ≤ z.im ∧ z ≠ 0}

theorem halfX_meas : MeasurableSet halfX :=
  (measurableSet_le measurable_const Complex.measurable_im).inter (measurableSet_singleton (0 : ℂ)).compl

theorem halfX_cone (c : ℝ) (hc : 0 < c) (z : ℂ) (hz : z ∈ halfX) : c • z ∈ halfX := by
  refine ⟨?_, smul_ne_zero hc.ne' hz.2⟩
  rw [Complex.smul_im, smul_eq_mul]; exact mul_nonneg hc.le hz.1

theorem small_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : ℝ} {x : E} (hx : x ∈ Metric.ball 0 (Real.exp L)) :
    ‖Real.exp (-L) • x‖ < 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have := mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hx) (Real.exp_pos (-L))
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this

/-- The closed half-disk of radius `e^L`, without `0`. -/
theorem edge_sub (L : ℝ) : points (bigW L) ∪ onLine (bigJ L) ⊆ halfX ∩ Metric.ball 0 (Real.exp L) := by
  rintro z (hz | ⟨x, hx, rfl⟩)
  · rw [points_bigW] at hz
    have h : 0 < z.im := hz.2
    exact ⟨⟨h.le, S03S2.half_nz hz.2⟩, hz.1⟩
  · refine ⟨⟨by simp, by simpa using hx.2⟩, ?_⟩
    rw [mem_ball_zero_iff, Complex.norm_real]; exact mem_ball_zero_iff.1 hx.1

theorem zoom_cont {δ : ℂ → ℝ} (h : ContinuousOn δ (halfX ∩ Metric.ball 0 1)) (L : ℝ) :
    ContinuousOn (fun z : ℂ => δ ((Real.exp (-L) : ℂ) * z)) (points (bigW L) ∪ onLine (bigJ L)) := by
  refine h.comp (by fun_prop) fun z hz => ?_
  have h1 := edge_sub L hz
  rw [← Complex.real_smul]
  exact ⟨halfX_cone _ (Real.exp_pos _) z h1.1, mem_ball_zero_iff.2 (small_ball h1.2)⟩

theorem scale_exp {lam R D m M p : ℝ} (hR : 0 < R) (hM : lam * M = p * Real.log R + lam * m) :
    Real.exp (lam * (D + M)) = R ^ p * Real.exp (lam * (D + m)) := by
  rw [Real.rpow_def_of_pos hR, ← Real.exp_add]
  congr 1; linear_combination hM

section One

variable {k : HField} {s s' : TwoSided × HField} {d R D m L : ℝ} {δ : ℂ → ℝ}

theorem fit_area (hγ : γ ∈ Ioo 0 2) (hk : QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ k) (qArea γ k)) (hs : Good γ s) (hs' : Good γ s')
    (hR : 0 < R) (hδ : ContinuousOn δ (halfX ∩ Metric.ball 0 1))
    (h1 : zoomFld γ L k = restrictField (bigW L) (beadOf γ d 2 (s, D + ((γ / 2)⁻¹ * Real.log R + m))) +
      regular (bigW L) fun z => δ ((Real.exp (-L) : ℂ) * z))
    (h2 : zoomFld γ L k = restrictField (bigW L) (beadOf γ d 2 (s', D + ((γ / 2)⁻¹ * Real.log R + m))) +
      regular (bigW L) fun z => epsF γ ((Real.exp (-L) : ℂ) * z)) :
    Fit (ENNReal.ofReal (R ^ (2 : ℝ))⁻¹ • (qArea γ k).map (toTag L)) (ENNReal.ofReal (Real.exp (γ * (D + m))) • qArea γ (beadOf γ d 2 (s, 0)))
      (ENNReal.ofReal (Real.exp (γ * (D + m))) • qArea γ (beadOf γ d 2 (s', 0))) halfX (fun z => γ * δ z) L (Real.exp (γ * (γ / 2 * Real.log 2)))
      (ENNReal.ofReal (R ^ (2 : ℝ))⁻¹ * qArea γ k {z | 1 ≤ ‖z - (Real.exp 1 : ℝ)‖}) := by
  have hg0 := hγ.1
  have e := scale_exp (D := D) (m := m) (lam := γ) (M := (γ / 2)⁻¹ * Real.log R + m) (p := 2) hR (by field_simp)
  have hf : {z : ℂ | 1 ≤ ‖z - (Real.exp 1 : ℝ)‖} = toTag L ⁻¹' (Metric.ball 0 (Real.exp L))ᶜ := by
    ext z; exact ⟨fun h h' => absurd (toTag_ball.1 h') (not_lt.2 h), fun h => not_lt.1 fun h' => h (toTag_ball.2 h')⟩
  rw [hf]
  have z1 := zoom_area hγ hk (hs.area hγ d _) ((zoom_cont hδ L).mono subset_union_left) h1
  have z2 := zoom_area hγ hk (hs'.area hγ d _) ((zoom_cont ((eps_cont γ).mono inter_subset_right) L).mono subset_union_left) h2
  rw [hs.area_scale, e] at z1
  rw [hs'.area_scale, e] at z2
  refine fit_of (by unfold toTag affChart; fun_prop) (Real.rpow_pos_of_pos hR _) z1 z2 (fun z hz => ?_) ?_
  · refine mul_le_mul_of_nonneg_left (eps_le hg0 ?_) hg0.le
    rw [← Complex.real_smul]; exact small_ball hz
  · refine measure_mono_null (t := (points hWin)ᶜ) (fun z hz h => hz ?_) (hs.area hγ d 0).lim.1
    have h' : 0 < z.im := h
    exact ⟨h'.le, S03S2.half_nz h⟩

theorem fit_len (hγ : γ ∈ Ioo 0 2) (hk : QuantumZipper.IsVagueLimitOnR {0}ᶜ (edgeSeq γ k) (edgeLen γ {0}ᶜ k)) (h0 : qLen γ k {Real.exp 1} = 0)
    (hs : Good γ s) (hs' : Good γ s') (hR : 0 < R) (hδ : ContinuousOn δ (halfX ∩ Metric.ball 0 1))
    (h1 : zoomFld γ L k = restrictField (bigW L) (beadOf γ d 2 (s, D + ((γ / 2)⁻¹ * Real.log R + m))) +
      regular (bigW L) fun z => δ ((Real.exp (-L) : ℂ) * z))
    (h2 : zoomFld γ L k = restrictField (bigW L) (beadOf γ d 2 (s', D + ((γ / 2)⁻¹ * Real.log R + m))) +
      regular (bigW L) fun z => epsF γ ((Real.exp (-L) : ℂ) * z)) :
    Fit (ENNReal.ofReal (R ^ (1 : ℝ))⁻¹ • (qLen γ k).map (toTagR L)) (ENNReal.ofReal (Real.exp (γ / 2 * (D + m))) • qLen γ (beadOf γ d 2 (s, 0)))
      (ENNReal.ofReal (Real.exp (γ / 2 * (D + m))) • qLen γ (beadOf γ d 2 (s', 0))) {0}ᶜ (fun x : ℝ => γ / 2 * δ x) L
      (Real.exp (γ / 2 * (γ / 2 * Real.log 2))) (ENNReal.ofReal (R ^ (1 : ℝ))⁻¹ * qLen γ k nearTagᶜ) := by
  have hg0 := hγ.1
  have e := scale_exp (D := D) (m := m) (lam := γ / 2) (M := (γ / 2)⁻¹ * Real.log R + m) (p := 1) hR (by field_simp)
  have hf : nearTagᶜ = toTagR L ⁻¹' (Metric.ball 0 (Real.exp L))ᶜ := by
    rw [preimage_compl]; congr 1; ext x
    rw [mem_preimage, toTagR_ball, abs_lt]
    exact ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  rw [hf]
  have cast : ∀ x : ℝ, (Real.exp (-L) : ℂ) * (x : ℂ) = ((Real.exp (-L) • x : ℝ) : ℂ) := fun x => by rw [smul_eq_mul, Complex.ofReal_mul]
  have z1 := zoom_len hγ hk h0 (hs.len d _) (zoom_cont hδ L) h1
  have z2 := zoom_len hγ hk h0 (hs'.len d _) (zoom_cont ((eps_cont γ).mono inter_subset_right) L) h2
  rw [hs.len_scale, e] at z1
  rw [hs'.len_scale, e] at z2
  simp only [cast] at z1 z2
  refine fit_of (cont_toTagR L).measurable (Real.rpow_pos_of_pos hR _) z1 z2 (fun x hx => ?_) ?_
  · refine mul_le_mul_of_nonneg_left (eps_le hg0 ?_) (half_pos hg0).le
    rw [Complex.norm_real]; exact small_ball hx
  · rw [S04C1.qLen_eq]; exact (hs.len d 0).lim.1

end One

end MoT.S24N15C
