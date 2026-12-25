import MoT.Num.N30_BallArea
import MoT.Num.N30_Exists
import MoT.S11PG

/-!
# The comparison for the field `H = G_σ + b log|z|`

`gmc_H`: (eq:boxarea) for balls `B(w,r)` with `4 r ≤ Im w`, with constants which hold for the whole half-plane. `pot_bd`: the potential of the pin is `-2 log⁺|z|` up to
a constant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.N30

open MoT.Anc MoT.S03F1 MoT.S03A2 MoT.S03A5

variable {γ : ℝ} {ρ : ℂ → ℝ}

theorem T_int (hρ : IsSigma ρ) : Integrable (rhoT ρ) := by
  by_contra h
  have h1 : ∫ z, rhoT ρ z = 1 := mass_rhoT hρ
  rw [integral_undef h] at h1; exact zero_ne_one h1

theorem ker_int (ρ : ℂ → ℝ) (z : ℂ) : Integrable fun u => kerH z u * rhoT ρ u := by
  set φ : PlaneTest := asTest ⊤ (rhoT ρ)
  have hφ : ∀ z, φ z = rhoT ρ z := asTest_apply le_top (rhoT ρ)
  have h1 := (S11ZG.int_kerC φ z).add (S11ZG.int_kerC φ (star z))
  refine h1.congr (ae_of_all _ fun u => ?_)
  have h2 : ‖z - star u‖ = ‖star z - u‖ := by rw [← norm_star, star_sub, star_star]
  simp only [Pi.add_apply, kerH, kerC, hφ, h2]; ring

/-- The potential of the pin is `-2 log⁺|z|` up to a constant. -/
theorem pot_bd (hρ : IsSigma ρ) : ∃ C, ∀ z, |potT kerH (rhoT ρ) z + 2 * Real.posLog ‖z‖| ≤ C := by
  have hc : Continuous fun z => potT kerH (rhoT ρ) z + 2 * Real.posLog ‖z‖ :=
    (S11P.cont_potT _).add (continuous_const.mul (Real.continuous_posLog.comp continuous_norm))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 22).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C (2 * Real.log 2), fun z => ?_⟩
  rcases le_or_gt ‖z‖ 22 with h | h
  · exact (hC z (by simpa using h)).trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  have h0 : 0 < ‖z‖ := by linarith
  have hl : Real.posLog ‖z‖ = Real.log ‖z‖ := Real.posLog_eq_log (by rw [abs_of_pos h0]; linarith)
  have hT : ∫ u, rhoT ρ u = 1 := mass_rhoT hρ
  have e : potT kerH (rhoT ρ) z + 2 * Real.posLog ‖z‖ = ∫ u, (kerH z u + 2 * Real.log ‖z‖) * rhoT ρ u := by
    simp only [add_mul]
    rw [integral_add (ker_int ρ z) ((T_int hρ).const_mul _), integral_const_mul, hT, mul_one, hl]; rfl
  rw [e, ← Real.norm_eq_abs]
  have hb : Integrable fun u => 2 * Real.log 2 * rhoT ρ u := (T_int hρ).const_mul _
  refine (norm_integral_le_of_norm_le hb (ae_of_all _ fun u => ?_)).trans_eq (by rw [integral_const_mul, hT, mul_one])
  rw [rhoT_apply hρ]
  by_cases hu : ρ u = 0
  · rw [hu]; simp
  have hu1 : ‖u‖ ≤ 11 := by
    have h1 := mem_ball_iff_norm.1 (hρ.supp (subset_tsupport ρ hu))
    have h2 : ‖(10 * Complex.I : ℂ)‖ = 10 := by simp
    have h3 := norm_le_norm_add_norm_sub' u (10 * Complex.I)
    linarith
  have key : ∀ v : ℂ, ‖v‖ ≤ 11 → |Real.log ‖z‖ - Real.log ‖z - v‖| ≤ Real.log 2 := by
    intro v hv
    have a1 : ‖z‖ / 2 ≤ ‖z - v‖ := by have := norm_sub_norm_le z v; linarith
    have a2 : ‖z - v‖ ≤ 2 * ‖z‖ := by have := norm_sub_le z v; linarith
    have b1 := Real.log_le_log (by positivity) a1
    have b2 := Real.log_le_log (by linarith) a2
    rw [Real.log_div h0.ne' two_ne_zero] at b1
    rw [Real.log_mul two_ne_zero h0.ne'] at b2
    rw [abs_le]; constructor <;> linarith
  have k1 := abs_le.1 (key u hu1)
  have k2 := abs_le.1 (key (star u) (by rwa [norm_star]))
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hρ.nonneg u)]
  refine mul_le_mul_of_nonneg_right ?_ (hρ.nonneg u)
  unfold kerH
  rw [abs_le]; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

/-- The covariance of `G_σ` is `-log|z-w| + gH z w`. -/
def gH (ρ : ℂ → ℝ) (z w : ℂ) : ℝ :=
  -Real.log ‖z - star w‖ + (-potT kerH (rhoT ρ) z - potT kerH (rhoT ρ) w + pair kerH (rhoT ρ) (rhoT ρ))

theorem bulk_eq (hρ : IsSigma ρ) : bulkKer (gH ρ) = pinKer kerH (pinOf ρ) := by
  rw [pinKer_eq hρ]; funext z w; simp only [bulkKer, gH, pinT, kerH]; ring

theorem sub_star_im (z w : ℂ) : (z - star w).im = z.im + w.im := by simp

theorem sub_star_pos {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) : z.im + w.im ≤ ‖z - star w‖ ∧ 0 < ‖z - star w‖ := by
  have h := (le_abs_self _).trans (Complex.abs_im_le_norm (z - star w))
  rw [sub_star_im] at h; exact ⟨h, by linarith⟩

theorem gH_cont (ρ : ℂ → ℝ) : Cont2 (gH ρ) (points hWin) := by
  have hp := S11P.cont_potT (rhoT ρ)
  refine ContinuousOn.add (ContinuousOn.neg (ContinuousOn.log ?_ fun p hp => (sub_star_pos hp.1 hp.2).2.ne')) ?_
  · exact (continuous_fst.sub (continuous_star.comp continuous_snd)).norm.continuousOn
  · exact (((hp.comp continuous_fst).neg.sub (hp.comp continuous_snd)).add continuous_const).continuousOn

theorem gH_field (hρ : IsSigma ρ) : IsGaussField hWin (bulkKer (gH ρ)) (pinnedField ρ) := by
  have h := isGauss_id.1 (S11M2.gauss_pin (σ := rhoT ρ) (mass_rhoT hρ))
  rw [bulk_eq hρ]; unfold pinnedField; rwa [pinKer_eq hρ]

theorem pin_good (hγ : γ ∈ Ioo 0 2) (hρ : IsSigma ρ) : ∀ᵐ h ∂pinnedField ρ, AreaWeyl γ h := by
  have h1 := S03S2.loc_free .half (pinned_free hρ).1
  rw [Measure.map_id] at h1
  exact area_class hγ hWin _ h1

theorem posLog_two (x : ℝ) : Real.posLog (2 * x) ≤ Real.log 2 + Real.posLog x := by
  have := Real.posLog_mul (x := 2) (y := x)
  rwa [Real.posLog_eq_log (x := 2) (by rw [abs_of_pos two_pos]; norm_num)] at this

/-- Two bounds for `gH` near `w`. -/
theorem gH_bd (hρ : IsSigma ρ) : ∃ C, 0 ≤ C ∧ ∀ w : ℂ, 0 < w.im → ∀ a ∈ Metric.closedBall w (w.im / 2), ∀ b ∈ Metric.closedBall w (w.im / 2),
    |gH ρ a b - (-Real.log w.im + 4 * Real.posLog ‖w‖)| ≤ C := by
  obtain ⟨C, hC⟩ := pot_bd hρ
  set P := pair kerH (rhoT ρ) (rhoT ρ)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have l3 := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
  have l2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  refine ⟨2 * C + |P| + Real.log 3 + 4 * Real.log 2, by positivity, fun w hw => ?_⟩
  have hR : w.im ≤ ‖w‖ := (le_abs_self _).trans (Complex.abs_im_le_norm w)
  have key : ∀ a ∈ Metric.closedBall w (w.im / 2), w.im / 2 ≤ a.im ∧ |potT kerH (rhoT ρ) a + 2 * Real.posLog ‖w‖| ≤ C + 2 * Real.log 2 := by
    intro a ha
    have ha := mem_closedBall_iff_norm.1 ha
    have h1 := (Complex.abs_im_le_norm (a - w)).trans ha
    rw [Complex.sub_im, abs_le] at h1
    have h2 : ‖w‖ ≤ 2 * ‖a‖ := by have := norm_sub_norm_le w a; rw [norm_sub_rev] at this; linarith
    have h3 : ‖a‖ ≤ 2 * ‖w‖ := by have := norm_sub_norm_le a w; linarith
    have h4 := (Real.posLog_le_posLog (by linarith [norm_nonneg w, norm_nonneg a]) h2).trans (posLog_two _)
    have h5 := (Real.posLog_le_posLog (by linarith [norm_nonneg w, norm_nonneg a]) h3).trans (posLog_two _)
    have h6 := abs_le.1 (hC a)
    refine ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩
  intro a ha b hb
  obtain ⟨a1, a2⟩ := key a ha
  obtain ⟨b1, b2⟩ := key b hb
  have ha := mem_closedBall_iff_norm.1 ha
  have hb := mem_closedBall_iff_norm.1 hb
  obtain ⟨n1, n2⟩ := sub_star_pos (show 0 < a.im by linarith) (show 0 < b.im by linarith)
  have n3 : ‖a - star b‖ ≤ 3 * w.im := by
    have e : a - star b = (a - w) + (w - star w) - star (b - w) := by rw [star_sub]; ring
    have e2 : ‖w - star w‖ = 2 * w.im := by
      have : w - star w = ((2 * w.im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp; ring
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_star]
    have := norm_add_le (a - w) (w - star w)
    linarith
  have m1 := Real.log_le_log n2 n3
  rw [Real.log_mul (by norm_num) hw.ne'] at m1
  have m2 := Real.log_le_log hw (show w.im ≤ ‖a - star b‖ by linarith)
  have a2 := abs_le.1 a2
  have b2 := abs_le.1 b2
  have hP := abs_le.1 (le_refl |P|)
  unfold gH
  rw [abs_le]
  constructor <;> linarith [a2.1, a2.2, b2.1, b2.2, hP.1, hP.2]

theorem log_cont (b : ℝ) : ContinuousOn (fun z : ℂ => b * Real.log ‖z‖) (points hWin) :=
  continuousOn_const.mul (ContinuousOn.log continuous_norm.continuousOn fun z hz => by
    have hz : 0 < z.im := hz
    exact norm_ne_zero_iff.2 fun h => by rw [h] at hz; simp at hz)

/-- **The comparison for `H`.** -/
theorem gmc_H (hγ : γ ∈ Ioo 0 2) (hρ : IsSigma ρ) : ∃ (c : ℝ≥0) (C : ℝ), ∀ w : ℂ, 0 < w.im → ∀ r, 0 < r → 4 * r ≤ w.im → ∀ V : ℝ≥0,
    (V : ℝ) = γ ^ 2 * (-Real.log r - Real.log w.im + 4 * Real.posLog ‖w‖) → ∀ τ : ℝ,
    kc c * ∫⁻ h, G (ex τ * qArea γ h (Metric.ball w r)) ∂lawH γ ρ ≤
      ∫⁻ x, G (ex (τ + C + γ ^ 2 / 2 * Real.log ‖w‖ + (2 + γ ^ 2 / 2) * Real.log r + x)) ∂gaussianReal 0 V := by
  obtain ⟨C, hC0, hC⟩ := gH_bd hρ
  have hg2 : 0 < γ ^ 2 := pow_pos hγ.1 2
  have l4 := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
  refine ⟨⟨γ ^ 2 * (C + Real.log 4), by positivity⟩, γ ^ 2 / 2 * Real.log 2 + Real.log π + γ ^ 2 / 2 * C, fun w hw r hr hrw V hV τ => ?_⟩
  set B := Metric.ball w r with hB
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hR : w.im ≤ ‖w‖ := (le_abs_self _).trans (Complex.abs_im_le_norm w)
  have hU : Metric.closedBall w (2 * r) ⊆ Metric.closedBall w (w.im / 2) := Metric.closedBall_subset_closedBall (by linarith)
  have hUp : Metric.closedBall w (w.im / 2) ⊆ points hWin := fun a ha => by
    have h1 := (Complex.abs_im_le_norm (a - w)).trans (mem_closedBall_iff_norm.1 ha)
    rw [Complex.sub_im, abs_le] at h1
    show 0 < a.im
    linarith
  have hBU : B ⊆ Metric.closedBall w (w.im / 2) := (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hU
  have mQ : Measurable fun h : HField => G (ex τ * qArea γ h B) :=
    G_cont.measurable.comp (((Measure.measurable_coe hBm).comp (((S03A2M.choice_borel γ).1 hWin).1)).const_mul _)
  have mL : Measurable fun g : HField => g + regular hWin fun z => bN γ * Real.log ‖z‖ := measurable_addlg γ
  unfold lawH
  rw [lintegral_map mQ mL]
  set τ' := τ + γ ^ 2 / 2 * (Real.log 2 + Real.log ‖w‖) with hτ'
  have h1 : ∀ᵐ h ∂pinnedField ρ, G (ex τ * qArea γ (h + regular hWin fun z => bN γ * Real.log ‖z‖) B) ≤ G (ENNReal.ofReal (Real.exp τ') * qArea γ h B) := by
    filter_upwards [pin_good hγ hρ] with h hh
    refine G_mono ?_
    rw [hh.weyl _ (log_cont (bN γ)), withDensity_apply _ hBm]
    have h2 : ∫⁻ z in B, ENNReal.ofReal (Real.exp (γ * (bN γ * Real.log ‖z‖))) ∂qArea γ h ≤ ex (γ ^ 2 / 2 * (Real.log 2 + Real.log ‖w‖)) * qArea γ h B := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' hBm fun z hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have hz1 : 0 < z.im := hUp (hBU hz)
      have hz2 : 0 < ‖z‖ := hz1.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm z))
      have h3 : ‖z‖ ≤ 2 * ‖w‖ := by have := norm_sub_norm_le z w; have := mem_ball_iff_norm.1 hz; linarith
      have h4 := Real.log_le_log hz2 h3
      rw [Real.log_mul two_ne_zero (by linarith)] at h4
      calc γ * (bN γ * Real.log ‖z‖) = γ ^ 2 / 2 * Real.log ‖z‖ := by unfold bN; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
    refine (mul_le_mul' le_rfl h2).trans_eq ?_
    rw [← mul_assoc, ← ex_add]; rfl
  refine (mul_le_mul' le_rfl (lintegral_mono_ae h1)).trans ?_
  refine (gmc hγ (gH_cont ρ) (gH_field hρ) ((pin_good hγ hρ).mono fun _ h => h.self) hr (hU.trans hUp) (v := -Real.log w.im + 4 * Real.posLog ‖w‖ - C)
    (fun a ha b hb => by linarith [(abs_le.1 (hC w hw a (hU ha) b (hU hb))).1]) _ V ?_ (Real.exp_pos τ')).trans ?_
  · rw [hV, Real.log_mul (by norm_num) hr.ne']
    show _ ≤ _ + γ ^ 2 * (C + Real.log 4)
    refine le_of_eq ?_
    ring
  refine lintegral_mono fun x => G_mono ?_
  have h5 : (∫⁻ z in B, ENNReal.ofReal (Real.exp (γ ^ 2 * gH ρ z z / 2))) ≤
      ex (γ ^ 2 / 2 * (-Real.log w.im + 4 * Real.posLog ‖w‖ + C) + (2 * Real.log r + Real.log π)) := by
    have h6 : volume B = ex (2 * Real.log r + Real.log π) := by
      rw [hB, Complex.volume_ball]
      unfold ex
      rw [Real.exp_add, Real.exp_log Real.pi_pos, two_mul, Real.exp_add, Real.exp_log hr, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow hr.le, sq,
        ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    rw [ex_add, ← h6, ← setLIntegral_const]
    refine setLIntegral_mono' hBm fun z hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := (abs_le.1 (hC w hw z (hBU hz) z (hBU hz))).2
    have h7 := mul_le_mul_of_nonneg_left (show gH ρ z z ≤ -Real.log w.im + 4 * Real.posLog ‖w‖ + C by linarith) (show 0 ≤ γ ^ 2 / 2 by positivity)
    linarith
  refine (mul_le_mul' (mul_le_mul' le_rfl h5) le_rfl).trans_eq ?_
  show ex τ' * _ * _ = _
  rw [← ex_add, ← ex_add]
  congr 1
  rw [hτ', hV]; ring

end MoT.N30
