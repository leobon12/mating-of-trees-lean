import MoT.Num.N30_BallCov

/-!
# The concave comparison for the area of a ball

`gmc`: for a field with the covariance `-log|z-w| + g`, `g ≥ v` on the ball `B(z,2r)`: `kc c * E G(t μ(B(z,r))) ≤ E G(t a e^{X - V/2})`, where `a = E μ(B(z,r))` and `X` is
one Gaussian variable of variance `V ≤ γ² (v - log 4r) + c`. The constant `kc c` depends on `c` only. This is the comparison in (eq:boxarea).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.N30

open MoT.Anc MoT.S03F1 MoT.S03A1B MoT.S03A2 MoT.S03A5

variable {γ : ℝ} {U : Window} {g : ℂ → ℂ → ℝ} {μ : Measure (Fld U)}

/-- The mean of the error of the densities. -/
theorem err_zero {B K : Set ℂ} (hB : MeasurableSet B) (hBK : B ⊆ K) (hK : IsCompact K) {m : ℝ × ℂ → ℝ} (hm : Measurable m) {C D : ℝ}
    (hmC : ∀ i, 0 ≤ m i ∧ m i ≤ C) {R : ℂ → ℝ} (hR : Measurable R) (hRD : ∀ t, |R t| ≤ D)
    (hl : ∀ t ∈ B, Tendsto (fun s => m (s, t)) atTop (𝓝 (R t))) :
    Tendsto (fun j => ∫⁻ s, ∫⁻ t in B, ENNReal.ofReal |m (s, t) - R t| ∂volume ∂kap j) atTop (𝓝 0) := by
  refine kap_tendsto ?_
  have hfin : volume B < ⊤ := (measure_mono hBK).trans_lt hK.measure_lt_top
  have h0 : (0 : ℝ≥0∞) = ∫⁻ _ in B, 0 ∂(volume : Measure ℂ) := by simp
  rw [h0]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => ENNReal.ofReal (C + D)) (Eventually.of_forall fun s => ?_)
    (Eventually.of_forall fun s => ae_of_all _ fun t => ENNReal.ofReal_le_ofReal ?_) ?_ ?_
  · exact ((hm.comp measurable_prodMk_left).sub hR).abs.ennreal_ofReal
  · refine (abs_sub _ _).trans (add_le_add ?_ (hRD t))
    rw [abs_of_nonneg (hmC _).1]; exact (hmC _).2
  · rw [setLIntegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne
  · refine (ae_restrict_iff' hB).2 (ae_of_all _ fun t ht => ?_)
    have h1 := ((hl t ht).sub_const (R t)).abs
    rw [sub_self, abs_zero] at h1
    have h2 := (ENNReal.continuous_ofReal.tendsto _).comp h1
    rwa [ENNReal.ofReal_zero] at h2

theorem gmc (hγ : γ ∈ Ioo 0 2) (hg : Cont2 g (points U)) (H : IsGaussField U (bulkKer g) μ) (hG : ∀ᵐ h ∂μ, AreaGood γ h) {z : ℂ} {r v : ℝ}
    (hr : 0 < r) (hU : Metric.closedBall z (2 * r) ⊆ points U)
    (hv : ∀ a ∈ Metric.closedBall z (2 * r), ∀ b ∈ Metric.closedBall z (2 * r), v ≤ g a b) (c V : ℝ≥0)
    (hV : (V : ℝ) ≤ γ ^ 2 * (v - Real.log (4 * r)) + c) {t : ℝ} (ht : 0 < t) :
    kc c * ∫⁻ h, G (ENNReal.ofReal t * qArea γ h (Metric.ball z r)) ∂μ ≤
      ∫⁻ x, G (ENNReal.ofReal t * (∫⁻ w in Metric.ball z r, ENNReal.ofReal (Real.exp (γ ^ 2 * g w w / 2))) * ex (x - V / 2)) ∂gaussianReal 0 V := by
  have hP := H.1
  set B := Metric.ball z r with hBd
  set K := Metric.closedBall z r with hKd
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hBK : B ⊆ K := Metric.ball_subset_closedBall
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKU : K ⊆ points U := (Metric.closedBall_subset_closedBall (by linarith)).trans hU
  obtain ⟨Y, m, s₀, C, hY, hm, hmC, hd, hlim⟩ := (kit_area hγ hg H).loc K hKU hK
  obtain ⟨s₁, hs₁⟩ := cov_low hg H hr hU hBK hv hd
  -- the density
  have hRc : ContinuousOn (fun w => Real.exp (γ ^ 2 * g w w / 2)) (points U) := by
    have : ContinuousOn (fun w => g w w) (points U) := ContinuousOn.comp (g := fun p : ℂ × ℂ => g p.1 p.2) hg (f := fun w => (w, w)) (by fun_prop)
      fun w hw => ⟨hw, hw⟩
    exact ((continuousOn_const.mul this).div_const 2).rexp
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (hRc.mono hKU)
  set R : ℂ → ℝ := B.indicator fun w => Real.exp (γ ^ 2 * g w w / 2) with hRd
  have hRm : Measurable R := by
    classical
    have := (hRc.mono (hBK.trans hKU)).measurable_piecewise (g := (0 : ℂ → ℝ)) continuousOn_const hBm
    rwa [piecewise_eq_indicator] at this
  have hRB : ∀ w ∈ B, R w = Real.exp (γ ^ 2 * g w w / 2) := fun w hw => indicator_of_mem hw _
  have hR0 : ∀ w, 0 ≤ R w := fun w => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) w
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD z (Metric.mem_closedBall_self hr.le))
  have hRD : ∀ w, |R w| ≤ D := fun w => by
    by_cases hw : w ∈ B
    · rw [hRB w hw]; exact hD w (hBK hw)
    · rw [hRd, indicator_of_notMem hw, abs_zero]; exact hD0
  set a : ℝ≥0∞ := ∫⁻ w in B, ENNReal.ofReal (R w) with ha
  have ea : (∫⁻ w in B, ENNReal.ofReal (Real.exp (γ ^ 2 * g w w / 2))) = a := setLIntegral_congr_fun hBm fun w hw => by simp only [hRB w hw]
  rw [ea]
  have hRe : Measurable fun w => ENNReal.ofReal (R w) := hRm.ennreal_ofReal
  have volB : volume B < ⊤ := measure_ball_lt_top
  have aT : a ≠ ⊤ := by
    refine ((setLIntegral_mono measurable_const fun w _ => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hRD w))).trans_lt ?_).ne
    rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top volB
  have a0 : a ≠ 0 := by
    rw [ha, Ne, setLIntegral_eq_zero_iff hBm hRe]
    intro h
    have h2 : volume B = 0 := by
      refine measure_mono_null (fun w hw => ?_) h
      intro h3
      have := h3 hw
      rw [hRB w hw] at this
      exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' this
    exact (Metric.measure_ball_pos volume z hr).ne' h2
  set n : Measure ℂ := a⁻¹ • (volume.restrict B).withDensity fun w => ENNReal.ofReal (R w) with hn
  have nP : IsProbabilityMeasure n := ⟨by
    rw [hn, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul]; exact ENNReal.inv_mul_cancel a0 aT⟩
  have nB : ∀ᵐ w ∂n, w ∈ B :=
    Measure.ae_smul_measure ((withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hBm)) _
  have mwk : ∀ ω s, Measurable fun w => wk Y μ (s, w) ω := fun ω s => hY.meas_wk.comp (measurable_const.prodMk measurable_prodMk_left)
  -- the two parts
  set M : ℕ → Fld U → ℝ≥0∞ := fun j ω => ∫⁻ i, wk Y μ i ω ∂((kap j).prod n) with hM
  set E : ℕ → Fld U → ℝ≥0∞ := fun j ω => ∫⁻ s, ∫⁻ w in B, ENNReal.ofReal |m (s, w) - R w| * wk Y μ (s, w) ω ∂volume ∂kap j with hE
  have mE2 : Measurable fun p : (Fld U × ℝ) × ℂ => ENNReal.ofReal |m (p.1.2, p.2) - R p.2| * wk Y μ (p.1.2, p.2) p.1.1 := by
    refine Measurable.mul ?_ (hY.meas_wk.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    exact ((hm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).sub (hRm.comp measurable_snd)).abs.ennreal_ofReal
  have mE1 : Measurable fun p : Fld U × ℝ => ∫⁻ w in B, ENNReal.ofReal |m (p.2, w) - R w| * wk Y μ (p.2, w) p.1 ∂volume :=
    mE2.lintegral_prod_right' (ν := volume.restrict B)
  have mE : ∀ j, Measurable (E j) := fun j => mE1.lintegral_prod_right' (ν := kap j)
  have mM : ∀ j, Measurable (M j) := fun j => hY.meas_wk.lintegral_prod_right' (ν := (kap j).prod n)
  have split : ∀ j ω, mass Y m μ volume (kap j) B ω ≤ a * M j ω + E j ω := by
    intro j ω
    have e1 : a * M j ω = ∫⁻ s, ∫⁻ w in B, ENNReal.ofReal (R w) * wk Y μ (s, w) ω ∂volume ∂kap j := by
      have k1 : Measurable fun i : ℝ × ℂ => wk Y μ i ω := hY.meas_wk.comp measurable_prodMk_left
      rw [hM]
      simp only
      rw [lintegral_prod _ k1.aemeasurable, ← lintegral_const_mul' _ _ aT]
      refine lintegral_congr fun s => ?_
      rw [hn, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel a0 aT, one_mul,
        lintegral_withDensity_eq_lintegral_mul _ hRe (mwk ω s)]
      rfl
    have k2 : Measurable fun s => ∫⁻ w in B, ENNReal.ofReal |m (s, w) - R w| * wk Y μ (s, w) ω ∂volume := mE1.comp measurable_prodMk_left
    rw [e1, hE]
    simp only
    rw [← lintegral_add_right _ k2]
    refine lintegral_mono fun s => ?_
    have k3 : Measurable fun w => ENNReal.ofReal |m (s, w) - R w| * wk Y μ (s, w) ω :=
      (((hm.comp measurable_prodMk_left).sub hRm).abs.ennreal_ofReal).mul (mwk ω s)
    rw [← lintegral_add_right _ k3]
    refine lintegral_mono fun w => ?_
    rw [← add_mul, ← ENNReal.ofReal_add (hR0 w) (abs_nonneg _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (m (s, w) - R w)])) le_rfl
  set e : ℕ → ℝ≥0∞ := fun j => ∫⁻ s, ∫⁻ w in B, ENNReal.ofReal |m (s, w) - R w| ∂volume ∂kap j with he
  have eE : ∀ j, ∫⁻ ω, E j ω ∂μ = e j := by
    intro j
    rw [hE, he]
    simp only
    rw [lintegral_lintegral_swap mE1.aemeasurable]
    refine lintegral_congr fun s => ?_
    have k4 : Measurable fun p : Fld U × ℂ => ENNReal.ofReal |m (s, p.2) - R p.2| * wk Y μ (s, p.2) p.1 :=
      mE2.comp (f := fun p : Fld U × ℂ => ((p.1, s), p.2)) ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    rw [lintegral_lintegral_swap k4.aemeasurable]
    refine lintegral_congr fun w => ?_
    have := lintegral_wk hY.gauss hY.cent (s, w)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, this, mul_one]
  have e0 : Tendsto e atTop (𝓝 0) := err_zero hBm hBK hK hm hmC hRm hRD fun w hw => by rw [hRB w hw]; exact hlim w (hBK hw)
  -- one step
  set RHS := ∫⁻ x, G (ENNReal.ofReal t * a * ex (x - V / 2)) ∂gaussianReal 0 V with hRHS
  have ta : ENNReal.ofReal t * a = ENNReal.ofReal (t * a.toReal) := by rw [ENNReal.ofReal_mul ht.le, ENNReal.ofReal_toReal aT]
  have tap : 0 < t * a.toReal := mul_pos ht (ENNReal.toReal_pos a0 aT)
  have large : ∀ s : ℝ, ∀ᶠ j : ℕ in atTop, s ≤ 2 ^ j := fun s => (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop s
  have step : ∀ᶠ j in atTop, ∫⁻ ω, G (ENNReal.ofReal t * mass Y m μ volume (kap j) B ω) ∂μ ≤ (kc c)⁻¹ * RHS + ENNReal.ofReal t * e j := by
    filter_upwards [large s₁] with j hj
    have hS : ∀ᵐ i ∂((kap j).prod n), i ∈ Ici s₁ ×ˢ B := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (kap_ae j), Measure.quasiMeasurePreserving_snd.ae nB] with i h1 h2 using ⟨hj.trans h1, h2⟩
    have k := comp_wick (m := (kap j).prod n) hY.gauss hY.cent (hY.meas_wk.comp measurable_swap) c V hS (fun p hp q hq => by
      have := hs₁ p.1 hp.1 q.1 hq.1 p.2 hp.2 q.2 hq.2
      exact hV.trans (by linarith)) tap
    calc _ ≤ ∫⁻ ω, (G (ENNReal.ofReal (t * a.toReal) * M j ω) + ENNReal.ofReal t * E j ω) ∂μ := by
          refine lintegral_mono fun ω => ?_
          refine (G_mono (mul_le_mul' le_rfl (split j ω))).trans ?_
          rw [mul_add, ← mul_assoc, ta]; exact G_add _ _
      _ = ∫⁻ ω, G (ENNReal.ofReal (t * a.toReal) * M j ω) ∂μ + ENNReal.ofReal t * e j := by
          rw [lintegral_add_right _ ((mE j).const_mul _), lintegral_const_mul _ (mE j), eE]
      _ ≤ _ := by
          refine add_le_add ?_ le_rfl
          rw [← ENNReal.mul_le_iff_le_inv (kc_pos c) (kc_top c), hRHS, ta]
          exact k
  -- the limit
  have ptw : ∀ᵐ h ∂μ, G (ENNReal.ofReal t * qArea γ h B) ≤ liminf (fun j => G (ENNReal.ofReal t * mass Y m μ volume (kap j) B h)) atTop := by
    obtain ⟨seq, hseq, hvg⟩ := lim_area hG
    filter_upwards [hvg] with h hh
    have h1 := vg_open hh Metric.isOpen_ball (hK.of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall)
      (Metric.closure_ball_subset_closedBall.trans hKU)
    have h2 : liminf (fun j => seq h j B) atTop ≤ liminf (fun j => mass Y m μ volume (kap j) B h) atTop := by
      refine liminf_le_liminf ?_
      filter_upwards [large s₀] with j hj
      have h3 := congrArg (fun ν : Measure ℂ => ν B) (hseq h j B (hBK.trans hKU) hBm)
      simp only [Measure.restrict_apply_self, withDensity_apply _ hBm, Measure.restrict_restrict hBm, inter_self] at h3
      rw [h3, hY.mass_avd hm]
      refine setLIntegral_mono' hBm fun w hw => ?_
      exact (avg_eq hY hm (fun i => (hmC i).1) hd hj (hBK hw) h dens_area_meas dens_area_nonneg).1
    have mon : Monotone fun x : ℝ≥0∞ => G (ENNReal.ofReal t * x) := fun x y h => G_mono (mul_le_mul' le_rfl h)
    have con : Continuous fun x : ℝ≥0∞ => G (ENNReal.ofReal t * x) := G_cont.comp (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top)
    refine (mon (h1.trans h2)).trans_eq ?_
    exact mon.map_liminf_of_continuousAt _ con.continuousAt
  have mQ : ∀ j, AEMeasurable (fun h => G (ENNReal.ofReal t * mass Y m μ volume (kap j) B h)) μ := fun j =>
    (G_cont.measurable.comp ((hY.meas_mass hm (kap j) B).const_mul _)).aemeasurable
  rw [ENNReal.mul_le_iff_le_inv (kc_pos c) (kc_top c)]
  have lim : Tendsto (fun j => (kc c)⁻¹ * RHS + ENNReal.ofReal t * e j) atTop (𝓝 ((kc c)⁻¹ * RHS)) := by
    have := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal t) e0 (Or.inr ENNReal.ofReal_ne_top)).const_add ((kc c)⁻¹ * RHS)
    rwa [mul_zero, add_zero] at this
  calc _ ≤ ∫⁻ h, liminf (fun j => G (ENNReal.ofReal t * mass Y m μ volume (kap j) B h)) atTop ∂μ := lintegral_mono_ae ptw
    _ ≤ liminf (fun j => ∫⁻ h, G (ENNReal.ofReal t * mass Y m μ volume (kap j) B h) ∂μ) atTop := lintegral_liminf_le' mQ
    _ ≤ liminf (fun j => (kc c)⁻¹ * RHS + ENNReal.ofReal t * e j) atTop := liminf_le_liminf step
    _ = _ := lim.liminf_eq

end MoT.N30
