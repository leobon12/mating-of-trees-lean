import MoT.Num.N23_ray_mom_chaos

/-! # 23.6, first moment along a ray, b: the second moments under the cone

The patch `Kp` is the closed disk of radius `1/10` around `1/2`; tests of radius at most `1/10` around its points live in
`3/10 ≤ |w| ≤ 7/10`. There the radial part of the cone is at most `3 Q`, and on the event `Fb N` (three paths at most `N` on `[0, 3]`)
it is bounded below, and so is the radial part of the pinned field on both sides. So the second moment of the mass `Zs` under the lateral
field is at most a constant times the one under the pinned field (`sq_lat`), and the one under the cone is at most a constant times the one
under the lateral field (`sq_cone`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.RayMom

open MoT.S03A1A MoT.S03F1

/-- The closed patch. -/
def Kp : Set ℂ := Metric.closedBall (1 / 2) (1 / 10)

theorem kp_compact : IsCompact Kp := isCompact_closedBall _ _

/-- The points at distance less than `1/10` from the patch. -/
theorem near_patch {z w : ℂ} (hz : z ∈ Kp) {r : ℝ} (hr : r ≤ 1 / 10) (hw : ‖w - z‖ < r) : 3 / 10 ≤ ‖w‖ ∧ ‖w‖ ≤ 7 / 10 := by
  have h1 : ‖z - 1 / 2‖ ≤ 1 / 10 := mem_closedBall_iff_norm.1 hz
  have h2 : ‖w - 1 / 2‖ ≤ 1 / 5 := by
    have h := norm_add_le (w - z) (z - 1 / 2)
    rw [sub_add_sub_cancel] at h
    linarith
  have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have h4 : ‖w‖ ≤ ‖w - 1 / 2‖ + ‖(1 / 2 : ℂ)‖ := by
    have h := norm_add_le (w - 1 / 2) (1 / 2 : ℂ)
    rwa [sub_add_cancel] at h
  have h5 : ‖(1 / 2 : ℂ)‖ ≤ ‖w‖ + ‖w - 1 / 2‖ := by
    have h := norm_sub_le w (w - 1 / 2)
    rwa [sub_sub_cancel] at h
  constructor <;> linarith

theorem log_win {w : ℂ} (h1 : 3 / 10 ≤ ‖w‖) (h2 : ‖w‖ ≤ 7 / 10) : -3 ≤ Real.log ‖w‖ ∧ Real.log ‖w‖ < 0 := by
  have h0 : 0 < ‖w‖ := by linarith
  refine ⟨?_, Real.log_neg h0 (by linarith)⟩
  have h3 := Real.one_sub_inv_le_log_of_pos h0
  have h4 : ‖w‖⁻¹ ≤ 10 / 3 := by
    rw [show (10 : ℝ) / 3 = (3 / 10)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) h1
  linarith

theorem exp_small {s : ℝ} (hs : 9 ≤ s) : Real.exp (-s) ≤ 1 / 10 := by
  rw [Real.exp_neg, show (1 : ℝ) / 10 = 10⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp s])

theorem nine_le {j : ℕ} (hj : 4 ≤ j) : (9 : ℝ) ≤ 2 ^ j := by
  have h : (2 : ℝ) ^ 4 ≤ 2 ^ j := pow_le_pow_right₀ one_le_two hj
  norm_num at h
  linarith

/-! ## The event on the paths -/

/-- The three paths of the negative half-line are at most `N` on `[0, 3]`. -/
def Fb (N : ℝ) : Set TwoSided := {b | ∀ i, ∀ t ∈ Icc (0 : ℝ≥0) 3, |b.2.1 i t| ≤ N}

theorem meas_Fb (N : ℝ) : MeasurableSet (Fb N) := by
  have h1 : IsClosed {w : HalfPath | ∀ t ∈ Icc (0 : ℝ≥0) 3, |w t| ≤ N} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_le (continuous_abs.comp (continuous_eval_const t)) continuous_const
  have h2 : Fb N = ⋂ i : Fin 3, (fun b : TwoSided => b.2.1 i) ⁻¹' {w : HalfPath | ∀ t ∈ Icc (0 : ℝ≥0) 3, |w t| ≤ N} := by
    ext b; simp only [Fb, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [h2]
  exact MeasurableSet.iInter fun i => h1.measurableSet.preimage ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))

theorem Fb_full {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ N : ℕ, twoSided (Fb N)ᶜ ≤ ε := by
  have hm : Antitone fun N : ℕ => (Fb (N : ℝ))ᶜ := fun N N' h =>
    compl_subset_compl.2 fun b hb i t ht => (hb i t ht).trans (by exact_mod_cast h)
  have he : ⋂ N : ℕ, (Fb (N : ℝ))ᶜ = ∅ := by
    rw [← compl_iUnion, compl_empty_iff, eq_univ_iff_forall]
    intro b
    have hb : ∀ i : Fin 3, ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ≥0) 3, ‖b.2.1 i t‖ ≤ C := fun i =>
      isCompact_Icc.exists_bound_of_continuousOn (b.2.1 i).continuous.continuousOn
    choose C hC using hb
    obtain ⟨N, hN⟩ := exists_nat_ge (max (C 0) (max (C 1) (C 2)))
    have hi : ∀ i, C i ≤ max (C 0) (max (C 1) (C 2)) := by
      intro i
      fin_cases i
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    exact mem_iUnion.2 ⟨N, fun i t ht => (hC i t ht).trans ((hi i).trans hN)⟩
  have ht := tendsto_measure_iInter_atTop (μ := twoSided) (fun N : ℕ => (meas_Fb (N : ℝ)).compl.nullMeasurableSet) hm
    ⟨0, measure_ne_top _ _⟩
  rw [he, measure_empty] at ht
  obtain ⟨N, hN⟩ := (ht.eventually_lt_const hε).exists
  exact ⟨N, hN.le⟩

theorem time_win {w : ℂ} (h1 : 3 / 10 ≤ ‖w‖) (h2 : ‖w‖ ≤ 7 / 10) : (-Real.log ‖w‖).toNNReal ∈ Icc (0 : ℝ≥0) 3 := by
  refine ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 ?_⟩
  have e : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  rw [e]; linarith [(log_win h1 h2).1]

/-- The radial part of the pinned field on the window. -/
theorem pinRad_le {N : ℝ} {b : TwoSided} (hb : b ∈ Fb N) {w : ℂ} (h1 : 3 / 10 ≤ ‖w‖) (h2 : ‖w‖ ≤ 7 / 10) : |pinRad b w| ≤ 2 * N := by
  have l2 := (log_win h1 h2).2
  have e : pinRad b w = b.2.1 0 (-Real.log ‖w‖).toNNReal - b.2.1 0 0 := by
    show √1 * ((b.1 (Real.log ‖w‖).toNNReal - b.1 0) + (b.2.1 0 (-Real.log ‖w‖).toNNReal - b.2.1 0 0)) = _
    rw [Real.toNNReal_of_nonpos l2.le, Real.sqrt_one]; ring
  have h3 := abs_le.1 (hb 0 _ (time_win h1 h2))
  have h4 := abs_le.1 (hb 0 0 ⟨le_rfl, by norm_num⟩)
  rw [e]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The radial part of the cone on the window: bounded above by a constant, and below on the event. -/
theorem coneRad_win {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (W : ℝ) (b : TwoSided) {w : ℂ} (h1 : 3 / 10 ≤ ‖w‖) (h2 : ‖w‖ ≤ 7 / 10) :
    S08K.coneRad γ W b w ≤ 3 * Q γ ∧ ∀ N, b ∈ Fb N → -(3 * N + 3 * |coneDrift γ W|) ≤ S08K.coneRad γ W b w := by
  obtain ⟨l1, l2⟩ := log_win h1 h2
  have hQ : 0 < Q γ := by
    have h0 := hγ.1
    unfold Q QuantumZipper.Qc; positivity
  have e : S08K.coneRad γ W b w = -condPos 1 (coneDrift γ W) b.2.1 (-Real.log ‖w‖).toNNReal - Q γ * Real.log ‖w‖ := by
    unfold S08K.coneRad firstHit
    rw [ite_eq_right (not_le.2 l2)]
  have h3 := condPos_nonneg 1 (coneDrift γ W) b.2.1 (-Real.log ‖w‖).toNNReal
  rw [e]
  refine ⟨by nlinarith, fun N hb => ?_⟩
  have h4 := S03S2.condPos_le 1 (coneDrift γ W) b.2.1 (-Real.log ‖w‖).toNNReal
  rw [Real.sqrt_one, one_mul, one_mul, one_mul, Real.coe_toNNReal _ (by linarith)] at h4
  have ht := time_win h1 h2
  have h5 := hb 0 _ ht
  have h6 := hb 1 _ ht
  have h7 := hb 2 _ ht
  have h8 : |coneDrift γ W| * -Real.log ‖w‖ ≤ |coneDrift γ W| * 3 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h9 : Q γ * Real.log ‖w‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hQ.le l2.le
  linarith

/-! ## A function added to the field, on the density -/

theorem test_mono {u v : ℂ → ℝ} (hu : LocallyIntegrableOn u (points ⊤)) (hv : LocallyIntegrableOn v (points ⊤)) {s : ℝ} {z : ℂ}
    (h : ∀ w, ‖w - z‖ < Real.exp (-s) → u w ≤ v w) : regular ⊤ u (Chaos.T s z) ≤ regular ⊤ v (Chaos.T s z) := by
  rw [S03S2.reg_apply hu, S03S2.reg_apply hv]
  refine integral_mono (S03S2.int_test hu _) (S03S2.int_test hv _) fun w => ?_
  dsimp only
  rw [Chaos.T_coe]
  by_cases hw : ‖w - z‖ < Real.exp (-s)
  · exact mul_le_mul_of_nonneg_right (h w hw) (atScale_nonneg isMoll_bulkBump _ _ _)
  · rw [atScale_off isMoll_bulkBump (not_lt.1 hw), mul_zero, mul_zero]

theorem test_const (c s : ℝ) (z : ℂ) : regular ⊤ (fun _ => c) (Chaos.T s z) = c := by
  rw [S03S2.reg_apply ((locallyIntegrable_const c).locallyIntegrableOn _)]
  simp only [Chaos.T_coe]
  rw [integral_const_mul, integral_atScale_one isMoll_bulkBump, mul_one]

theorem dens_nonneg (γ s : ℝ) (z : ℂ) (h : PlaneField) : 0 ≤ Chaos.D γ s z h := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

theorem dens_add (γ s : ℝ) (z : ℂ) (h : PlaneField) (u : ℂ → ℝ) :
    Chaos.D γ s z (h + regular ⊤ u) = Real.exp (γ / 2 * regular ⊤ u (Chaos.T s z)) * Chaos.D γ s z h := by
  unfold Chaos.D
  rw [S03S2.add_app, mul_add (γ / 2), Real.exp_add]; ring

/-- The averaged density is the mean of the densities over the scales. -/
theorem den_lint (γ : ℝ) (h : PlaneField) (j : ℕ) (z : ℂ) :
    ENNReal.ofReal ((Sg γ).den h (2 ^ j) z) = ∫⁻ s, ENNReal.ofReal (Chaos.D γ s z h) ∂MoT.S03A5.kap j := by
  have hn : (((2 ^ j : ℕ)) : ℝ) = (2 : ℝ) ^ j := by push_cast; rfl
  have hle : (2 : ℝ) ^ j ≤ 2 * 2 ^ j := by
    have : (0 : ℝ) < 2 ^ j := by positivity
    linarith
  have hint : IntervalIntegrable (fun s => (Sg γ).D h s z) volume ((2 : ℝ) ^ j) (2 * 2 ^ j) :=
    (Sg γ).int_D h fun s _ => ok_top γ s z
  have e : ∀ s, Chaos.D γ s z h = (Sg γ).D h s z := fun s => by rw [MoT.S03A2.areaS_D, Chaos.D_area]
  simp only [e]
  rw [MoT.S03A5.kap, lintegral_smul_measure, smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal (hint.1) (ae_of_all _ fun s => (Sg γ).D_nonneg h s z),
    ← ENNReal.ofReal_mul (by positivity)]
  unfold MoT.S03A2.Sch.den
  rw [hn, intervalIntegral.integral_of_le hle]

/-! ## The mass against a weight -/

/-- The integral of the weight `f` against the approximant of index `j`. -/
def Zs (γ : ℝ) (ρ : Measure ℂ) (f : ℂ → ℝ≥0∞) (j : ℕ) (h : PlaneField) : ℝ≥0∞ :=
  ∫⁻ z, f z * ENNReal.ofReal ((Sg γ).den h (2 ^ j) z) ∂ρ

theorem meas_Zs (γ : ℝ) (ρ : Measure ℂ) [SFinite ρ] {f : ℂ → ℝ≥0∞} (hf : Measurable f) (j : ℕ) : Measurable (Zs γ ρ f j) :=
  Measurable.lintegral_prod_right' (f := fun q : PlaneField × ℂ => f q.2 * ENNReal.ofReal ((Sg γ).den q.1 (2 ^ j) q.2))
    ((hf.comp measurable_snd).mul (ENNReal.measurable_ofReal.comp ((Sg γ).meas_den2 ⊤ (2 ^ j))))

/-- A function which is at most `c` on the window multiplies the mass by at most `e^{γ c / 2}`. -/
theorem Zs_shift {γ : ℝ} (hγ : 0 < γ) {ρ : Measure ℂ} (hρK : ∀ᵐ z ∂ρ, z ∈ Kp) (f : ℂ → ℝ≥0∞) {u : ℂ → ℝ}
    (hu : LocallyIntegrableOn u (points ⊤)) {c : ℝ} (hc : ∀ w : ℂ, 3 / 10 ≤ ‖w‖ → ‖w‖ ≤ 7 / 10 → u w ≤ c) {j : ℕ} (hj : 4 ≤ j)
    (h : PlaneField) : Zs γ ρ f j (h + regular ⊤ u) ≤ ENNReal.ofReal (Real.exp (γ / 2 * c)) * Zs γ ρ f j h := by
  unfold Zs
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (hρK.mono fun z hz => ?_)
  have h1 : ENNReal.ofReal ((Sg γ).den (h + regular ⊤ u) (2 ^ j) z) ≤
      ENNReal.ofReal (Real.exp (γ / 2 * c)) * ENNReal.ofReal ((Sg γ).den h (2 ^ j) z) := by
    rw [den_lint, den_lint, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((MoT.S03A5.kap_ae j).mono fun s hs => ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, dens_add]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (dens_nonneg γ s z h))
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [← test_const c s z]
    refine test_mono hu ((locallyIntegrable_const c).locallyIntegrableOn _) fun w hw => ?_
    obtain ⟨w1, w2⟩ := near_patch hz (exp_small ((nine_le hj).trans hs)) hw
    exact hc w w1 w2
  calc f z * ENNReal.ofReal ((Sg γ).den (h + regular ⊤ u) (2 ^ j) z)
      ≤ f z * (ENNReal.ofReal (Real.exp (γ / 2 * c)) * ENNReal.ofReal ((Sg γ).den h (2 ^ j) z)) := mul_le_mul' le_rfl h1
    _ = _ := mul_left_comm _ _ _

/-- **The second moments of the mass under the lateral field are bounded.** -/
theorem sq_lat {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (ρ : Measure ℂ) [IsFiniteMeasure ρ] (hρ : ρ Kpᶜ = 0) {p : ℝ} (hp : γ ^ 2 / 4 < p)
    (hI : ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂ρ ∂ρ < ⊤) {f : ℂ → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ z, f z ≤ 1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ j in atTop, ∫⁻ Y, Zs γ ρ f j Y ^ 2 ∂gaussField ⊤ latC ≤ C := by
  have hρK : ∀ᵐ z ∂ρ, z ∈ Kp := by rw [ae_iff]; exact hρ
  obtain ⟨Y, m, s₀, C, H⟩ := Chaos.rep γ hγ Kp kp_compact
  obtain ⟨J, C', hC', hJ⟩ := Chaos.sq_bound hγ hp kp_compact H f hf 1 (fun z => by simpa using hf1 z) ρ hρK hI
  obtain ⟨N, hN⟩ := Fb_full (ε := 1 / 2) (by norm_num)
  have hN' : 1 ≤ 2 * twoSided (Fb (N : ℝ)) := by
    have h1 := prob_add_prob_compl (μ := twoSided) (meas_Fb (N : ℝ))
    have h2 : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := ENNReal.add_halves 1
    have h3 : (1 / 2 : ℝ≥0∞) ≤ twoSided (Fb (N : ℝ)) := by
      by_contra h
      have h4 : twoSided (Fb (N : ℝ)) + twoSided (Fb (N : ℝ))ᶜ < 1 / 2 + 1 / 2 := ENNReal.add_lt_add_of_lt_of_le
        (measure_ne_top _ _) (not_le.1 h) hN
      rw [h1, h2] at h4
      exact lt_irrefl _ h4
    calc (1 : ℝ≥0∞) = 1 / 2 + 1 / 2 := h2.symm
      _ ≤ twoSided (Fb (N : ℝ)) + twoSided (Fb (N : ℝ)) := add_le_add h3 h3
      _ = 2 * twoSided (Fb (N : ℝ)) := (two_mul _).symm
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ / 2 * (2 * N))) with hc
  have hct : c ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  refine ⟨2 * (c ^ 2 * C'), ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top hct.lt_top hC'), ?_⟩
  filter_upwards [eventually_ge_atTop J, eventually_ge_atTop 4,
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop s₀] with j h1 h2 h3
  have mz := (meas_Zs γ ρ hf j).pow_const 2
  have e0 : ∫⁻ h, Zs γ ρ f j h ^ 2 ∂MoT.N23.planeGFF ≤ C' := by
    refine le_of_eq_of_le (lintegral_congr fun h => ?_) (hJ j h1)
    congr 1
    exact lintegral_congr_ae (hρK.mono fun z hz => by dsimp only; rw [al_den H h3 h hz])
  have mp : AEMeasurable (fun q : TwoSided × PlaneField => Zs γ ρ f j (q.2 + regular ⊤ (pinRad q.1)) ^ 2)
      (twoSided.prod (gaussField ⊤ latC)) := mz.comp_aemeasurable pin_split.1
  rw [← pin_split.2, lintegral_map' mz.aemeasurable pin_split.1, fieldSample, lintegral_prod _ mp] at e0
  have e1 : ∀ᵐ b ∂twoSided, b ∈ Fb (N : ℝ) → ∫⁻ Y, Zs γ ρ f j Y ^ 2 ∂gaussField ⊤ latC ≤
      c ^ 2 * ∫⁻ Y, Zs γ ρ f j (Y + regular ⊤ (pinRad b)) ^ 2 ∂gaussField ⊤ latC := by
    filter_upwards [pin_loc] with b hb hbN
    rw [← lintegral_const_mul' _ _ hct]
    refine lintegral_mono fun Y => ?_
    have hb' : LocallyIntegrableOn (fun z => -pinRad b z) (points ⊤) := hb.neg
    have h5 := Zs_shift hγ.1 hρK f hb' (c := 2 * N) (fun w w1 w2 => (neg_le_abs _).trans (pinRad_le hbN w1 w2)) h2
      (Y + regular ⊤ (pinRad b))
    have e5 : Y + regular ⊤ (pinRad b) + regular ⊤ (fun z => -pinRad b z) = Y := by
      rw [add_assoc, ← S03S2.reg_add hb hb']
      simp only [add_neg_cancel]
      rw [Lib.N25_2.regular_zero, add_zero]
    rw [e5] at h5
    calc Zs γ ρ f j Y ^ 2 ≤ (c * Zs γ ρ f j (Y + regular ⊤ (pinRad b))) ^ 2 := pow_le_pow_left' h5 2
      _ = _ := mul_pow _ _ _
  calc ∫⁻ Y, Zs γ ρ f j Y ^ 2 ∂gaussField ⊤ latC
      ≤ 2 * twoSided (Fb (N : ℝ)) * ∫⁻ Y, Zs γ ρ f j Y ^ 2 ∂gaussField ⊤ latC := by
        conv_lhs => rw [← one_mul (∫⁻ Y, Zs γ ρ f j Y ^ 2 ∂gaussField ⊤ latC)]
        exact mul_le_mul' hN' le_rfl
    _ = 2 * ∫⁻ _ in Fb (N : ℝ), (∫⁻ Y, Zs γ ρ f j Y ^ 2 ∂gaussField ⊤ latC) ∂twoSided := by
        rw [setLIntegral_const, mul_assoc, mul_comm (twoSided (Fb (N : ℝ)))]
    _ ≤ 2 * ∫⁻ b in Fb (N : ℝ), c ^ 2 * (∫⁻ Y, Zs γ ρ f j (Y + regular ⊤ (pinRad b)) ^ 2 ∂gaussField ⊤ latC) ∂twoSided :=
        mul_le_mul' le_rfl (lintegral_mono_ae ((ae_restrict_iff' (meas_Fb _)).2 e1))
    _ ≤ 2 * (c ^ 2 * C') := by
        rw [lintegral_const_mul' _ _ hct]
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl ((setLIntegral_le_lintegral _ _).trans e0))

/-- **The second moments of the mass under the cone are bounded.** -/
theorem sq_cone {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (W : ℝ) (ρ : Measure ℂ) [IsFiniteMeasure ρ] (hρ : ρ Kpᶜ = 0) {p : ℝ}
    (hp : γ ^ 2 / 4 < p) (hI : ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂ρ ∂ρ < ⊤) {f : ℂ → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ z, f z ≤ 1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ j in atTop, ∫⁻ h, Zs γ ρ f j h ^ 2 ∂coneField γ W ≤ C := by
  have hρK : ∀ᵐ z ∂ρ, z ∈ Kp := by rw [ae_iff]; exact hρ
  obtain ⟨C, hC, h0⟩ := sq_lat hγ ρ hρ hp hI hf hf1
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ / 2 * (3 * Q γ))) with hc
  have hct : c ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  refine ⟨c ^ 2 * C, ENNReal.mul_lt_top hct.lt_top hC, ?_⟩
  filter_upwards [h0, eventually_ge_atTop 4] with j h1 h2
  unfold coneField
  refine (lintegral_map_le _ (S08K.cone_meas γ W)).trans ?_
  unfold fieldSample
  refine (lintegral_prod_le _).trans ?_
  have e1 : ∀ᵐ b ∂twoSided, ∫⁻ Y, Zs γ ρ f j (radField γ (firstHit 1 (coneDrift γ W) b) Y) ^ 2 ∂gaussField ⊤ latC ≤ c ^ 2 * C := by
    filter_upwards [S03S2.good_ae] with b hb
    refine le_trans (lintegral_mono fun Y => ?_) ((lintegral_const_mul' (c ^ 2) (fun Y => Zs γ ρ f j Y ^ 2) hct).le.trans
      (mul_le_mul' le_rfl h1))
    have h5 := Zs_shift hγ.1 hρK f (S08K.coneRad_loc (γ := γ) hb W ⊤).1 (c := 3 * Q γ)
      (fun w w1 w2 => (coneRad_win hγ W b w1 w2).1) h2 Y
    calc Zs γ ρ f j (radField γ (firstHit 1 (coneDrift γ W) b) Y) ^ 2
        ≤ (c * Zs γ ρ f j Y) ^ 2 := pow_le_pow_left' h5 2
      _ = _ := mul_pow _ _ _
  refine (lintegral_mono_ae e1).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

end MoT.N23.RayMom
