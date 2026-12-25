import MoT.Num.N30_PointSum
import MoT.Num.N30_OnePointTime
import MoT.Num.N30_FieldBall

/-!
# The mean of the sum over the balls

`Ev`: the necessary event for a ball to be used, for the trace until time one; `prob_Ev`: its probability. `mean_Xs`: the sum over all balls of the truncated areas,
on these events, has a mean of at most `M λ^{-q}` for the threshold `λ ≤ 1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.N30

open MoT.S29N0 MoT.S03A5

/-- The lattice point `i` is used by the chord with the driver `v`. -/
def Ev (c₁ : ℝ) (i : ℤ × ℤ × ℤ) : Set HalfPath := {v | 63 * rn i.1 ≤ (pt i).im ∧
  ((c₁ * (pt i).im < 200 * rn i.1 ∧ ∃ s : ℝ≥0, s ≤ 1 ∧ ‖pt i‖ < 2 * ‖(ofW v).η s‖) ∨
    (200 * rn i.1 ≤ c₁ * (pt i).im ∧ ∃ s : ℝ≥0, s ≤ 1 ∧ dist (pt i) ((ofW v).η s) < 129 * rn i.1))}

theorem meas_visit {O : Set ℂ} (hO : IsOpen O) : MeasurableSet {v : HalfPath | ∃ s : ℝ≥0, s ≤ 1 ∧ (ofW v).η s ∈ O} := by
  have e : {v : HalfPath | ∃ s : ℝ≥0, s ≤ 1 ∧ (ofW v).η s ∈ O} =
      ⋃ n, {v : HalfPath | (ofW v).η (min (TopologicalSpace.denseSeq ℝ≥0 n) 1) ∈ O} := by
    ext v
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨s, hs, h⟩
      have ho : IsOpen {s : ℝ≥0 | (ofW v).η (min s 1) ∈ O} := hO.preimage ((eta_continuous v).comp (continuous_id.min continuous_const))
      obtain ⟨_, h1, n, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty _ ho
        ⟨s, show (ofW v).η (min s 1) ∈ O by rwa [min_eq_left hs]⟩
      exact ⟨n, h1⟩
    · rintro ⟨n, hn⟩; exact ⟨_, min_le_right _ _, hn⟩
  rw [e]
  exact MeasurableSet.iUnion fun n => ((measurable_pi_apply _).comp measurable_ofW_eta) hO.measurableSet

theorem meas_Ev (c₁ : ℝ) (i : ℤ × ℤ × ℤ) : MeasurableSet (Ev c₁ i) := by
  have h1 := meas_visit (O := {u : ℂ | ‖pt i‖ < 2 * ‖u‖}) (isOpen_lt continuous_const (continuous_const.mul continuous_norm))
  have h2 := meas_visit (O := {u : ℂ | dist (pt i) u < 129 * rn i.1}) (isOpen_lt (continuous_const.dist continuous_id) continuous_const)
  exact (MeasurableSet.const _).inter (((MeasurableSet.const _).inter h1).union ((MeasurableSet.const _).inter h2))

variable {γ : ℝ} {ρ : ℂ → ℝ}

theorem ctr_eq (hγ : Zip.Range γ) : 4 < Zip.ctr γ ∧ Zip.ctr γ < 8 ∧ 1 - Zip.ctr γ / 8 = 1 - 2 / γ ^ 2 ∧ 8 / Zip.ctr γ - 1 = γ ^ 2 / 2 - 1 := by
  obtain ⟨h0, h2, h3, h4⟩ := rng hγ
  have hg : 0 < γ ^ 2 := by linarith
  have e : Zip.ctr γ = 16 / γ ^ 2 := rfl
  rw [e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hg]; linarith
  · rw [div_lt_iff₀ hg]; linarith
  · field_simp; ring
  · field_simp; ring

/-- The two conditions at the point `i` give those at the points nearby. -/
theorem near_facts {i : ℤ × ℤ × ℤ} {w : ℂ} (hw : w ∈ Metric.ball (pt i) (rn i.1 / 2)) : |w.im - (pt i).im| < rn i.1 / 2 ∧ ‖w‖ < ‖pt i‖ + rn i.1 / 2 := by
  have h := mem_ball_iff_norm.1 hw
  refine ⟨?_, by linarith [norm_sub_norm_le w (pt i)]⟩
  rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans_lt h

theorem prob_Ev (hγ : Zip.Range γ) : ∃ c₁ C₁ δ₁ C₂ δ₂ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ 0 ≤ C₁ ∧ 0 < δ₁ ∧ 0 ≤ C₂ ∧ 0 < δ₂ ∧ ∀ i : ℤ × ℤ × ℤ, 63 * rn i.1 ≤ (pt i).im →
    ∀ w ∈ Metric.ball (pt i) (rn i.1 / 2), PK (Zip.ctr γ) (Ev c₁ i) ≤ pw (γ ^ 2) c₁ C₁ δ₁ C₂ δ₂ i.1 w := by
  obtain ⟨h4, h8, e1, e2⟩ := ctr_eq hγ
  obtain ⟨C₁, c₁, δ₁, hC1, hc0, hc1, hδ1, H1⟩ := one_pt h4 h8
  obtain ⟨C₂, δ₂, hC2, hδ2, H2⟩ := far_pt h4
  refine ⟨c₁, C₁, δ₁, C₂, δ₂, hc0, hc1, hC1, hδ1, hC2, hδ2, fun i hi w hw => ?_⟩
  have hr := rn_pos i.1
  obtain ⟨n1, n2⟩ := near_facts hw
  have n1 := abs_lt.1 n1
  have hwim : 0 < w.im := by linarith
  have hzR := (le_abs_self _).trans (Complex.abs_im_le_norm (pt i))
  have c1 : c₁ * w.im ≤ c₁ * (pt i).im + rn i.1 / 2 := by nlinarith
  have c2 : c₁ * (pt i).im - rn i.1 / 2 ≤ c₁ * w.im := by nlinarith
  unfold pw
  by_cases h : c₁ * (pt i).im < 200 * rn i.1
  · rw [ite_eq_left (show c₁ * w.im < 201 * rn i.1 by linarith)]
    refine le_trans ?_ le_self_add
    refine (measure_mono ?_).trans (H2 (‖w‖ / 3) (by positivity))
    rintro v ⟨-, ⟨-, s, hs, h5⟩ | ⟨h5, -⟩⟩
    · exact ⟨s, hs, by linarith⟩
    · exact absurd h (not_lt.2 h5)
  · have h := not_lt.1 h
    rw [ite_eq_left (show 130 * rn i.1 ≤ c₁ * w.im by linarith)]
    refine le_trans ?_ le_add_self
    have h5 := H1 w hwim (130 * rn i.1) (by positivity) (by linarith)
    rw [e1, e2] at h5
    refine (measure_mono ?_).trans h5
    rintro v ⟨-, ⟨h6, -⟩ | ⟨-, s, hs, h6⟩⟩
    · exact absurd h6 (not_lt.2 h)
    · refine ⟨s, hs, ?_⟩
      have h7 := dist_triangle w (pt i) ((ofW v).η s)
      have h8 := Metric.mem_ball.1 hw
      linarith

/-- The mean of the area term. -/
theorem area_term (hγ : Zip.Range γ) (hρ : IsSigma ρ) : ∃ (c : ℝ≥0) (C : ℝ), ∀ i : ℤ × ℤ × ℤ, 63 * rn i.1 ≤ (pt i).im →
    ∀ w ∈ Metric.ball (pt i) (rn i.1 / 2), ∀ τ : ℝ, ∫⁻ h, min 1 (ex τ * qArea γ h (Metric.ball (pt i) (rn i.1))) ∂lawH γ ρ ≤
      2 * (kc c)⁻¹ * Gam (τ + C + γ ^ 2 / 2 * Real.log ‖w‖ + (2 + γ ^ 2 / 2) * ell i.1) (γ ^ 2 * (-Real.log w.im + 4 * Real.posLog ‖w‖ - ell i.1)).toNNReal := by
  obtain ⟨h0, h2, h3, h4⟩ := rng hγ
  obtain ⟨c, C, H⟩ := gmc_H ⟨h0, h2⟩ hρ
  refine ⟨c, C, fun i hi w hw τ => ?_⟩
  have hr := rn_pos i.1
  obtain ⟨n1, n2⟩ := near_facts hw
  have n1 := abs_lt.1 n1
  have hwim : 0 < w.im := by linarith
  have hR := (le_abs_self _).trans (Complex.abs_im_le_norm w)
  have hsub : Metric.ball (pt i) (rn i.1) ⊆ Metric.ball w (2 * rn i.1) := fun v hv => by
    have a1 := Metric.mem_ball.1 hv
    have a2 := Metric.mem_ball'.1 hw
    exact Metric.mem_ball.2 (by linarith [dist_triangle v (pt i) w])
  have hV : 0 ≤ γ ^ 2 * (-Real.log w.im + 4 * Real.posLog ‖w‖ - ell i.1) := by
    have a1 : ell i.1 ≤ Real.log w.im := by rw [ell_eq]; exact Real.log_le_log (by positivity) (by linarith)
    have a2 : Real.log w.im ≤ Real.posLog ‖w‖ := (Real.log_le_log hwim hR).trans (by rw [Real.posLog_def]; exact le_max_right _ _)
    have a3 : 0 ≤ Real.posLog ‖w‖ := Real.posLog_nonneg
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have k1 := H w hwim (2 * rn i.1) (by positivity) (by linarith) _ (by rw [Real.coe_toNNReal _ hV, ell_eq]; ring) τ
  rw [← ell_eq] at k1
  have k2 := (ENNReal.mul_le_iff_le_inv (kc_pos c) (kc_top c)).1 k1
  calc _ ≤ ∫⁻ h, 2 * G (ex τ * qArea γ h (Metric.ball w (2 * rn i.1))) ∂lawH γ ρ := lintegral_mono fun h =>
        (min_le_G _).trans (mul_le_mul' le_rfl (G_mono (mul_le_mul' le_rfl (measure_mono hsub))))
    _ = 2 * ∫⁻ h, G (ex τ * qArea γ h (Metric.ball w (2 * rn i.1))) ∂lawH γ ρ := lintegral_const_mul' _ _ (by simp)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl k2

/-- The sum over the lattice points. -/
def Xs (γ c₁ τ : ℝ) (q : HField × HalfPath) : ℝ≥0∞ :=
  ∑' i, (Ev c₁ i).indicator (fun _ => min 1 (ex τ * qArea γ q.1 (Metric.ball (pt i) (rn i.1)))) q.2

theorem meas_cut_area (γ τ : ℝ) (i : ℤ × ℤ × ℤ) : Measurable fun h : HField => min 1 (ex τ * qArea γ h (Metric.ball (pt i) (rn i.1))) :=
  measurable_const.min (((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp (((S03A2M.choice_borel γ).1 hWin).1)).const_mul _)

theorem meas_ind (γ c₁ τ : ℝ) (i : ℤ × ℤ × ℤ) :
    Measurable fun q : HField × HalfPath => (Ev c₁ i).indicator (fun _ => min 1 (ex τ * qArea γ q.1 (Metric.ball (pt i) (rn i.1)))) q.2 := by
  have e : (fun q : HField × HalfPath => (Ev c₁ i).indicator (fun _ => min 1 (ex τ * qArea γ q.1 (Metric.ball (pt i) (rn i.1)))) q.2) =
      (Prod.snd ⁻¹' Ev c₁ i).indicator fun q => min 1 (ex τ * qArea γ q.1 (Metric.ball (pt i) (rn i.1))) := rfl
  rw [e]
  exact ((meas_cut_area γ τ i).comp measurable_fst).indicator (measurable_snd (meas_Ev c₁ i))

theorem meas_Xs (γ c₁ τ : ℝ) : Measurable (Xs γ c₁ τ) := Measurable.tsum fun i => meas_ind γ c₁ τ i

/-- The volume of the small balls. -/
theorem vol_ball (n : ℤ) (z : ℂ) : 1 ≤ 8 * ex (-2 * ell n) * volume (Metric.ball z (rn n / 2)) := by
  have hr := rn_pos n
  have e1 : ex (-2 * ell n) = ENNReal.ofReal ((2 * rn n) ^ 2)⁻¹ := by
    unfold ex
    rw [show -2 * ell n = -(ell n + ell n) by ring, Real.exp_neg, Real.exp_add, exp_ell, sq]
  rw [Complex.volume_ball, e1, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_pow (by positivity), show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by simp,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have e2 : 8 * ((2 * rn n) ^ 2)⁻¹ * ((rn n / 2) ^ 2 * π) = π / 2 := by field_simp; norm_num
  rw [e2]; linarith [Real.pi_gt_three]

/-- **The mean of the sum.** -/
theorem mean_Xs (hγ : Zip.Range γ) (hρ : IsSigma ρ) : ∃ (c₁ : ℝ) (M : ℝ≥0∞), 0 < c₁ ∧ c₁ ≤ 1 ∧ M ≠ ⊤ ∧ ∀ τ : ℝ, 0 ≤ τ →
    ∫⁻ q, Xs γ c₁ τ q ∂(lawH γ ρ).prod (PK (Zip.ctr γ)) ≤ ex (qN γ * τ) * M := by
  obtain ⟨h0, h2, h3, h4⟩ := rng hγ
  obtain ⟨c₁, C₁, δ₁, C₂, δ₂, hc0, hc1, hC1, hδ1, hC2, hδ2, HP⟩ := prob_Ev hγ
  obtain ⟨c, C, HA⟩ := area_term hγ hρ
  obtain ⟨J, hJ, HJ⟩ := pt_sum h3 h4 hc0 hc1 hC1 hδ1 hC2 hδ2 C
  have hq : qN γ = 2 / γ ^ 2 := by unfold qN Zip.pIdx; field_simp; norm_num
  have hkc : (kc c)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (kc_pos c)
  have pH := lawH_prob γ ρ
  refine ⟨c₁, 16 * (kc c)⁻¹ * ∫⁻ w in {w : ℂ | 0 < w.im}, J w, hc0, hc1, ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hkc) hJ.ne, fun τ hτ => ?_⟩
  set S : Set ℂ := {w : ℂ | 0 < w.im} with hS
  set F : ℤ → ℂ → ℝ≥0∞ := fun n w => 16 * (kc c)⁻¹ * term (γ ^ 2) c₁ C₁ δ₁ C₂ δ₂ C τ n w with hF
  -- one lattice point
  have one : ∀ i : ℤ × ℤ × ℤ, ∫⁻ q, (Ev c₁ i).indicator (fun _ => min 1 (ex τ * qArea γ q.1 (Metric.ball (pt i) (rn i.1)))) q.2 ∂(lawH γ ρ).prod (PK (Zip.ctr γ)) ≤
      ∫⁻ w in Metric.ball (pt i) (rn i.1 / 2) ∩ S, F i.1 w := by
    intro i
    have hr := rn_pos i.1
    set a := ∫⁻ h, min 1 (ex τ * qArea γ h (Metric.ball (pt i) (rn i.1))) ∂lawH γ ρ with ha
    have e1 : ∫⁻ q, (Ev c₁ i).indicator (fun _ => min 1 (ex τ * qArea γ q.1 (Metric.ball (pt i) (rn i.1)))) q.2 ∂(lawH γ ρ).prod (PK (Zip.ctr γ)) =
        a * PK (Zip.ctr γ) (Ev c₁ i) := by
      have e2 : ∀ q : HField × HalfPath, (Ev c₁ i).indicator (fun _ => min 1 (ex τ * qArea γ q.1 (Metric.ball (pt i) (rn i.1)))) q.2 =
          min 1 (ex τ * qArea γ q.1 (Metric.ball (pt i) (rn i.1))) * (Ev c₁ i).indicator 1 q.2 := fun q => by
        by_cases h : q.2 ∈ Ev c₁ i
        · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, mul_one]
        · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
      simp only [e2]
      rw [lintegral_prod_mul (meas_cut_area γ τ i).aemeasurable (measurable_one.indicator (meas_Ev c₁ i)).aemeasurable, lintegral_indicator_one (meas_Ev c₁ i)]
    rw [e1]
    by_cases hi : 63 * rn i.1 ≤ (pt i).im
    swap
    · have : Ev c₁ i = ∅ := eq_empty_of_forall_notMem fun v hv => hi hv.1
      rw [this, measure_empty, mul_zero]; exact zero_le
    have hbS : Metric.ball (pt i) (rn i.1 / 2) ∩ S = Metric.ball (pt i) (rn i.1 / 2) := inter_eq_left.2 fun w hw => by
      have := abs_lt.1 (near_facts hw).1
      show 0 < w.im
      linarith
    rw [hbS]
    have hpt : ∀ w ∈ Metric.ball (pt i) (rn i.1 / 2), 8 * ex (-2 * ell i.1) * (a * PK (Zip.ctr γ) (Ev c₁ i)) ≤ F i.1 w := by
      intro w hw
      have hw1 := abs_lt.1 (near_facts hw).1
      rw [hF]
      simp only [term]
      rw [ite_eq_left (show 62 * rn i.1 ≤ w.im by linarith)]
      refine (mul_le_mul' le_rfl (mul_le_mul' (HA i hi w hw τ) (HP i hi w hw))).trans_eq ?_
      rw [show (16 : ℝ≥0∞) = 8 * 2 by norm_num]
      ring
    calc a * PK (Zip.ctr γ) (Ev c₁ i) ≤ (8 * ex (-2 * ell i.1) * volume (Metric.ball (pt i) (rn i.1 / 2))) * (a * PK (Zip.ctr γ) (Ev c₁ i)) :=
          le_mul_of_one_le_left zero_le (vol_ball i.1 (pt i))
      _ = ∫⁻ _ in Metric.ball (pt i) (rn i.1 / 2), 8 * ex (-2 * ell i.1) * (a * PK (Zip.ctr γ) (Ev c₁ i)) := by rw [setLIntegral_const]; ring
      _ ≤ _ := setLIntegral_mono' Metric.isOpen_ball.measurableSet hpt
  have hSm : MeasurableSet S := measurableSet_lt measurable_const Complex.measurable_im
  calc ∫⁻ q, Xs γ c₁ τ q ∂(lawH γ ρ).prod (PK (Zip.ctr γ)) = _ := lintegral_tsum fun i => (meas_ind γ c₁ τ i).aemeasurable
    _ ≤ ∑' i : ℤ × ℤ × ℤ, ∫⁻ w in Metric.ball (pt i) (rn i.1 / 2) ∩ S, F i.1 w := ENNReal.tsum_le_tsum one
    _ = ∑' n : ℤ, ∑' k : ℤ × ℤ, ∫⁻ w in Metric.ball (pt (n, k)) (rn n / 2) ∩ S, F n w := ENNReal.tsum_prod' (f := fun i : ℤ × ℤ × ℤ => ∫⁻ w in Metric.ball (pt i) (rn i.1 / 2) ∩ S, F i.1 w)
    _ ≤ ∑' n : ℤ, ∫⁻ w in S, F n w := ENNReal.tsum_le_tsum fun n => by
        rw [← lintegral_iUnion (fun k => Metric.isOpen_ball.measurableSet.inter hSm) fun k l hkl => (pt_disj n hkl).mono inter_subset_left inter_subset_left]
        exact lintegral_mono_set (iUnion_subset fun k => inter_subset_right)
    _ ≤ ∫⁻ w in S, ∑' n, F n w := sum_int_le _ _
    _ ≤ ∫⁻ w in S, 16 * (kc c)⁻¹ * (ex (qN γ * τ) * J w) := setLIntegral_mono' hSm fun w hw => by
        rw [hF]
        simp only
        rw [ENNReal.tsum_mul_left, hq]
        exact mul_le_mul' le_rfl (HJ τ hτ w hw)
    _ = _ := by
        have e3 : ∀ w, 16 * (kc c)⁻¹ * (ex (qN γ * τ) * J w) = (ex (qN γ * τ) * (16 * (kc c)⁻¹)) * J w := fun w => by ring
        simp only [e3]
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ex_ne_top _) (ENNReal.mul_ne_top (by simp) hkc)), mul_assoc]

end MoT.N30
