import MoT.Num.N23_FarB4_stop

/-! # The mean of `F` at a stopping time

From the inequality `FlowStep` between two stopping times: stop also at the exit from `{Im > c, |·| < R}` and at a fixed time `T`, let
`c → 0`, `R → ∞`, then `T → ∞`, and use Fatou's lemma twice. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.N23.FarB4

open QuantumZipper QuantumZipper.FrozenMart

/-- Fatou's lemma for a sequence which is almost surely constant from some index on. -/
theorem lintegral_le_of_eventually {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞}
    {M : ℝ≥0∞} (hX : ∀ᶠ n in atTop, AEMeasurable (X n) P ∧ ∫⁻ ω, X n ω ∂P ≤ M)
    (hY : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, X n ω = Y ω) : AEMeasurable Y P ∧ ∫⁻ ω, Y ω ∂P ≤ M := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hX
  have hm : ∀ n, AEMeasurable (X (n + N)) P := fun n => (hN _ (Nat.le_add_left N n)).1
  have ht : ∀ᵐ ω ∂P, Tendsto (fun n => X (n + N) ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [hY] with ω hω
    exact tendsto_const_nhds.congr' (((tendsto_add_atTop_nat N).eventually hω).mono fun _ e => e.symm)
  refine ⟨aemeasurable_of_tendsto_metrizable_ae atTop hm ht, ?_⟩
  calc ∫⁻ ω, Y ω ∂P = ∫⁻ ω, liminf (fun n => X (n + N) ω) atTop ∂P :=
        lintegral_congr_ae (ht.mono fun ω h => h.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ ω, X (n + N) ω ∂P) atTop := lintegral_liminf_le' hm
    _ ≤ M := liminf_le_of_frequently_le' (Frequently.of_forall fun n => (hN _ (Nat.le_add_left N n)).2)

/-- The state at time `0`. -/
theorem farState_zero {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    farState W z w 0 = ((z, Real.log z.im), (w, Real.log w.im)) := by
  have key : ∀ q : ℂ, 0 < q.im → fwdMap W 0 q = q ∧ FwdClock.fwdLogCR W 0 q = Real.log q.im := by
    intro q hq
    have hm : ∀ t ∈ Icc (0 : ℝ) 0, q.im / 2 ≤ (tamedZ W (q.im / 2) q t).im := by
      intro t ht
      rw [le_antisymm ht.2 ht.1, im_tamedZ_zero hW (half_pos hq)]
      linarith
    obtain ⟨⟨u, hu⟩, -⟩ := fwdMap_eq_tamedZ hW (half_pos hq) le_rfl hq hm
    have h := ((FwdClock.isForwardSol_fwdMap hW hq hu).2 0 ⟨le_rfl, le_rfl⟩).2
    have h0 : fwdMap W 0 q = q := by simpa [hW0] using h
    refine ⟨h0, ?_⟩
    rw [FwdClock.fwdLogCR, h0]
    simp [logDerivFwd]
  rw [farState, (key z hz).1, (key z hz).2, (key w hw).1, (key w hw).2]

variable {κ η : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- **The mean of `F` at a finite stopping time** is at most its value at the start. -/
theorem farF_le_of (h : FarRange κ η) {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hS : Thm18Asm.LWFar.SMSetup P B 𝓕) {z w : ℂ} (hz : 0 < z.im)
    (hw : 0 < w.im) (hzw : z ≠ w) (hone : ∀ z w : ℂ, 0 < z.im → 0 < w.im → 1 ≤ farH κ η z w)
    (hflow : FlowStep κ P B 𝓕 (farF κ η) z w) {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0))) :
    ∫⁻ ω, ENNReal.ofReal (farF κ η (farState (drive κ B ω) z w (σ ω))) ∂P ≤
      ENNReal.ofReal (farF κ η ((z, Real.log z.im), (w, Real.log w.im))) := by
  have hκ : κ ∈ Ioo (0 : ℝ) 4 := ⟨h.1, h.2.1⟩
  have hBad := adapted_of_setup hS
  have hcm : ∀ y : ℝ, 0 < y → ∀ᶠ m : ℕ in atTop, 1 / ((m : ℝ) + 1) ≤ y := fun y hy =>
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hy)).mono fun m hm => hm.le
  have hRm : ∀ y : ℝ, ∀ᶠ m : ℕ in atTop, y ≤ (m : ℝ) := fun y =>
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop y)
  -- a fixed final time
  have hT : ∀ T : ℝ≥0, AEMeasurable (fun ω => ENNReal.ofReal (farF κ η (farState (drive κ B ω) z w (min (σ ω) T : ℝ≥0)))) P ∧
      ∫⁻ ω, ENNReal.ofReal (farF κ η (farState (drive κ B ω) z w (min (σ ω) T : ℝ≥0))) ∂P ≤
        ENNReal.ofReal (farF κ η ((z, Real.log z.im), (w, Real.log w.im))) := by
    intro T
    refine lintegral_le_of_eventually (X := fun (m : ℕ) ω => ENNReal.ofReal (farF κ η (farState (drive κ B ω) z w
      (min (σ ω) (min (exitT κ (1 / ((m : ℝ) + 1)) m T B z ω) (exitT κ (1 / ((m : ℝ) + 1)) m T B w ω)) : ℝ≥0)))) ?_ ?_
    · filter_upwards [hcm _ hz, hcm _ hw, hRm ‖z‖, hRm ‖w‖] with m h1 h2 h3 h4
      have hc : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      set c : ℝ := 1 / ((m : ℝ) + 1)
      have hz' := isStoppingTime_exitT (P := P) (κ := κ) (R := m) (T := T) hS.cont hBad hc z
      have hw' := isStoppingTime_exitT (P := P) (κ := κ) (R := m) (T := T) hS.cont hBad hc w
      obtain ⟨hρ, -⟩ := exists_min_stop hz' hw' (A := ∅) (@MeasurableSet.empty _ hz'.measurableSpace)
      obtain ⟨hσρ, -⟩ := exists_min_stop hσ hρ (A := ∅) (@MeasurableSet.empty _ hσ.measurableSpace)
      have h0 : IsStoppingTime 𝓕 (fun _ : Ω => ((0 : ℝ≥0) : WithTop ℝ≥0)) := isStoppingTime_const _ _
      have hd : 0 < fzSep c T z w := mul_pos (norm_pos_iff.2 (sub_ne_zero.2 hzw)) (Real.exp_pos _)
      have hK : ∀ (ω : Ω) (t : ℝ≥0), t ≤ min (σ ω) (min (exitT κ c m T B z ω) (exitT κ c m T B w ω)) →
          farState (drive κ B ω) z w t ∈ farK c (fzSep c T z w) (farL c m T z w) := fun ω t ht =>
        state_mem_farK hS hc h1 h2 h3 h4 (ht.trans ((min_le_right _ _).trans (min_le_left _ _)))
          (ht.trans ((min_le_right _ _).trans (min_le_right _ _)))
      obtain ⟨-, i2, i3⟩ := hflow _ (isCompact_farK c (fzSep c T z w) (farL c m T z w)) (farK_subset hc hd) (fun _ => 0) _
        h0 hσρ T (fun ω => zero_le) (fun ω => (min_le_right _ _).trans ((min_le_left _ _).trans (hittingBtwn_le ω))) univ
        (@MeasurableSet.univ _ h0.measurableSpace) (fun ω _ t _ ht => hK ω t ht)
      rw [integrableOn_univ] at i2
      have hzero : ∀ ω, farState (drive κ B ω) z w ((0 : ℝ≥0) : ℝ) = ((z, Real.log z.im), (w, Real.log w.im)) := fun ω => by
        rw [NNReal.coe_zero]
        exact farState_zero (continuous_drive_path hS.cont ω) (by simp [drive, hS.zero ω]) hz hw
      rw [Measure.restrict_univ] at i3
      simp only [hzero, integral_const, probReal_univ, one_smul] at i3
      refine ⟨i2.aemeasurable.ennreal_ofReal, ?_⟩
      rw [← ofReal_integral_eq_lintegral_ofReal i2 (Eventually.of_forall fun ω => farF_nonneg hone
        (hc.trans_le (hK ω _ le_rfl).1) (hc.trans_le (hK ω _ le_rfl).2.1))]
      exact ENNReal.ofReal_le_ofReal i3
    · filter_upwards [ae_notMem hκ hS.brownian hz, ae_notMem hκ hS.brownian hw] with ω hnz hnw
      filter_upwards [eventually_exitT_eq hS.cont hz ω (hnz T), eventually_exitT_eq hS.cont hw ω (hnw T)] with m e1 e2
      simp only [e1, e2, min_self]
  refine (lintegral_le_of_eventually (X := fun (n : ℕ) ω => ENNReal.ofReal (farF κ η (farState (drive κ B ω) z w
    (min (σ ω) (n : ℝ≥0) : ℝ≥0)))) (Eventually.of_forall fun n => hT n) (Eventually.of_forall fun ω => ?_)).2
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (σ ω))] with n hn
  simp only [min_eq_left hn]

end MoT.N23.FarB4
