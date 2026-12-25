import MoT.Num.N23_FarB1
import MoT.Num.N23_FarB2
import MoT.Num.N23_FarB3
import MoT.Num.N23_FarB4
import QuantumZipper.Proofs.Zipper.FieldLawlerMeas
import QuantumZipper.Proofs.Zipper.B5VHccZero
import QuantumZipper.Proofs.RS.TransienceCanon

/-! # The two-point bound of the chord with a small loss

For `κ ∈ (0,4)`, `λ = 1 - κ/8` and `0 < η < λ`, `η ≤ (4 - κ)/2`: the probability that the curve comes within `e` of `z` and within
`e'` of `w` is at most `C (e e' / (L_z L_w))^{λ-η} (1 + (min(L_z, L_w) / |z - w|)^λ)`, where `L_z`, `L_w` are half the conformal
radii. The two radii may differ and are not restricted, the domain is any simply connected one, and the bound also holds for the rest
of the curve after a stopping time, with the radii of that time. The constant depends on `κ` and `η` only.

`far_dist` is proved here from `far_logCR`, `pairRho_flow_ge`, `hits_reach`, `infDist_reach` (`N23_FarB4`) and `one_le_farP`,
`farH_le` (`N23_FarB2`). In turn `far_logCR` rests on `flow_le` (`N23_FarB3`) for the function `farF`, that is on `farF_contDiffOn`,
`gen_farF_nonpos` and `one_le_farH` (`N23_FarB2`), and these on `N23_FarB1`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal

namespace MoT.N23

open QuantumZipper QuantumZipper.FrozenMart

/-- The bound for the radii `L`, `L'`, the distances `e`, `e'` and `d = |z - w|`. -/
def farBound (κ η L L' e e' d : ℝ) : ℝ :=
  (e * e' / (L * L')) ^ (1 - κ / 8 - η) * (1 + (min L L' / d) ^ (1 - κ / 8))

theorem pairRho_comm (z w : ℂ) : pairRho z w = pairRho w z := by
  unfold pairRho
  rw [norm_sub_rev z w]
  congr 1
  rw [← Complex.norm_conj, map_sub, Complex.conj_conj, norm_sub_rev]

/-- The constant of the final bound. -/
def farC (κ η : ℝ) : ℝ := 9216 * ((1 + farC1 κ + farC2 κ η) ^ 2 + 2 * farM κ η)

theorem farM_pos {κ η : ℝ} (h : FarRange κ η) : 0 < farM κ η := by
  obtain ⟨h0, h4, hη, _, _⟩ := id h
  have hp := one_le_farP h
  have h1 : 0 < farC1 κ := div_pos (by norm_num) (by linarith)
  have h2 : 0 < farC2 κ η := by unfold farC2; positivity
  have h3 : 0 < farN κ η := by unfold farN; positivity
  unfold farM; positivity

theorem farC_pos {κ η : ℝ} (h : FarRange κ η) : 0 < farC κ η := by
  have := farM_pos h
  unfold farC; positivity

/-- The arithmetic: from a lower bound of `ρ` by both radii to `farBound`. -/
theorem far_arith {κ η : ℝ} (h : FarRange κ η) {Z W : ℂ} (hZ : 0 < Z.im) (hW : 0 < W.im) (hZW : Z ≠ W) {L L' N N' d e e' : ℝ}
    (hL : 0 < L) (hL' : 0 < L') (hN : 0 < N) (hN' : 0 < N') (hd : 0 < d) (he : 0 < e) (he' : 0 < e')
    (h1 : min (1 / 2) (d / (8 * L)) ≤ pairRho Z W) (h2 : min (1 / 2) (d / (8 * L')) ≤ pairRho Z W) :
    ((96 * e * N) * (96 * e' * N')) ^ (1 - κ / 8 - η) *
        (Real.exp (-(1 - κ / 8 - η) * (Real.log (L * N) + Real.log (L' * N'))) * farH κ η Z W) ≤
      farC κ η * farBound κ η L L' e e' d := by
  obtain ⟨h0, h4, hη, hηl, _⟩ := id h
  set μ := 1 - κ / 8 - η with hμ
  set l := 1 - κ / 8 with hl
  have hμ0 : 0 < μ := by linarith
  have hμ1 : μ ≤ 1 := by linarith
  have hl0 : 0 < l := by linarith
  have hl1 : l ≤ 1 := by linarith
  have hM := farM_pos h
  set m := min L L' with hm
  have hm0 : 0 < m := lt_min hL hL'
  have h3 : min (1 / 2) (d / (8 * m)) ≤ pairRho Z W := by
    rcases min_choice L L' with e1 | e1 <;> rw [hm, e1] <;> assumption
  have hX : 0 ≤ (m / d) ^ l := by positivity
  have h5 : (4 * pairRho Z W) ^ (-l) ≤ 1 + 2 * (m / d) ^ l := by
    have hq : 0 < min (1 / 2 : ℝ) (d / (8 * m)) := lt_min (by norm_num) (by positivity)
    refine (Real.rpow_le_rpow_of_nonpos (by positivity)
      (mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 4)) (by linarith)).trans ?_
    rcases min_choice (1 / 2 : ℝ) (d / (8 * m)) with e1 | e1 <;> rw [e1]
    · have : (4 * (1 / 2 : ℝ)) ^ (-l) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
      linarith
    · have e2 : 4 * (d / (8 * m)) = (2 * (m / d))⁻¹ := by field_simp; ring
      rw [e2, Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv, Real.mul_rpow (by norm_num) (by positivity)]
      have : (2 : ℝ) ^ l ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hl1
      nlinarith
  have h6 : farH κ η Z W ≤ ((1 + farC1 κ + farC2 κ η) ^ 2 + 2 * farM κ η) * (1 + (m / d) ^ l) := by
    refine (farH_le h hZ hW hZW).trans ?_
    have := mul_le_mul_of_nonneg_left h5 hM.le
    nlinarith [mul_nonneg (sq_nonneg (1 + farC1 κ + farC2 κ η)) hX]
  have h7 : ((96 * e * N) * (96 * e' * N')) ^ μ * Real.exp (-μ * (Real.log (L * N) + Real.log (L' * N'))) =
      9216 ^ μ * (e * e' / (L * L')) ^ μ := by
    rw [← Real.log_mul (by positivity) (by positivity), mul_comm (-μ), ← Real.rpow_def_of_pos (by positivity),
      Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have h8 : (9216 : ℝ) ^ μ ≤ 9216 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 9216) hμ1
  have h9 : 0 ≤ (e * e' / (L * L')) ^ μ := by positivity
  rw [← mul_assoc, h7]
  calc 9216 ^ μ * (e * e' / (L * L')) ^ μ * farH κ η Z W
      ≤ 9216 * (e * e' / (L * L')) ^ μ * (((1 + farC1 κ + farC2 κ η) ^ 2 + 2 * farM κ η) * (1 + (m / d) ^ l)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right h8 h9) h6 ?_ (by positivity)
        exact zero_le_one.trans (one_le_farH h hZ hW)
    _ = farC κ η * farBound κ η L L' e e' d := by unfold farC farBound; ring

/-- The common part of the proofs: an event on which both radii get small. -/
theorem far_core {κ η : ℝ} (h : FarRange κ η) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hS : Thm18Asm.LWFar.SMSetup P B 𝓕)
    {D : Set ℂ} {f : ℂ → ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hfb : BijOn f D {u | 0 < u.im})
    {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D) (hzw : z ≠ w) {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)))
    {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) {e e' : ℝ} (he : 0 < e) (he' : 0 < e') {E : Set Ω}
    (hE : ∀ᵐ ω ∂P, ω ∈ E → ∃ t : ℝ, σ ω ≤ t ∧ f z ∉ fwdHull (drive κ B ω) t ∧ f w ∉ fwdHull (drive κ B ω) t ∧
        slitRad f (drive κ B ω) z t ≤ 96 * e ∧ slitRad f (drive κ B ω) w t ≤ 96 * e') :
    P (A ∩ E) ≤ ∫⁻ ω in A, ENNReal.ofReal (farC κ η * farBound κ η (slitRad f (drive κ B ω) z (σ ω))
        (slitRad f (drive κ B ω) w (σ ω)) e e' ‖z - w‖) ∂P := by
  obtain ⟨h0, h4, _, _, _⟩ := id h
  have hfz : 0 < (f z).im := hfb.mapsTo hz
  have hfw : 0 < (f w).im := hfb.mapsTo hw
  have hne : f z ≠ f w := fun e1 => hzw (hfb.injOn hz hw e1)
  have hd : ∀ u ∈ D, 0 < ‖deriv f u‖ := fun u hu => norm_pos_iff.2 (CA.Koebe.deriv_ne_zero_of_injOn hD hf hfb.injOn hu)
  have hDz := hd z hz
  have hDw := hd w hw
  have hae : ∀ u : ℂ, 0 < u.im → ∀ᵐ ω ∂P, ∀ t : ℝ, u ∉ fwdHull (drive κ B ω) t := by
    intro u hu
    have : ∀ n : ℕ, ∀ᵐ ω ∂P, u ∉ fwdHull (drive κ B ω) n := fun n => by
      have := NonSwallow.prob_mem_fwdHull_eq_zero hS.brownian.toIsPreBrownianReal hS.meas hS.cont h0 h4.le hu n
      rw [ae_iff]; simpa using this
    filter_upwards [ae_all_iff.2 this] with ω hω t ht
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact hω n (fwdHull_mono.1 hn ht)
  have hmA : MeasurableSet A := hσ.measurableSpace_le _ hA
  calc P (A ∩ E) ≤ P (A ∩ {ω | ∃ t : ℝ, σ ω ≤ t ∧ f z ∉ fwdHull (drive κ B ω) t ∧ f w ∉ fwdHull (drive κ B ω) t ∧
          Real.exp (FwdClock.fwdLogCR (drive κ B ω) t (f z)) ≤ 96 * e * ‖deriv f z‖ ∧
          Real.exp (FwdClock.fwdLogCR (drive κ B ω) t (f w)) ≤ 96 * e' * ‖deriv f w‖}) := by
        refine measure_mono_ae ?_
        filter_upwards [hE] with ω hω hωE
        obtain ⟨t, h1, h2, h3, h5, h6⟩ := hω hωE.2
        exact ⟨hωE.1, t, h1, h2, h3, (div_le_iff₀ hDz).1 h5, (div_le_iff₀ hDw).1 h6⟩
    _ ≤ _ := far_logCR h hS hfz hfw hne hσ hA (by positivity) (by positivity)
    _ = ∫⁻ ω in A, ENNReal.ofReal ((96 * e * ‖deriv f z‖ * (96 * e' * ‖deriv f w‖)) ^ (1 - κ / 8 - η)) *
          ENNReal.ofReal (farF κ η (farState (drive κ B ω) (f z) (f w) (σ ω))) ∂P :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ _ := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [hae _ hfz, hae _ hfw] with ω h1 h2
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hU : Continuous (drive κ B ω) := continuous_drive_path hS.cont ω
        have hU0 : drive κ B ω 0 = 0 := by simp [drive, hS.zero ω]
        have ht : (0 : ℝ) ≤ σ ω := (σ ω).2
        have hZ : 0 < (fwdMap (drive κ B ω) (σ ω) (f z)).im := FwdHolo.mapsTo_fwdMap hU ht ⟨hfz, h1 _⟩
        have hW : 0 < (fwdMap (drive κ B ω) (σ ω) (f w)).im := FwdHolo.mapsTo_fwdMap hU ht ⟨hfw, h2 _⟩
        have r1 := pairRho_flow_ge hD hf hfb hU hU0 ht hz hw (h1 _) (h2 _)
        have r2 := pairRho_flow_ge hD hf hfb hU hU0 ht hw hz (h2 _) (h1 _)
        rw [pairRho_comm, norm_sub_rev] at r2
        have hr : 0 < pairRho (fwdMap (drive κ B ω) (σ ω) (f z)) (fwdMap (drive κ B ω) (σ ω) (f w)) := by
          refine lt_of_lt_of_le (lt_min (by norm_num) ?_) r1
          have := norm_pos_iff.2 (sub_ne_zero.2 hzw)
          unfold slitRad; positivity
        have hZW : fwdMap (drive κ B ω) (σ ω) (f z) ≠ fwdMap (drive κ B ω) (σ ω) (f w) := fun e1 => by
          rw [e1] at hr; simp [pairRho] at hr
        have key := far_arith h hZ hW hZW (L := slitRad f (drive κ B ω) z (σ ω)) (L' := slitRad f (drive κ B ω) w (σ ω))
          (by unfold slitRad; positivity) (by unfold slitRad; positivity) hDz hDw (norm_pos_iff.2 (sub_ne_zero.2 hzw)) he he' r1 r2
        simpa only [slitRad, div_mul_cancel₀ _ hDz.ne', div_mul_cancel₀ _ hDw.ne', Real.log_exp, farF, farState] using key

/-- **The two-point bound in any domain, after a stopping time.** `f` maps `D` conformally onto the upper half-plane; the curve in `D`
is the preimage of the chordal curve. -/
theorem far_dist {κ η : ℝ} (h : FarRange κ η) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ), Thm18Asm.LWFar.SMSetup P B 𝓕 →
    ∀ (D : Set ℂ) (f : ℂ → ℂ), IsOpen D → DifferentiableOn ℂ f D → BijOn f D {u | 0 < u.im} → ∀ z ∈ D, ∀ w ∈ D, z ≠ w →
    ∀ (σ : Ω → ℝ≥0) (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0))) (A : Set Ω), MeasurableSet[hσ.measurableSpace] A →
    ∀ e e' : ℝ, 0 < e → 0 < e' →
      P (A ∩ {ω | Hits D f (drive κ B ω) z e ∧ Hits D f (drive κ B ω) w e'}) ≤
        ∫⁻ ω in A, ENNReal.ofReal (C * farBound κ η (slitRad f (drive κ B ω) z (σ ω)) (slitRad f (drive κ B ω) w (σ ω))
          e e' ‖z - w‖) ∂P := by
  refine ⟨farC κ η, farC_pos h, ?_⟩
  intro Ω mΩ P _ B 𝓕 hS D f hD hf hfb z hz w hw hzw σ hσ A hA e e' he he'
  refine far_core h hS hD hf hfb hz hw hzw hσ hA he he' ?_
  filter_upwards [hits_reach ⟨h.1, h.2.1⟩ hS.brownian hD hf hfb hz hw] with ω hω hE
  exact hω _ e e' (σ ω).2 he he' hE.1 hE.2

/-- **The two-point bound in the upper half-plane, after a stopping time**, for the distances to the whole curve. Here `slitRad id` is
half the conformal radius in the complement of the hull. -/
theorem far_infDist {κ η : ℝ} (h : FarRange κ η) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ), Thm18Asm.LWFar.SMSetup P B 𝓕 →
    ∀ z w : ℂ, 0 < z.im → 0 < w.im → z ≠ w →
    ∀ (σ : Ω → ℝ≥0) (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0))) (A : Set Ω), MeasurableSet[hσ.measurableSpace] A →
    ∀ e e' : ℝ, 0 < e → 0 < e' →
      P (A ∩ {ω | infDist z (sleTrace κ B ω '' Ici 0) ≤ e ∧ infDist w (sleTrace κ B ω '' Ici 0) ≤ e'}) ≤
        ∫⁻ ω in A, ENNReal.ofReal (C * farBound κ η (slitRad id (drive κ B ω) z (σ ω)) (slitRad id (drive κ B ω) w (σ ω))
          e e' ‖z - w‖) ∂P := by
  refine ⟨farC κ η, farC_pos h, ?_⟩
  intro Ω mΩ P _ B 𝓕 hS z w hz hw hzw σ hσ A hA e e' he he'
  refine far_core h hS (isOpen_lt continuous_const Complex.continuous_im) differentiableOn_id (bijOn_id _) hz hw hzw hσ hA he he' ?_
  filter_upwards [infDist_reach ⟨h.1, h.2.1⟩ hS.brownian hz hw] with ω hω hE
  exact hω _ e e' (σ ω).2 he he' hE.1 hE.2

/-! ### At time zero, for any Brownian motion -/

theorem slitRad_zero (f : ℂ → ℂ) {U : ℝ → ℝ} (hU0 : U 0 = 0) {z : ℂ} (hz : 0 < (f z).im) :
    slitRad f U z 0 = (f z).im / ‖deriv f z‖ := by
  have hne : f z ≠ (U 0 : ℂ) := fun e => by rw [e, Complex.ofReal_im] at hz; exact lt_irrefl _ hz
  have h1 : fwdMap U 0 (f z) = f z := by
    have := B5.fwdMap_zero_time U hne
    rw [this, hU0]; simp
  have h2 : logDerivFwd U 0 (f z) = 0 := by simp [logDerivFwd]
  rw [slitRad, FwdClock.fwdLogCR, h1, h2, Complex.zero_re, sub_zero, Real.exp_log hz]

/-- **The two-point bound in a domain**, both radii free, from time `0`. -/
theorem far_bound_domain {κ η : ℝ} (h : FarRange κ η) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
    ∀ (D : Set ℂ) (f : ℂ → ℂ), IsOpen D → DifferentiableOn ℂ f D → BijOn f D {u | 0 < u.im} → ∀ z ∈ D, ∀ w ∈ D, z ≠ w →
    ∀ e e' : ℝ, 0 < e → 0 < e' →
      P {ω | Hits D f (drive κ B ω) z e ∧ Hits D f (drive κ B ω) w e'} ≤
        ENNReal.ofReal (C * farBound κ η ((f z).im / ‖deriv f z‖) ((f w).im / ‖deriv f w‖) e e' ‖z - w‖) := by
  obtain ⟨C, hC, hfar⟩ := far_dist h
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ B hB D f hD hf hfb z hz w hw hzw e e' he he'
  obtain ⟨G, hGm, hGc, hG0, hG, hae⟩ := RS.exists_good_version0 hB
  have hS := FieldLawler.smSetup_natFilt hG hGm hGc hG0
  have hσ : IsStoppingTime (FieldLawler.natFilt G hGm) (fun _ => ((0 : ℝ≥0) : WithTop ℝ≥0)) := isStoppingTime_const _ _
  have := hfar P G _ hS D f hD hf hfb z hz w hw hzw (fun _ => 0) hσ univ (@MeasurableSet.univ _ hσ.measurableSpace) e e' he he'
  have hr : ∀ ω, ∀ u ∈ D, slitRad f (drive κ G ω) u ((0 : ℝ≥0) : ℝ) = (f u).im / ‖deriv f u‖ := fun ω u hu =>
    slitRad_zero f (by simp [drive, hG0 ω]) (hfb.mapsTo hu)
  simp only [hr _ z hz, hr _ w hw, univ_inter, Measure.restrict_univ, lintegral_const, measure_univ, mul_one] at this
  refine (measure_congr ?_).trans_le this
  filter_upwards [hae] with ω hω
  have e1 : drive κ B ω = drive κ G ω := by funext t; simp only [drive, hω]
  show (Hits D f (drive κ B ω) z e ∧ Hits D f (drive κ B ω) w e') = _
  rw [e1]

/-- **The two-point bound in the upper half-plane**, both radii free, from time `0`. -/
theorem far_bound {κ η : ℝ} (h : FarRange κ η) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ z w : ℂ, 0 < z.im → 0 < w.im → z ≠ w →
    ∀ e e' : ℝ, 0 < e → 0 < e' →
      P {ω | infDist z (sleTrace κ B ω '' Ici 0) ≤ e ∧ infDist w (sleTrace κ B ω '' Ici 0) ≤ e'} ≤
        ENNReal.ofReal (C * farBound κ η z.im w.im e e' ‖z - w‖) := by
  obtain ⟨C, hC, hfar⟩ := far_infDist h
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ B hB z w hz hw hzw e e' he he'
  obtain ⟨G, hGm, hGc, hG0, hG, hae⟩ := RS.exists_good_version0 hB
  have hS := FieldLawler.smSetup_natFilt hG hGm hGc hG0
  have hσ : IsStoppingTime (FieldLawler.natFilt G hGm) (fun _ => ((0 : ℝ≥0) : WithTop ℝ≥0)) := isStoppingTime_const _ _
  have := hfar P G _ hS z w hz hw hzw (fun _ => 0) hσ univ (@MeasurableSet.univ _ hσ.measurableSpace) e e' he he'
  have hr : ∀ ω, ∀ u : ℂ, 0 < u.im → slitRad id (drive κ G ω) u ((0 : ℝ≥0) : ℝ) = u.im := fun ω u hu => by
    rw [NNReal.coe_zero, slitRad_zero id (by simp [drive, hG0 ω]) hu, deriv_id, norm_one, div_one, id]
  simp only [hr _ z hz, hr _ w hw, univ_inter, Measure.restrict_univ, lintegral_const, measure_univ, mul_one] at this
  refine (measure_congr ?_).trans_le this
  filter_upwards [hae] with ω hω
  have e1 : sleTrace κ B ω = sleTrace κ G ω := by
    have : drive κ B ω = drive κ G ω := by funext t; simp only [drive, hω]
    unfold sleTrace; rw [this]
  show (infDist z (sleTrace κ B ω '' Ici 0) ≤ e ∧ infDist w (sleTrace κ B ω '' Ici 0) ≤ e') = _
  rw [e1]

end MoT.N23
