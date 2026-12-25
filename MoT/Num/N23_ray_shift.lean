import MoT.Pf.S18_N8b
import MoT.Pf.S17_N17_3a

/-! # 23.6: re-rooting at a fixed time does not change the law of the curve

The curve is stationary seen from the visit of a fixed point, and it is in area time. So the integral over a disk of the
points, of what is seen from their visits, is the integral over the times at which the curve is in the disk. A shift of
the time by `t` moves only few of these times when the disk is large. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib.N32_2Fin IGBlueprint.Lib.N32_3Fin

namespace MoT.N23.Piece

open MoT.Sfc

/-- Re-rooting at a fixed time is measurable. -/
lemma ray_meas_reroot (t : ℝ) : Measurable fun c : Contour => reroot c t := by
  refine MoT.Pf.S17_N17_2.meas_contour _ (fun s => ?_) ?_
  · exact (meas_eval (t + s)).sub (meas_eval t)
  · have e : ∀ c : Contour, Continuous (reroot c t).η ↔ Continuous c.η := fun c => by
      constructor
      · intro h
        have h' : Continuous fun s => (reroot c t).η (s - t) + c.η t :=
          (h.comp (continuous_id.sub continuous_const)).add continuous_const
        simpa [reroot] using h'
      · intro h
        exact (h.comp (continuous_const.add continuous_id)).sub continuous_const
    simp only [e]
    refine measurable_to_bool ?_
    have e' : (fun c : Contour => decide (Continuous c.η)) ⁻¹' {true} = {c | Continuous c.η} := by
      ext c
      simp
    rw [e']
    exact meas_cont

/-- For a continuous curve the re-rooted curve depends measurably on the time. -/
lemma ray_meas_reroot_time {c : Contour} (hc : Continuous c.η) : Measurable fun u : ℝ => reroot c u := by
  refine MoT.Pf.S17_N17_2.meas_contour _ (fun s => ?_) ?_
  · exact ((hc.comp (continuous_id.add continuous_const)).sub hc).measurable
  · have e : ∀ u : ℝ, Continuous (reroot c u).η := fun u =>
      (hc.comp (continuous_const.add continuous_id)).sub continuous_const
    simp only [e, decide_true]
    exact measurable_const

/-- Almost every curve: Lebesgue measure on the plane is the image of Lebesgue measure on the times, and almost every time
is the first visit of its point. -/
lemma ray_ae_area (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : ∀ᵐ c ∂curveLaw γ,
    c ∈ Gd ∧ (volume : Measure ℂ) = Measure.map c.η volume ∧ ∀ᵐ u ∂(volume : Measure ℝ), c.through (c.η u) = u := by
  filter_upwards [MoT.Pf.S17_N17_2.ae_md (flowing_sq hγ)] with c hc
  have hG : c ∈ Gd := hc.1.1
  have hcont : Continuous c.η := hG.1.1
  have ha : MeasureTime volume c := MoT.Pf.S17_N17_2.area_of_md hc
  have htw : volume (MoT.Pf.S18_N8.twice c.η) = 0 :=
    measure_iUnion_null fun p => measure_iUnion_null fun q => measure_iUnion_null fun r =>
      measure_iUnion_null fun h => MoT.Pf.S18_N8.adj_null volume c hcont ha (by exact_mod_cast h.1.le)
        (by exact_mod_cast h.2.le)
  have hn : volume {z : ℂ | (c.η ⁻¹' {z}).Nontrivial} = 0 := by
    refine measure_mono_null (fun z hz => ?_) htw
    obtain ⟨s, hs, u, hu, hne⟩ := hz
    by_contra h
    have hs' : c.η s = z := hs
    have hu' : c.η u = z := hu
    exact hne (MoT.Pf.S18_N8.once_of_notMem (hs'.trans hu'.symm) (hs' ▸ h))
  have hmap : (volume : Measure ℂ) = Measure.map c.η volume :=
    MoT.Pf.S17_N17_3a.eq_map hG.1 hG.2 (fun z => measure_singleton z) hn ha
  refine ⟨hG, hmap, ?_⟩
  have h0 : volume (c.η ⁻¹' MoT.Pf.S18_N8.twice c.η) = 0 := by
    refine le_antisymm ?_ zero_le
    refine (Measure.le_map_apply hcont.aemeasurable _).trans ?_
    rw [← hmap, htw]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with u hu
  have e : c.η ⁻¹' {c.η u} = {u} := by
    ext s
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · have hs' : c.η s = c.η u := hs
      exact (MoT.Pf.S18_N8.once_of_notMem hs'.symm hu).symm
    · rw [mem_singleton_iff] at hs
      rw [hs]
      rfl
  rw [Contour.through, e, csInf_singleton]

/-- The integral over the points of a set of what is seen from their first visits. -/
lemma ray_mean (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {G : Contour → ℝ≥0∞} (hG : Measurable G) (B : Set ℂ) :
    ∫⁻ c, (∫⁻ z in B, G (MoT.Pf.S18_N8.rr (c, z))) ∂curveLaw γ = volume B * ∫⁻ c, G c ∂curveLaw γ := by
  have := MoT.Pf.S18_N8.isProb_curve hγ
  have hm : Measurable fun p : Contour × ℂ => G (MoT.Pf.S18_N8.rr p) := hG.comp MoT.Pf.S18_N8.meas_rr
  have h1 : ∀ z : ℂ, ∫⁻ c, G (MoT.Pf.S18_N8.rr (c, z)) ∂curveLaw γ = ∫⁻ c, G c ∂curveLaw γ := fun z => by
    have h := MoT.Pf.S17_N17_2.curveLaw_mark γ hγ z
    have e : (fun c => G (MoT.Pf.S18_N8.rr (c, z))) =ᵐ[curveLaw γ] fun c => G (reroot c (c.through z)) := by
      filter_upwards [ray_ae_area γ hγ] with c hc
      rw [MoT.Pf.S18_N8.rr_eq hc.1]
    rw [lintegral_congr_ae e, ← lintegral_map' (by rw [h.2]; exact hG.aemeasurable) h.1, h.2]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp only [h1]
  rw [setLIntegral_const, mul_comm]

/-- The same integral over the times at which the curve is in the set. -/
lemma ray_times {c : Contour} (hG : c ∈ Gd) (hmap : (volume : Measure ℂ) = Measure.map c.η volume)
    (hth : ∀ᵐ u ∂(volume : Measure ℝ), c.through (c.η u) = u) {G : Contour → ℝ≥0∞} (hG' : Measurable G) {B : Set ℂ}
    (hB : MeasurableSet B) :
    ∫⁻ z in B, G (MoT.Pf.S18_N8.rr (c, z)) = ∫⁻ u, B.indicator 1 (c.η u) * G (reroot c u) := by
  have hcont : Continuous c.η := hG.1.1
  have hm : Measurable fun z => G (MoT.Pf.S18_N8.rr (c, z)) :=
    hG'.comp (MoT.Pf.S18_N8.meas_rr.comp measurable_prodMk_left)
  have h1 : ∫⁻ z in B, G (MoT.Pf.S18_N8.rr (c, z)) =
      ∫⁻ z, B.indicator (fun z => G (MoT.Pf.S18_N8.rr (c, z))) z ∂Measure.map c.η volume := by
    rw [← hmap, lintegral_indicator hB]
  rw [h1, lintegral_map (hm.indicator hB) hcont.measurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hth] with u hu
  by_cases h : c.η u ∈ B
  · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, one_mul, MoT.Pf.S18_N8.rr_eq hG, hu]
  · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]

/-- The comparison on a disk: up to the two errors, a shift of the time does not raise the probability of an event. -/
lemma ray_shift_le (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (t : ℝ) {E : Set Contour} (hE : MeasurableSet E) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    curveLaw γ ((fun c => reroot c t) ⁻¹' E) ≤
      curveLaw γ E + ENNReal.ofReal (2 * r / R) + curveLaw γ {c | r < ‖c.η t‖} := by
  have := MoT.Pf.S18_N8.isProb_curve hγ
  set P := curveLaw γ with hP
  set A : Set Contour := (fun c => reroot c t) ⁻¹' E with hA
  set F : Set Contour := {c | r < ‖c.η t‖} with hF
  set B : Set ℂ := Metric.closedBall 0 R with hB
  set B' : Set ℂ := Metric.closedBall 0 (R - r) with hB'
  have hR : 0 < R := hr.trans hrR
  have hAm : MeasurableSet A := hE.preimage (ray_meas_reroot t)
  have hFm : MeasurableSet F := measurableSet_lt measurable_const (meas_eval t).norm
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hB'm : MeasurableSet B' := measurableSet_closedBall
  set χ : Set ℂ → ℂ → ℝ≥0∞ := fun S => S.indicator 1 with hχ
  have hmean : ∀ S : Set Contour, MeasurableSet S →
      ∫⁻ c, (∫⁻ z in B, S.indicator 1 (MoT.Pf.S18_N8.rr (c, z))) ∂P = volume B * P S := fun S hS => by
    rw [hP, ray_mean γ hγ (measurable_one.indicator hS), lintegral_indicator_one hS]
  have hz : ∀ S : Set Contour, MeasurableSet S →
      Measurable fun c => ∫⁻ z in B, S.indicator (1 : Contour → ℝ≥0∞) (MoT.Pf.S18_N8.rr (c, z)) := fun S hS =>
    Measurable.lintegral_prod_right' (ν := volume.restrict B)
      (f := fun p => S.indicator 1 (MoT.Pf.S18_N8.rr p))
      ((measurable_one.indicator hS).comp MoT.Pf.S18_N8.meas_rr)
  have key : ∀ᵐ c ∂P, ∫⁻ z in B, A.indicator 1 (MoT.Pf.S18_N8.rr (c, z)) ≤
      (∫⁻ z in B, E.indicator 1 (MoT.Pf.S18_N8.rr (c, z))) +
        (volume (B \ B') + ∫⁻ z in B, F.indicator 1 (MoT.Pf.S18_N8.rr (c, z))) := by
    filter_upwards [ray_ae_area γ hγ] with c ⟨hG, hmap, hth⟩
    have hcont : Continuous c.η := hG.1.1
    have ht : ∀ S : Set Contour, MeasurableSet S →
        ∫⁻ z in B, S.indicator 1 (MoT.Pf.S18_N8.rr (c, z)) = ∫⁻ u, χ B (c.η u) * S.indicator 1 (reroot c u) :=
      fun S hS => ray_times hG hmap hth (measurable_one.indicator hS) hBm
    have hχm : ∀ S : Set ℂ, MeasurableSet S → Measurable fun u => χ S (c.η u) := fun S hS =>
      (measurable_one.indicator hS).comp hcont.measurable
    have hSm : ∀ S : Set Contour, MeasurableSet S →
        Measurable fun u => S.indicator (1 : Contour → ℝ≥0∞) (reroot c u) := fun S hS =>
      (measurable_one.indicator hS).comp (ray_meas_reroot_time hcont)
    have h1 : ∫⁻ u, χ B (c.η u) * A.indicator 1 (reroot c u) =
        ∫⁻ v, χ B (c.η (v - t)) * E.indicator 1 (reroot c v) := by
      rw [← lintegral_sub_right_eq_self (fun u => χ B (c.η u) * A.indicator 1 (reroot c u)) t]
      refine lintegral_congr fun v => ?_
      have e : reroot (reroot c (v - t)) t = reroot c v := by rw [reroot_reroot, sub_add_cancel]
      have e' : A.indicator (1 : Contour → ℝ≥0∞) (reroot c (v - t)) = E.indicator 1 (reroot c v) := by
        rw [← e]
        rfl
      rw [e']
    have h2 : ∀ v, χ B (c.η (v - t)) * E.indicator 1 (reroot c v) ≤
        χ B (c.η v) * E.indicator 1 (reroot c v) + χ B (c.η (v - t)) * χ Bᶜ (c.η v) := fun v => by
      by_cases hv : c.η v ∈ B
      · refine le_trans (mul_le_mul_left ?_ _) le_self_add
        exact (indicator_le_self' (fun _ _ => zero_le) _).trans_eq (by simp [hχ, hv])
      · refine le_trans (mul_le_mul_right ?_ _) le_add_self
        rw [show χ Bᶜ (c.η v) = 1 from indicator_of_mem hv _]
        exact indicator_le_self' (fun _ _ => zero_le) _ |>.trans_eq rfl
    have h3 : ∫⁻ v, χ B (c.η (v - t)) * χ Bᶜ (c.η v) = ∫⁻ w, χ B (c.η w) * χ Bᶜ (c.η (w + t)) := by
      rw [← lintegral_add_right_eq_self (fun v => χ B (c.η (v - t)) * χ Bᶜ (c.η v)) t]
      exact lintegral_congr fun w => by rw [add_sub_cancel_right]
    have h4 : ∀ w, χ B (c.η w) * χ Bᶜ (c.η (w + t)) ≤
        χ (B \ B') (c.η w) + χ B (c.η w) * F.indicator 1 (reroot c w) := fun w => by
      by_cases h : c.η w ∈ B
      swap
      · rw [show χ B (c.η w) = 0 from indicator_of_notMem h _, zero_mul]
        exact zero_le
      by_cases h' : c.η (w + t) ∈ B
      · rw [show χ Bᶜ (c.η (w + t)) = 0 from indicator_of_notMem (not_not.2 h') _, mul_zero]
        exact zero_le
      rw [show χ B (c.η w) = 1 from indicator_of_mem h _,
        show χ Bᶜ (c.η (w + t)) = 1 from indicator_of_mem h' _, one_mul, one_mul]
      by_cases h'' : c.η w ∈ B'
      swap
      · rw [show χ (B \ B') (c.η w) = 1 from indicator_of_mem (show c.η w ∈ B \ B' from ⟨h, h''⟩) _]
        exact le_self_add
      have hF' : reroot c w ∈ F := by
        have a1 : R < ‖c.η (w + t)‖ := by simpa [hB] using h'
        have a2 : ‖c.η w‖ ≤ R - r := by simpa [hB'] using h''
        have a3 := norm_sub_norm_le (c.η (w + t)) (c.η w)
        show r < ‖c.η (w + t) - c.η w‖
        linarith
      rw [indicator_of_mem hF', Pi.one_apply]
      exact le_add_self
    have h5 : ∫⁻ w, χ (B \ B') (c.η w) = volume (B \ B') := by
      conv_rhs => rw [hmap]
      rw [Measure.map_apply hcont.measurable (hBm.diff hB'm),
        ← lintegral_indicator_one ((hBm.diff hB'm).preimage hcont.measurable)]
      rfl
    rw [ht A hAm, ht E hE, ht F hFm, h1]
    refine (lintegral_mono h2).trans ?_
    rw [lintegral_add_left (f := fun v => χ B (c.η v) * E.indicator 1 (reroot c v)) ((hχm B hBm).mul (hSm E hE))]
    gcongr
    rw [h3]
    refine (lintegral_mono h4).trans ?_
    rw [lintegral_add_left (f := fun w => χ (B \ B') (c.η w)) (hχm _ (hBm.diff hB'm)), h5]
  have main : volume B * P A ≤ volume B * P E + (volume (B \ B') + volume B * P F) := by
    have h := lintegral_mono_ae key
    rw [lintegral_add_left (f := fun c => ∫⁻ z in B, E.indicator 1 (MoT.Pf.S18_N8.rr (c, z))) (hz E hE),
      lintegral_add_left (f := fun _ => volume (B \ B')) measurable_const, lintegral_const, measure_univ, mul_one,
      hmean A hAm, hmean E hE, hmean F hFm] at h
    exact h
  have hvol : ∀ a : ℝ, 0 ≤ a → volume (Metric.closedBall (0 : ℂ) a) = ENNReal.ofReal (a ^ 2 * π) := fun a ha => by
    rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)]
    rfl
  have hB0 : volume B ≠ 0 := by
    rw [hB, hvol R hR.le, Ne, ENNReal.ofReal_eq_zero, not_le]
    have := Real.pi_pos
    positivity
  have hBt : volume B ≠ ∞ := by
    rw [hB, hvol R hR.le]
    exact ENNReal.ofReal_ne_top
  have hdiff : volume (B \ B') ≤ volume B * ENNReal.ofReal (2 * r / R) := by
    have hsub : B' ⊆ B := Metric.closedBall_subset_closedBall (by linarith)
    have hfin : volume B' ≠ ∞ := measure_ne_top_of_subset hsub hBt
    rw [measure_sdiff hsub hB'm.nullMeasurableSet hfin, hB, hB', hvol R hR.le, hvol (R - r) (by linarith),
      ← ENNReal.ofReal_sub _ (mul_nonneg (sq_nonneg _) Real.pi_pos.le), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : R ^ 2 * π * (2 * r / R) = 2 * r * R * π := by field_simp
    rw [e]
    nlinarith [mul_nonneg (sq_nonneg r) Real.pi_pos.le]
  refine (ENNReal.mul_le_mul_iff_right hB0 hBt).1 ?_
  calc volume B * P A ≤ volume B * P E + (volume (B \ B') + volume B * P F) := main
    _ ≤ volume B * P E + (volume B * ENNReal.ofReal (2 * r / R) + volume B * P F) := by gcongr
    _ = volume B * (P E + ENNReal.ofReal (2 * r / R) + P F) := by ring

/-- Re-rooting at a fixed time does not change the law of the curve. -/
theorem ray_shift (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (t : ℝ) : (curveLaw γ).map (fun c => reroot c t) = curveLaw γ := by
  have := MoT.Pf.S18_N8.isProb_curve hγ
  set P := curveLaw γ with hP
  have hle : ∀ E : Set Contour, MeasurableSet E → P ((fun c => reroot c t) ⁻¹' E) ≤ P E := fun E hE => by
    have h1 : ∀ r : ℝ, 0 < r → P ((fun c => reroot c t) ⁻¹' E) ≤ P E + P {c | r < ‖c.η t‖} := fun r hr => by
      have h0 : Tendsto (fun R : ℝ => ENNReal.ofReal (2 * r / R)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop tendsto_id)
      have h := (h0.const_add (P E)).add_const (P {c | r < ‖c.η t‖})
      rw [add_zero] at h
      refine ge_of_tendsto h ?_
      filter_upwards [eventually_gt_atTop r] with R hR
      exact ray_shift_le γ hγ t hE hr hR
    have h2 : Tendsto (fun n : ℕ => P {c : Contour | (n : ℝ) + 1 < ‖c.η t‖}) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := P) (s := fun n : ℕ => {c : Contour | (n : ℝ) + 1 < ‖c.η t‖})
        (fun n => (measurableSet_lt measurable_const (meas_eval t).norm).nullMeasurableSet)
        (fun a b hab c (hc : (b : ℝ) + 1 < ‖c.η t‖) =>
          show (a : ℝ) + 1 < ‖c.η t‖ from lt_of_le_of_lt (by gcongr) hc)
        ⟨0, measure_ne_top _ _⟩
      have e : (⋂ n : ℕ, {c : Contour | (n : ℝ) + 1 < ‖c.η t‖}) = ∅ := by
        refine eq_empty_iff_forall_notMem.2 fun c hc => ?_
        obtain ⟨n, hn⟩ := exists_nat_gt ‖c.η t‖
        have := mem_iInter.1 hc n
        simp only [mem_ofPred_eq] at this
        linarith
      rwa [e, measure_empty] at h
    have h3 := h2.const_add (P E)
    rw [add_zero] at h3
    exact ge_of_tendsto' h3 fun n => h1 _ (by positivity)
  refine Measure.ext fun E hE => ?_
  have hm := ray_meas_reroot t
  rw [Measure.map_apply hm hE]
  refine le_antisymm (hle E hE) ?_
  have h := hle Eᶜ hE.compl
  rw [preimage_compl, prob_compl_eq_one_sub (hE.preimage hm), prob_compl_eq_one_sub hE] at h
  exact (ENNReal.sub_le_sub_iff_left prob_le_one ENNReal.one_ne_top).1 h

end MoT.N23.Piece
