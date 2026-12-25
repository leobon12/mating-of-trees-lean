import MoT.Num.N23_4Scale
import MoT.SfcTest
import MoT.Pf.S17_N1
import MoT.Pf.S17_N17_2
import MoT.Pf.S17_N17_3a

/-!
# Proposition 23.4: the law of the filling under time shifts and dilations

`curveLaw_scale` comes from `planeContour_scale`. `curveLaw_reroot`, the shift by a fixed area time, comes from the shift to
the first visit of a fixed point (`curveLaw_mark`) by mass transport: the curve carries Lebesgue measure in time to area, and
almost every time is the first visit of its point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace MoT.N23

open MoT MoT.Sfc IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N32_3Fin (Gd meas_gd fst cur meas_cur through_lt)
open IGBlueprint.Lib.N32_2Fin (Hit pole_iff)

theorem measurable_scaleMap (a : ℝ) : Measurable (scale a) := by
  have hc : Measurable fun c : Contour => decide (Continuous c.η) := measurable_snd.comp (comap_measurable _)
  refine MoT.Pf.S17_N17_2.meas_contour _ (fun t => (IGBlueprint.Lib.N32_2Fin.meas_eval (t / a ^ 2)).const_mul (a : ℂ)) ?_
  rcases eq_or_ne a 0 with h | h
  · have e : ∀ c : Contour, Continuous (scale a c).η := fun c => by
      have : (scale a c).η = fun _ => 0 := funext fun t => by simp [scale, h]
      rw [this]; exact continuous_const
    simp only [e, decide_true]
    exact measurable_const
  · have ha : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h
    have e : ∀ c : Contour, Continuous (scale a c).η ↔ Continuous c.η := fun c => by
      refine ⟨fun H => ?_, fun H => continuous_const.mul (H.comp (continuous_id.div_const _))⟩
      have h1 : c.η = fun t => (a : ℂ)⁻¹ * (scale a c).η (a ^ 2 * t) := funext fun t => by
        show c.η t = (a : ℂ)⁻¹ * ((a : ℂ) * c.η (a ^ 2 * t / a ^ 2))
        rw [inv_mul_cancel_left₀ ha, mul_div_cancel_left₀ _ (pow_ne_zero 2 h)]
      rw [h1]
      exact continuous_const.mul (H.comp (continuous_const.mul continuous_id))
    simp only [e]
    exact hc

theorem prob_curveLaw (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : IsProbabilityMeasure (curveLaw γ) := by
  obtain ⟨P, hC⟩ := MoT.Sfc.exists_coupled hγ
  have := hC.prob
  rw [← hC.curve.2]
  exact (Measure.isProbabilityMeasure_map_iff hC.curve.1).2 inferInstance

/-- **Dilation keeps the law of the filling.** -/
theorem curveLaw_scale (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (a : ℝ) (ha : 0 < a) :
    HasLawOn (curveLaw γ) (scale a) (curveLaw γ) := by
  have hk : flowing (γ ^ 2) := MoT.Sfc.flowing_sq hγ
  refine ⟨(measurable_scaleMap a).aemeasurable, ?_⟩
  have h := MoT.Pf.S23_P1.affH_law hk (-Real.log a) 0
  unfold MoT.Pf.S23_P1.affH at h
  have hper : (IGBlueprint.Lib.N28_4Fin.sd (γ ^ 2)).r = period (γ ^ 2) := IGBlueprint.Lib.N29_11Fin.sd_r hk
  rw [hper] at h
  have hF : Measurable (planeContour (γ ^ 2)) := (IGBlueprint.n32_2 _ hk).1.1
  have hc : curveLaw γ = (wpField (period (γ ^ 2))).map (planeContour (γ ^ 2)) := rfl
  rw [hc, Measure.map_map (measurable_scaleMap a) hF]
  conv_rhs => rw [← h.map_eq, Measure.map_map hF h.measurable]
  refine Measure.map_congr ?_
  filter_upwards [planeContour_scale hγ a ha] with H hH
  have e : (fun w : ℂ => 0 + (Real.exp (-Real.log a) : ℂ) * w) = fun w => ((a⁻¹ : ℝ) : ℂ) * w := by
    funext w
    rw [Real.exp_neg, Real.exp_log ha, zero_add]
  simp only [Function.comp_apply, e]
  exact hH.symm

/-- The shifted curve, made measurable in the time and the curve. -/
def shiftC (s : ℝ) (c : Contour) : Contour := ⟨fun u => cur (s + u) c - cur s c⟩

theorem shiftC_eq {c : Contour} (hc : c ∈ Gd) (s : ℝ) : shiftC s c = reroot c s := by
  refine congrArg Contour.mk (funext fun u => ?_)
  show cur (s + u) c - cur s c = c.η (s + u) - c.η s
  rw [cur, cur, if_pos hc, if_pos hc]

theorem measurable_shiftC : Measurable fun p : ℝ × Contour => shiftC p.1 p.2 := by
  have h : ∀ (f : ℝ × Contour → ℝ), Measurable f → Measurable fun p : ℝ × Contour => cur (f p) p.2 := fun f hf =>
    meas_cur.comp (hf.prodMk measurable_snd)
  refine MoT.Pf.S17_N17_2.meas_contour _ (fun u => (h _ (measurable_fst.add_const u)).sub (h _ measurable_fst)) ?_
  have e : ∀ p : ℝ × Contour, Continuous (shiftC p.1 p.2).η := fun p => by
    refine Continuous.sub ?_ continuous_const
    have h1 : Continuous fun t => cur t p.2 := by
      by_cases hc : p.2 ∈ Gd
      · simpa only [cur, if_pos hc] using hc.1.1
      · simpa only [cur, if_neg hc] using continuous_const
    exact h1.comp (continuous_const.add continuous_id)
  simp only [e, decide_true]
  exact measurable_const

/-- A shifted curve is again proper and onto. -/
theorem shiftC_mem {c : Contour} (hc : c ∈ Gd) (s : ℝ) : shiftC s c ∈ Gd := by
  rw [shiftC_eq hc]
  obtain ⟨⟨h0, h1, h2⟩, hs⟩ := hc
  have hsub : Tendsto (fun z : ℂ => z - c.η s) (cocompact ℂ) (cocompact ℂ) :=
    (Homeomorph.subRight (c.η s)).map_cocompact.le
  refine ⟨⟨(h0.comp (continuous_const.add continuous_id)).sub continuous_const, ?_, ?_⟩, fun z => ?_⟩
  · exact pole_iff.2 (hsub.comp ((pole_iff.1 h1).comp (tendsto_atBot_add_const_left _ s tendsto_id)))
  · exact pole_iff.2 (hsub.comp ((pole_iff.1 h2).comp (tendsto_atTop_add_const_left _ s tendsto_id)))
  · obtain ⟨u, hu⟩ := hs (z + c.η s)
    refine ⟨u - s, ?_⟩
    show c.η (s + (u - s)) - c.η s = z
    rw [add_sub_cancel, hu, add_sub_cancel_right]

theorem measurableSet_hit (a b : ℝ) : MeasurableSet {p : ℂ × Contour | Hit p.2.η a b p.1} := by
  have e : {p : ℂ × Contour | Hit p.2.η a b p.1} = ⋂ n : ℕ, ⋃ (s : ℚ) (_ : a ≤ s ∧ (s : ℝ) ≤ b),
      {p : ℂ × Contour | dist p.1 (p.2.η s) < 1 / (n + 1)} := by
    ext p
    simp only [Hit, mem_setOf_eq, mem_iInter, mem_iUnion, exists_prop]
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => ?_
  exact measurableSet_lt (measurable_fst.dist ((IGBlueprint.Lib.N32_2Fin.meas_eval (s : ℝ)).comp measurable_snd))
    measurable_const

/-- The first visit is measurable in the point and the curve. -/
theorem measurable_fst2 : Measurable fun p : ℂ × Contour => fst p.1 p.2 := by
  refine measurable_of_Iio fun r => ?_
  have hG : MeasurableSet {p : ℂ × Contour | p.2 ∈ Gd} := meas_gd.preimage measurable_snd
  have e : (fun p : ℂ × Contour => fst p.1 p.2) ⁻¹' Iio r =
      ({p | p.2 ∈ Gd} ∩ ⋃ (a : ℚ) (b : ℚ) (_ : a < b ∧ (b : ℝ) < r), {p | Hit p.2.η a b p.1}) ∪
        ({p | p.2 ∈ Gd}ᶜ ∩ {_p | (0 : ℝ) < r}) := by
    ext p
    by_cases hc : p.2 ∈ Gd
    · have h1 : fst p.1 p.2 = p.2.through p.1 := ite_eq_left hc
      simp only [mem_preimage, mem_Iio, h1, through_lt hc, mem_union, mem_inter_iff, mem_setOf_eq, hc,
        true_and, mem_iUnion, exists_prop, mem_compl_iff, not_true_eq_false, false_and, or_false, and_assoc]
    · have h1 : fst p.1 p.2 = 0 := ite_eq_right hc
      simp only [mem_preimage, mem_Iio, h1, mem_union, mem_inter_iff, mem_setOf_eq, hc, false_and,
        mem_compl_iff, not_false_eq_true, true_and, false_or]
  rw [e]
  refine (hG.inter (MeasurableSet.iUnion fun a : ℚ => MeasurableSet.iUnion fun b : ℚ => MeasurableSet.iUnion fun _ =>
    measurableSet_hit a b)).union (hG.compl.inter (MeasurableSet.const _))

/-- Pairs `(z, c)` where `c` visits `z` in two separated rational intervals. -/
def twice : Set (ℂ × Contour) :=
  ⋃ (a : ℚ) (b : ℚ) (a' : ℚ) (b' : ℚ) (_ : a < b ∧ b < a' ∧ a' < b'),
    {p | Hit p.2.η a b p.1} ∩ {p | Hit p.2.η a' b' p.1}

theorem measurableSet_twice : MeasurableSet twice :=
  MeasurableSet.iUnion fun a : ℚ => MeasurableSet.iUnion fun b : ℚ => MeasurableSet.iUnion fun a' : ℚ =>
    MeasurableSet.iUnion fun b' : ℚ =>
    MeasurableSet.iUnion fun _ => (measurableSet_hit a b).inter (measurableSet_hit a' b')

theorem mem_twice {c : Contour} (hc : Continuous c.η) (z : ℂ) : (z, c) ∈ twice ↔ (c.η ⁻¹' {z}).Nontrivial := by
  have hit : ∀ a b : ℚ, a < b → (Hit c.η a b z ↔ z ∈ c.η '' Icc (a : ℝ) b) := fun a b h =>
    IGBlueprint.Lib.N32_2Fin.hit_iff hc (by exact_mod_cast h) z
  unfold twice
  simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq, exists_prop]
  constructor
  · rintro ⟨a, b, a', b', ⟨h1, h2, h3⟩, k1, k2⟩
    obtain ⟨u, hu, eu⟩ := (hit a b h1).1 k1
    obtain ⟨v, hv, ev⟩ := (hit a' b' h3).1 k2
    have : (b : ℝ) < a' := by exact_mod_cast h2
    exact ⟨u, eu, v, ev, (lt_of_le_of_lt hu.2 (lt_of_lt_of_le this hv.1)).ne⟩
  · rintro ⟨u, eu, v, ev, huv⟩
    have main : ∀ u v : ℝ, c.η u = z → c.η v = z → u < v → ∃ a b a' b' : ℚ,
        (a < b ∧ b < a' ∧ a' < b') ∧ Hit c.η a b z ∧ Hit c.η a' b' z := by
      intro u v eu ev h
      obtain ⟨m, hm1, hm2⟩ := exists_rat_btwn h
      obtain ⟨a, -, ha⟩ := exists_rat_btwn (show u - 1 < u by linarith)
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn hm1
      obtain ⟨a', ha1, ha2⟩ := exists_rat_btwn hm2
      obtain ⟨b', hb', -⟩ := exists_rat_btwn (show v < v + 1 by linarith)
      have h1 : a < b := by exact_mod_cast ha.trans hb1
      have h2 : b < a' := by exact_mod_cast hb2.trans ha1
      have h3 : a' < b' := by exact_mod_cast ha2.trans hb'
      exact ⟨a, b, a', b', ⟨h1, h2, h3⟩, (hit a b h1).2 ⟨u, ⟨ha.le, hb1.le⟩, eu⟩,
        (hit a' b' h3).2 ⟨v, ⟨ha2.le, hb'.le⟩, ev⟩⟩
    rcases lt_or_gt_of_ne huv with h | h
    · exact main u v eu ev h
    · exact main v u ev eu h

/-- **The shift by a fixed area time keeps the law of the filling.** -/
theorem curveLaw_reroot (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (t : ℝ) :
    HasLawOn (curveLaw γ) (fun c => reroot c t) (curveLaw γ) := by
  have := prob_curveLaw γ hγ
  set μ := curveLaw γ with hμ
  -- almost every curve
  have hG : ∀ᵐ c ∂μ, c ∈ Gd ∧ c.areaTime := by
    filter_upwards [MoT.Pf.S17_N1.n17_1 γ hγ] with c hc using ⟨⟨hc.1.1, hc.1.2.1⟩, hc.1.2.2⟩
  have hN : ∀ᵐ c ∂μ, ∀ᵐ z : ℂ, (z, c) ∉ twice := by
    have h1 : ∀ z : ℂ, ∀ᵐ c ∂μ, (z, c) ∉ twice := fun z => by
      filter_upwards [MoT.Pf.S17_N1.n17_1_once γ hγ z, hG] with c hc hg
      rw [mem_twice hg.1.1.1]
      have e : c.η ⁻¹' {z} = {c.through z} := hc
      rw [e]
      exact not_nontrivial_singleton
    have h2 : ∀ᵐ p ∂(volume : Measure ℂ).prod μ, p ∉ twice :=
      (Measure.ae_prod_iff_ae_ae measurableSet_twice.compl).2 (ae_of_all _ h1)
    exact Measure.ae_ae_comm (p := fun z c => (z, c) ∉ twice) measurableSet_twice.compl |>.1
      ((Measure.ae_prod_iff_ae_ae measurableSet_twice.compl).1 h2)
  -- the curve carries time to area, and almost every time is a first visit
  have hmap : ∀ᵐ c ∂μ, volume.map c.η = volume ∧ ∀ᵐ s : ℝ, fst (cur s c) c = s := by
    filter_upwards [hG, hN] with c hg hz
    have hcont : Continuous c.η := hg.1.1.1
    have hm0 : volume {z : ℂ | (c.η ⁻¹' {z}).Nontrivial} = 0 := by
      have : ∀ᵐ z : ℂ, ¬ (c.η ⁻¹' {z}).Nontrivial := by
        filter_upwards [hz] with z h
        rwa [mem_twice hcont] at h
      simpa only [ae_iff, not_not] using this
    have he : volume.map c.η = volume :=
      (MoT.Pf.S17_N17_3a.eq_map (μ := volume) hg.1.1 hg.1.2 (fun z => measure_singleton z) hm0 hg.2).symm
    refine ⟨he, ?_⟩
    have hM : MeasurableSet {z : ℂ | (c.η ⁻¹' {z}).Nontrivial} := by
      have e : {z : ℂ | (c.η ⁻¹' {z}).Nontrivial} = (fun z => (z, c)) ⁻¹' twice := by
        ext z
        exact (mem_twice hcont z).symm
      rw [e]
      exact measurableSet_twice.preimage (measurable_id.prodMk measurable_const)
    have h0 : volume (c.η ⁻¹' {z : ℂ | (c.η ⁻¹' {z}).Nontrivial}) = 0 := by
      rw [← Measure.map_apply hcont.measurable hM, he, hm0]
    have h1 : ∀ᵐ s : ℝ, ¬ (c.η ⁻¹' {c.η s}).Nontrivial := by
      simpa only [ae_iff, not_not, preimage_setOf_eq] using h0
    filter_upwards [h1] with s hs
    have e : c.η ⁻¹' {c.η s} = {s} := (not_nontrivial_iff.1 hs).eq_singleton_of_mem rfl
    rw [cur, if_pos hg.1, fst, if_pos hg.1]
    show sInf (c.η ⁻¹' {c.η s}) = s
    rw [e, csInf_singleton]
  have hcur : Measurable fun p : Contour × ℝ => cur p.2 p.1 := meas_cur.comp measurable_swap
  have hsh : Measurable fun p : Contour × ℝ => shiftC p.2 p.1 := measurable_shiftC.comp measurable_swap
  -- mass transport
  have transport : ∀ F : Contour × ℂ → ℝ≥0∞, Measurable F →
      ∫⁻ c, (∫⁻ s : ℝ, F (shiftC s c, cur s c)) ∂μ = ∫⁻ c, (∫⁻ z : ℂ, F (c, z)) ∂μ := by
    intro F hF
    have hmark : ∀ z : ℂ, ∫⁻ c, F (c, z) ∂μ = ∫⁻ c, F (shiftC (fst z c) c, z) ∂μ := fun z => by
      have h := MoT.Pf.S17_N17_2.curveLaw_mark γ hγ z
      have hFz : Measurable fun c : Contour => F (c, z) := hF.comp (measurable_id.prodMk measurable_const)
      conv_lhs => rw [hμ, ← h.2]
      rw [lintegral_map' hFz.aemeasurable h.1]
      refine lintegral_congr_ae ?_
      filter_upwards [hG] with c hg
      rw [shiftC_eq hg.1, fst, if_pos hg.1]
    have hj : Measurable fun p : Contour × ℂ => F (shiftC (fst p.2 p.1) p.1, p.2) :=
      hF.comp ((measurable_shiftC.comp ((measurable_fst2.comp measurable_swap).prodMk measurable_fst)).prodMk
        measurable_snd)
    have hj' : Measurable fun p : Contour × ℂ => F (p.1, p.2) := hF
    symm
    rw [lintegral_lintegral_swap hj'.aemeasurable, lintegral_congr hmark, ← lintegral_lintegral_swap hj.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hG, hmap] with c hg hm
    have hz : Measurable fun z : ℂ => F (shiftC (fst z c) c, z) := hj.comp (measurable_const.prodMk measurable_id)
    conv_lhs => rw [← hm.1]
    rw [lintegral_map hz hg.1.1.1.measurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hm.2] with s hs
    have e : cur s c = c.η s := if_pos hg.1
    rw [e] at hs ⊢
    rw [hs]
  have hs : Measurable fun c : Contour => shiftC t c := measurable_shiftC.comp (measurable_const.prodMk measurable_id)
  have hae : (fun c => shiftC t c) =ᵐ[μ] fun c => reroot c t := by
    filter_upwards [hG] with c hg using shiftC_eq hg.1 t
  refine ⟨hs.aemeasurable.congr hae, ?_⟩
  rw [← Measure.map_congr hae]
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hs hA]
  -- a probability density on the plane
  set φ : ℂ → ℝ≥0∞ := (Metric.ball (0 : ℂ) 1).indicator fun _ => (volume (Metric.ball (0 : ℂ) 1))⁻¹ with hφ
  have hφm : Measurable φ := measurable_const.indicator measurableSet_ball
  have hφ1 : ∫⁻ z, φ z = 1 := by
    rw [hφ, lintegral_indicator_const measurableSet_ball,
      ENNReal.inv_mul_cancel (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne]
  have hA1 : Measurable (A.indicator (1 : Contour → ℝ≥0∞)) := measurable_one.indicator hA
  have h1 : μ ((fun c => shiftC t c) ⁻¹' A) = ∫⁻ c, (∫⁻ z : ℂ, φ z * A.indicator 1 (shiftC t c)) ∂μ := by
    rw [← lintegral_indicator_one (hA.preimage hs)]
    refine lintegral_congr fun c => ?_
    rw [lintegral_mul_const _ hφm, hφ1, one_mul]
    rfl
  have h2 : ∫⁻ c, (∫⁻ z : ℂ, φ z * A.indicator 1 (shiftC t c)) ∂μ =
      ∫⁻ c, (∫⁻ s : ℝ, φ (cur s c) * A.indicator 1 (shiftC (s + t) c)) ∂μ := by
    rw [← transport (fun p => φ p.2 * A.indicator 1 (shiftC t p.1))
      ((hφm.comp measurable_snd).mul (hA1.comp (hs.comp measurable_fst)))]
    refine lintegral_congr_ae ?_
    filter_upwards [hG] with c hg
    refine lintegral_congr fun s => ?_
    have e : shiftC t (shiftC s c) = shiftC (s + t) c := by
      rw [shiftC_eq (shiftC_mem hg.1 s), shiftC_eq hg.1, shiftC_eq hg.1]
      refine congrArg Contour.mk (funext fun u => ?_)
      show c.η (s + (t + u)) - c.η s - (c.η (s + t) - c.η s) = c.η (s + t + u) - c.η (s + t)
      rw [add_assoc]; ring
    show φ (cur s c) * A.indicator 1 (shiftC t (shiftC s c)) = _
    rw [e]
  have h3 : ∫⁻ c, (∫⁻ s : ℝ, φ (cur s c) * A.indicator 1 (shiftC (s + t) c)) ∂μ =
      ∫⁻ c, (∫⁻ u : ℝ, φ (cur u c + (shiftC u c).η (-t)) * A.indicator 1 (shiftC u c)) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hG] with c hg
    rw [← lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun u => φ (cur u c + (shiftC u c).η (-t)) * A.indicator 1 (shiftC u c)) t]
    refine lintegral_congr fun s => ?_
    have e : cur (s + t) c + (shiftC (s + t) c).η (-t) = cur s c := by
      show cur (s + t) c + (cur (s + t + -t) c - cur (s + t) c) = cur s c
      rw [add_neg_cancel_right]; ring
    show _ = φ (cur (s + t) c + (shiftC (s + t) c).η (-t)) * A.indicator 1 (shiftC (s + t) c)
    rw [e]
  have h4 : ∫⁻ c, (∫⁻ u : ℝ, φ (cur u c + (shiftC u c).η (-t)) * A.indicator 1 (shiftC u c)) ∂μ =
      ∫⁻ c, (∫⁻ z : ℂ, φ (z + c.η (-t)) * A.indicator 1 c) ∂μ :=
    transport (fun p => φ (p.2 + p.1.η (-t)) * A.indicator 1 p.1)
      ((hφm.comp (measurable_snd.add ((IGBlueprint.Lib.N32_2Fin.meas_eval (-t)).comp measurable_fst))).mul
        (hA1.comp measurable_fst))
  have h5 : ∫⁻ c, (∫⁻ z : ℂ, φ (z + c.η (-t)) * A.indicator 1 c) ∂μ = μ A := by
    rw [← lintegral_indicator_one hA]
    refine lintegral_congr fun c => ?_
    have hz : Measurable fun z : ℂ => φ (z + c.η (-t)) := hφm.comp (measurable_add_const _)
    rw [lintegral_mul_const _ hz, lintegral_add_right_eq_self (fun z => φ z) (c.η (-t)), hφ1, one_mul]
  rw [h1, h2, h3, h4, h5]

end MoT.N23

namespace MoT.N23

/-- Dilation keeps the law of the filling, as an equality of measures. -/
theorem map_scale_curveLaw (γ : ℝ) (hγ : γ ∈ Set.Ioo 0 2) (a : ℝ) (ha : 0 < a) :
    (MoT.Sfc.curveLaw γ).map (scale a) = MoT.Sfc.curveLaw γ :=
  (curveLaw_scale γ hγ a ha).2

end MoT.N23
