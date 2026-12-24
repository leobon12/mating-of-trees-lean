import MoT.S17BRC
import MoT.S17BRD
import MoT.S17BRE
import MoT.Pf.S17_N17Wa

/-!
# S17BR, seventh part: the curve at a fixed quantum time

A null event for the curve at the time `t` stays null: if a small negative bump `u f` is added to the field, the curve at the time `t` becomes the
curve at a time which moves with `u` (`null_times'`), and at almost every time the event is null (`ae_times`); the bump changes the law as
little as one likes (`pair_le`, `gap_tendsto`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc
open IGBlueprint.Lib.N32_2Fin (meas_eval)
open IGBlueprint.Lib.N32_3Fin (Gd)

namespace MoT.S17BR

variable {Ω : Type} [MeasurableSpace Ω]

theorem coupled_timed' {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, Timed (quantumCurve γ (h x) (ξ x)) := by
  filter_upwards [coupled_timed hγ hC] with x hx
  obtain ⟨h1, σ, h0, h2⟩ := hx
  exact ⟨_, σ, h1, h0, h2⟩

/-- The curve at a random time is a random curve. -/
theorem aemeas_atRoot {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : Coupled γ P h ξ)
    {τ : Ω → ℝ} (hτ : AEMeasurable τ P) : AEMeasurable (fun x => atRoot γ (h x, ξ x) (τ x)) P := by
  obtain ⟨g, hg, hg'⟩ := exists_readClock
  have hlaw := pair_law hC
  have hη : AEMeasurable (fun x => quantumCurve γ (h x) (ξ x)) P := by
    have := meas_curve hγ
    rw [← hlaw.2] at this
    exact this.comp_aemeasurable hlaw.1
  have hT := coupled_timed' hγ hC
  refine (hg.comp_aemeasurable (aemeas_reroot hη hτ (hT.mono fun x hx => hx.gd))).congr ?_
  filter_upwards [hT] with x hx
  exact hg' _ (hx.reroot _)

/-- The clock of the field with a bump, for all bumps at once. -/
theorem ae_push {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∀ᵐ p ∂pairLaw γ, ∀ (f : PlaneTest) (u : ℝ), ∃ θ : ℝ ≃o ℝ, θ 0 = 0 ∧
    (∀ s, θ.symm s = ∫ v in (0 : ℝ)..s, Real.exp (γ * (u * f ((quantumCurve γ p.1 p.2).η v)))) ∧
    quantumCurve γ (push f u p).1 (push f u p).2 = retime (quantumCurve γ p.1 p.2) θ ∧
    ∀ t, atRoot γ (push f u p) t = atRoot γ p (θ t) := by
  have := cone_prob hγ
  have := MoT.Pf.S17_N17_3b.curve_prob hγ
  have hA : ∀ᵐ p ∂pairLaw γ, AreaReadings γ (restrictField deletedPlane p.1) :=
    (Measure.quasiMeasurePreserving_fst (μ := coneField γ (4 - γ ^ 2)) (ν := curveLaw γ)).ae
      ((MoT.GEN.ae_cone_area hγ (weight_pos hγ)).mono fun h hh => hh.1)
  filter_upwards [hA, MoT.Pf.S17_N17_3.quantum_clock γ hγ _ _ _ (coupled_pair hγ), coupled_timed hγ (coupled_pair hγ)]
    with p h1 h2 h3 f u
  obtain ⟨hmt, hprop, -, -, -, τ, -, hτ0, hτ⟩ := h2
  obtain ⟨hc, σ, h0, hσ⟩ := h3
  have hfc : Continuous fun z => u * f z := continuous_const.mul f.contDiff.continuous
  have hfs : HasCompactSupport fun z => u * f z := f.hasCompactSupport.mul_left
  obtain ⟨θ, hθ0, hθ, hθe⟩ := MoT.Pf.S17_N17W.clock_withDensity γ (planeArea γ p.1) (quantumCurve γ p.1 p.2) τ hτ0 hprop.1 hmt _ hfc hfs
  have hq : quantumCurve γ (push f u p).1 (push f u p).2 = retime (quantumCurve γ p.1 p.2) θ := by
    show clocked (planeArea γ (p.1 + regular ⊤ (fun z => u * f z))) p.2 = _
    rw [MoT.Pf.S17_N17W.planeArea_add γ p.1 h1 _ hfc hfs, ← hθe, ← hτ]
  refine ⟨θ, hθ0, hθ, hq, fun t => ?_⟩
  show clocked volume (reroot (quantumCurve γ (push f u p).1 (push f u p).2) t) =
    clocked volume (reroot (quantumCurve γ p.1 p.2) (θ t))
  rw [hq, hσ, (clocked_reroot hc σ (θ t)).2]
  exact (clocked_reroot hc (θ.trans σ) t).2

/-- The null event at the time `t`, where the curve has seen the bump. -/
theorem dip_null {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (t : ℝ) {N : Set Contour} (hNm : MeasurableSet N) (hN : ∀ᵐ c ∂curveLaw γ, c ∈ N)
    {f : PlaneTest} (hf : Dip f) :
    ∀ᵐ p ∂pairLaw γ, ¬(atRoot γ p t ∉ N ∧ Sees f t (quantumCurve γ p.1 p.2)) := by
  have := pair_prob hγ
  have hfc : Continuous f := f.contDiff.continuous
  have hA : AEMeasurable (fun p => atRoot γ p t) (pairLaw γ) := aemeas_atRoot hγ (coupled_pair hγ) aemeasurable_const
  set A := hA.mk _ with hAd
  set q := (meas_curve hγ).mk _ with hq
  have hqm : Measurable q := (meas_curve hγ).measurable_mk
  -- a Borel version of the event
  set S : Set (PlaneField × Contour) := {p | A p ∉ N ∧ Sees f t (q p)} with hS
  have hSm : MeasurableSet S := by
    have h1 : MeasurableSet {p | Sees f t (q p)} := by
      have : {p | Sees f t (q p)} = ⋃ r : ℚ, {p | Btw t r ∧ f ((q p).η r) < 0} := by ext p; simp [Sees]
      rw [this]
      refine MeasurableSet.iUnion fun r => (MeasurableSet.const _).inter ?_
      exact measurableSet_lt (hfc.measurable.comp ((meas_eval _).comp hqm)) measurable_const
    exact (hNm.preimage hA.measurable_mk).compl.inter h1
  obtain ⟨Z, hZ, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hA.ae_eq_mk.and (meas_curve hγ).ae_eq_mk))
  have hout : ∀ p ∉ Z, atRoot γ p t = A p ∧ quantumCurve γ p.1 p.2 = q p := fun p hp => by
    by_contra hc; exact hp (hZ hc)
  have hZae : ∀ᵐ p ∂pairLaw γ, p ∉ Z := measure_eq_zero_iff_ae_notMem.1 hZ0
  -- the moved samples avoid the exceptional set
  have hZu : ∀ᵐ p ∂pairLaw γ, ∀ᵐ u : ℝ, u ∈ Ioo (0 : ℝ) 1 → push f u p ∉ Z := by
    refine (Measure.ae_ae_comm (μ := pairLaw γ) (ν := (volume : Measure ℝ)) (p := fun p u => u ∈ Ioo (0 : ℝ) 1 → push f u p ∉ Z) ?_).2 ?_
    · have h1 : MeasurableSet {x : (PlaneField × Contour) × ℝ | x.2 ∈ Ioo (0 : ℝ) 1} := measurableSet_Ioo.preimage measurable_snd
      have h2 : MeasurableSet {x : (PlaneField × Contour) × ℝ | push f x.2 x.1 ∉ Z} :=
        (hZm.preimage ((meas_push f).comp measurable_swap)).compl
      have e : {x : (PlaneField × Contour) × ℝ | x.2 ∈ Ioo (0 : ℝ) 1 → push f x.2 x.1 ∉ Z} =
          {x | x.2 ∈ Ioo (0 : ℝ) 1}ᶜ ∪ {x | push f x.2 x.1 ∉ Z} := by
        ext x; exact imp_iff_not_or
      rw [e]; exact h1.compl.union h2
    · refine Eventually.of_forall fun u => ?_
      by_cases hu : u ∈ Ioo (0 : ℝ) 1
      · have hm : Measurable (push f u) := (meas_push f).comp (measurable_const.prodMk measurable_id)
        exact (ae_of_ae_map (p := fun p => p ∉ Z) hm.aemeasurable ((push_ac hγ hf hu.1.le).ae_le hZae)).mono fun p hp _ => hp
      · exact Eventually.of_forall fun p h => absurd h hu
  obtain ⟨C, hC⟩ := f.hasCompactSupport.exists_bound_of_continuous hfc
  have hCb : ∀ z, -C ≤ f z := fun z => (abs_le.1 (hC z)).1
  -- for almost every bump the moved sample avoids the event
  have hav : ∀ᵐ p ∂pairLaw γ, ∀ᵐ u : ℝ, u ∈ Ioo (0 : ℝ) 1 → push f u p ∉ S := by
    filter_upwards [hZu, ae_push hγ, ae_times hγ hNm hN, coupled_timed' hγ (coupled_pair hγ)] with p h1 h2 h3 h4
    choose θ hθ0 hθ hθq hθr using h2 f
    have hcont : Continuous (quantumCurve γ p.1 p.2).η := h4.gd.1.1
    by_cases hs : Sees f t (quantumCurve γ p.1 p.2)
    · have h5 := null_times' hcont hfc hCb hf.nonpos hγ.1 hs (θ := fun u => θ u t)
        (fun u _ => by rw [← hθ]; exact (θ u).symm_apply_apply t) (ae_iff.1 h3)
      filter_upwards [h1, measure_eq_zero_iff_ae_notMem.1 h5] with u h6 h7 hu hmem
      refine h7 ⟨hu, ?_⟩
      show atRoot γ p (θ u t) ∉ N
      rw [← hθr, (hout _ (h6 hu)).1]
      exact hmem.1
    · filter_upwards [h1] with u h6 hu hmem
      refine hs (sees_of_retime hcont hfc hf.nonpos (hθ0 u) (hθ u) ?_)
      rw [← hθq, (hout _ (h6 hu)).2]
      exact hmem.2
  have hav' : ∀ᵐ u : ℝ, u ∈ Ioo (0 : ℝ) 1 → (pairLaw γ).map (push f u) S = 0 := by
    have h1 : ∀ᵐ u : ℝ, ∀ᵐ p ∂pairLaw γ, u ∈ Ioo (0 : ℝ) 1 → push f u p ∉ S := by
      refine (Measure.ae_ae_comm (μ := pairLaw γ) (ν := (volume : Measure ℝ)) (p := fun p u => u ∈ Ioo (0 : ℝ) 1 → push f u p ∉ S) ?_).1 hav
      have e : {x : (PlaneField × Contour) × ℝ | x.2 ∈ Ioo (0 : ℝ) 1 → push f x.2 x.1 ∉ S} =
          {x | x.2 ∈ Ioo (0 : ℝ) 1}ᶜ ∪ {x | push f x.2 x.1 ∉ S} := by
        ext x; exact imp_iff_not_or
      rw [e]
      exact (measurableSet_Ioo.preimage measurable_snd).compl.union (hSm.preimage ((meas_push f).comp measurable_swap)).compl
    filter_upwards [h1] with u h2 hu
    have hm : Measurable (push f u) := (meas_push f).comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hm hSm]
    exact measure_eq_zero_iff_ae_notMem.2 (h2.mono fun p hp => hp hu)
  -- small bumps
  have hS0 : pairLaw γ S = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), gap γ f u < ε := (gap_tendsto hγ hf).eventually (gt_mem_nhds (by exact_mod_cast hε))
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    have h3 : volume (Ioo (0 : ℝ) (min δ 1)) ≠ 0 := by
      rw [Real.volume_Ioo, sub_zero]; exact (ENNReal.ofReal_pos.2 (lt_min hδ one_pos)).ne'
    obtain ⟨u, hu, h4⟩ : ∃ u ∈ Ioo (0 : ℝ) (min δ 1), u ∈ Ioo (0 : ℝ) 1 → (pairLaw γ).map (push f u) S = 0 := by
      by_contra hc
      push Not at hc
      exact h3 (measure_mono_null (fun u hu => by
        show ¬_
        intro h; exact (hc u hu).2 (h (hc u hu).1)) (ae_iff.1 hav'))
    have h5 := pair_le hγ f u hSm
    rw [h4 ⟨hu.1, hu.2.trans_le (min_le_right _ _)⟩, zero_add] at h5
    rw [zero_add]
    refine h5.trans ?_
    have h6 : gap γ f u < ε := h2 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]; exact hu.2.trans_le (min_le_left _ _))
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal h6.le
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS0, hZae] with p h1 h2 h3
  rw [(hout p h2).1, (hout p h2).2] at h3
  exact h1 h3

/-- The curve leaves the origin and the unit circle before the time `t`. -/
theorem exists_off {c a : Contour} {σ : ℝ ≃o ℝ} (ha : a.atArea) (hc : c = retime a σ) {t : ℝ} (ht : t ≠ 0) :
    ∃ r : ℚ, Btw t r ∧ c.η r ∈ offCircle := by
  have hcont : Continuous c.η := by rw [hc]; exact ha.1.1.comp σ.continuous
  have hO : IsOpen offCircle := (isOpen_ne).inter (isOpen_ne_fun continuous_norm continuous_const)
  have hnull : volume (offCircleᶜ) = 0 := by
    have e : offCircleᶜ ⊆ {0} ∪ Metric.sphere (0 : ℂ) 1 := fun z hz => by
      by_cases h0 : z = 0
      · exact Or.inl h0
      · refine Or.inr (mem_sphere_zero_iff_norm.2 ?_)
        by_contra h1; exact hz ⟨h0, h1⟩
    exact measure_mono_null e (measure_union_null (measure_singleton _) (Measure.addHaar_sphere _ _ _))
  have key : ∀ x y : ℝ, x < y → ∃ r : ℚ, (x < r ∧ (r : ℝ) < y) ∧ c.η r ∈ offCircle := fun x y hxy => by
    have h1 : volume (c.interval x y) ≠ 0 := by
      rw [hc, interval_retime, ha.2.2 _ _ (σ.monotone hxy.le)]
      exact (ENNReal.ofReal_pos.2 (sub_pos.2 (σ.strictMono hxy))).ne'
    obtain ⟨v, hv, hvO⟩ : ∃ v ∈ Icc x y, c.η v ∈ offCircle := by
      by_contra hcon
      push Not at hcon
      exact h1 (measure_mono_null (by rintro _ ⟨v, hv, rfl⟩; exact hcon v hv) hnull)
    rw [← closure_Ioo hxy.ne] at hv
    obtain ⟨w, hw⟩ := mem_closure_iff.1 hv _ (hO.preimage hcont) hvO
    obtain ⟨_, h2, r, rfl⟩ := Rat.isDenseEmbedding_coe_real.dense.inter_open_nonempty _ ((hO.preimage hcont).inter isOpen_Ioo) ⟨w, hw⟩
    exact ⟨r, h2.2, h2.1⟩
  rcases lt_or_gt_of_ne ht with h | h
  · obtain ⟨r, h1, h2⟩ := key t 0 h
    exact ⟨r, Or.inr h1, h2⟩
  · obtain ⟨r, h1, h2⟩ := key 0 t h
    exact ⟨r, Or.inl h1, h2⟩

/-- **The curve at a fixed quantum time.** -/
theorem ae_fixed {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (t : ℝ) {N : Set Contour} (hNm : MeasurableSet N) (hN : ∀ᵐ c ∂curveLaw γ, c ∈ N) :
    ∀ᵐ p ∂pairLaw γ, atRoot γ p t ∈ N := by
  rcases eq_or_ne t 0 with rfl | ht
  · have h1 := ae_of_ae_map (p := fun c => c ∈ N) (coupled_pair hγ).curve.1 (by rw [(coupled_pair hγ).curve.2]; exact hN)
    filter_upwards [h1, coupled_timed hγ (coupled_pair hγ), MoT.Pf.S17_N17_3.quantum_clock γ hγ _ _ _ (coupled_pair hγ)] with p h2 h3 h4
    obtain ⟨hc, σ, h0, hσ⟩ := h3
    show clocked volume (reroot (quantumCurve γ p.1 p.2) 0) ∈ N
    rw [reroot_zero h4.2.2.2.2.1, hσ, clocked_retime hc h0]
    exact h2
  have h1 : ∀ j : (ℚ × ℚ) × ℚ, ∀ᵐ p ∂pairLaw γ, 0 < j.2 → Metric.closedBall (⟨j.1.1, j.1.2⟩ : ℂ) (2 * j.2) ⊆ offCircle →
      atRoot γ p t ∉ N → ¬∃ r : ℚ, Btw t r ∧ (quantumCurve γ p.1 p.2).η r ∈ Metric.ball (⟨j.1.1, j.1.2⟩ : ℂ) j.2 := fun j => by
    by_cases hj : 0 < j.2 ∧ Metric.closedBall (⟨j.1.1, j.1.2⟩ : ℂ) (2 * j.2) ⊆ offCircle
    · obtain ⟨f, hf, hneg⟩ := exists_dip (by exact_mod_cast hj.1) hj.2
      filter_upwards [dip_null hγ t hNm hN hf] with p hp _ _ h2 h3
      obtain ⟨r, h4, h5⟩ := h3
      exact hp ⟨h2, r, h4, hneg _ h5⟩
    · exact Eventually.of_forall fun p h2 h3 => absurd ⟨h2, h3⟩ hj
  filter_upwards [ae_all_iff.2 h1, coupled_timed hγ (coupled_pair hγ)] with p h2 h3
  obtain ⟨hc, σ, -, hσ⟩ := h3
  by_contra hbad
  obtain ⟨r, h4, h5⟩ := exists_off hc hσ ht
  have hO : IsOpen offCircle := (isOpen_ne).inter (isOpen_ne_fun continuous_norm continuous_const)
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hO _ h5
  obtain ⟨ρ, hρ0, hρ⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 3 by positivity)
  have hdense : DenseRange fun q : ℚ × ℚ => (⟨q.1, q.2⟩ : ℂ) := by
    have h : DenseRange fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ)) := Rat.denseRange_cast.prodMap Rat.denseRange_cast
    exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp h Complex.equivRealProdCLM.symm.continuous
  obtain ⟨q, hq⟩ := hdense.exists_dist_lt ((quantumCurve γ p.1 p.2).η r) hρ0
  refine h2 (q, ρ) (by exact_mod_cast hρ0) (fun w hw => hsub ?_) hbad ⟨r, h4, hq⟩
  have h6 : dist w (⟨q.1, q.2⟩ : ℂ) ≤ 2 * ρ := hw
  have h7 := dist_triangle_right w ((quantumCurve γ p.1 p.2).η r) (⟨q.1, q.2⟩ : ℂ)
  rw [Metric.mem_ball]
  linarith

theorem n17_6_curve (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (τ : Ω → ℝ) (hτ : AEMeasurable τ P) (hi : IndepFun τ (fun x => (h x, ξ x)) P)
    (N : Contour → Prop) (hN : ∀ᵐ c ∂curveLaw γ, N c) :
    ∀ᵐ x ∂P, N (clocked volume (reroot (quantumCurve γ (h x) (ξ x)) (τ x))) := by
  have := hC.prob
  have := pair_prob hγ
  obtain ⟨Z, hZ, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.1 hN)
  have hN0 : ∀ᵐ c ∂curveLaw γ, c ∈ Zᶜ := measure_eq_zero_iff_ae_notMem.1 hZ0
  have hin : ∀ c ∈ Zᶜ, N c := fun c hc => by by_contra h; exact hc (hZ h)
  have hlaw := pair_law hC
  have hm := aemeas_atRoot hγ hC hτ
  -- on the product of the law of the time and the law of the pair
  have : IsProbabilityMeasure (P.map τ) := inferInstance
  have hCp : Coupled γ ((P.map τ).prod (pairLaw γ)) (fun w => w.2.1) fun w => w.2.2 :=
    coupled_of_law hγ ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩
  have hmp := aemeas_atRoot hγ hCp measurable_fst.aemeasurable
  have h1 : ∀ᵐ w ∂(P.map τ).prod (pairLaw γ), atRoot γ w.2 w.1 ∈ Zᶜ := by
    have h2 : MeasurableSet {w : ℝ × (PlaneField × Contour) | hmp.mk _ w ∈ Z} := hZm.preimage hmp.measurable_mk
    have h3 : ((P.map τ).prod (pairLaw γ)) {w | hmp.mk _ w ∈ Z} = 0 := by
      refine (Measure.measure_prod_null h2).2 ?_
      filter_upwards [Measure.ae_ae_of_ae_prod hmp.ae_eq_mk] with t ht
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [ht, ae_fixed hγ t hZm.compl hN0] with p h4 h5 h6
      have h7 : hmp.mk _ (t, p) ∈ Z := h6
      rw [← h4] at h7
      exact h5 h7
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3, hmp.ae_eq_mk] with w h4 h5
    show atRoot γ w.2 w.1 ∉ Z
    intro h6
    refine h4 ?_
    show hmp.mk _ w ∈ Z
    rw [← h5]; exact h6
  have hj : P.map (fun x => (τ x, (h x, ξ x))) = (P.map τ).prod (pairLaw γ) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hτ hlaw.1).1 hi, hlaw.2]
  have h2 := ae_of_ae_map (p := fun w : ℝ × (PlaneField × Contour) => atRoot γ w.2 w.1 ∈ Zᶜ) (hτ.prodMk hlaw.1) (by rw [hj]; exact h1)
  exact h2.mono fun x hx => hin _ hx

end MoT.S17BR
