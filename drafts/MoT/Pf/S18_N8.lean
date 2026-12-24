import MoT.Pf.S18_N8b
import MoT.Pf.S17_N17W
import MoT.Pf.S17_N7b
import MoT.Pf.S17_N17_3

/-!
# 18.N18.8: each walk from a mark or a typical time is locally injective inside `(0, 1)`

The walk at quantum time `t` is the walk, translated, of the area-parametrized curve seen from the area time of `t`. Under the
law of the curve this is locally injective at its start, at the first visit of each fixed point, and, by Fubini, from the
first visit of almost every point of the quantum area (`S18_N8b`); so only a null set of quantum times is bad, which settles
almost every tuple of times and the marks. For a fixed time `T ≠ 0`, a small bump of the field, supported where the curve has
already been before time `T`, moves the point visited at time `T` along the curve; the good set of points is of full area, so
the bad values of the size of the bump are a null set (`null_shift`); absolute continuity of the shifted field then gives the
statement at `T` itself.

Reductions, open statements used: `MoT.Sfc.quantum_clock` (17.N17.3), `MoT.ae_cone_area`, `MoT.Anc.anc_3_1` (the area
is a Borel function of the field, through `S17_N7.measurable_planeArea`) and `MoT.Anc.anc_3_text_shift` (through
`S17_N17W.ac_shift`, the absolute continuity of 17.N17.W).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_N8

open IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_2Fin IGBlueprint.Lib.N32_3Fin
open MoT MoT.Sfc

/-! ### Countably many bumps -/

/-- The plane without the origin and the unit circle. -/
def off : Set ℂ := {z : ℂ | z ≠ 0 ∧ ‖z‖ ≠ 1}

theorem isOpen_off : IsOpen off := isOpen_ne.inter (isOpen_ne_fun continuous_norm continuous_const)

theorem volume_off_compl : volume offᶜ = 0 := by
  have h : offᶜ ⊆ {0} ∪ Metric.sphere (0 : ℂ) 1 := fun z hz => by
    by_cases h0 : z = 0
    · exact Or.inl h0
    · refine Or.inr (mem_sphere_zero_iff_norm.2 ?_)
      by_contra h1
      exact hz ⟨h0, h1⟩
  exact measure_mono_null h (measure_union_null (measure_singleton _) (Measure.addHaar_sphere volume 0 1))

theorem exists_bumps : ∃ (ι : Type) (_ : Countable ι) (f : ι → PlaneTest), (∀ k z, 0 ≤ f k z) ∧
    (∀ k, tsupport (f k) ⊆ off) ∧ ∀ z ∈ off, ∃ k, 0 < f k z := by
  set ι : Type := {k : ℕ × ℕ // Metric.closedBall (TopologicalSpace.denseSeq ℂ k.1) (1 / ((k.2 : ℝ) + 1)) ⊆ off}
  have hρ : ∀ m : ℕ, (0 : ℝ) < 1 / ((m : ℝ) + 1) := fun m => by positivity
  set b : ∀ k : ι, ContDiffBump (TopologicalSpace.denseSeq ℂ k.1.1) := fun k =>
    ⟨1 / ((k.1.2 : ℝ) + 1) / 2, 1 / ((k.1.2 : ℝ) + 1), by have := hρ k.1.2; linarith,
      by have := hρ k.1.2; linarith⟩ with hb
  set f : ι → PlaneTest := fun k => ⟨b k, (b k).contDiff, (b k).hasCompactSupport, fun _ _ => trivial⟩ with hf
  refine ⟨ι, inferInstance, f, fun k z => (b k).nonneg, fun k => ?_, fun z hz => ?_⟩
  · change tsupport (b k) ⊆ off
    rw [(b k).tsupport_eq]
    exact k.2
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_off z hz
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by linarith)
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z (show 0 < 1 / ((m : ℝ) + 1) / 2 by
      have := hρ m; linarith)
    have hsub : Metric.closedBall (TopologicalSpace.denseSeq ℂ n) (1 / ((m : ℝ) + 1)) ⊆ off := fun w hw => by
      refine hball ?_
      rw [Metric.mem_closedBall] at hw
      rw [Metric.mem_ball]
      have h1 := dist_triangle w (TopologicalSpace.denseSeq ℂ n) z
      rw [dist_comm] at hn
      have := hρ m
      linarith
    refine ⟨⟨(n, m), hsub⟩, ?_⟩
    change 0 < b ⟨(n, m), hsub⟩ z
    rw [(b _).one_of_mem_closedBall (Metric.mem_closedBall.2 hn.le)]
    exact one_pos

/-! ### What holds for almost every pair -/

/-- The properties of a pair (field, contour) which are used. -/
structure Facts (γ : ℝ) (g : PlaneField) (c : Contour) : Prop where
  md : c ∈ S17_N17_2.Md
  time : MeasureTime (planeArea γ g) (quantumCurve γ g c)
  clk : ∃ τ : ℝ ≃o ℝ, (∀ t, τ t = clock (planeArea γ g) c t) ∧ τ 0 = 0 ∧ c = retime (quantumCurve γ g c) τ
  area : AreaReadings γ (restrictField deletedPlane g)
  null : planeArea γ g (Prod.mk c ⁻¹' Bad γ) = 0

theorem Facts.cont {γ : ℝ} {g : PlaneField} {c : Contour} (h : Facts γ g c) : Continuous c.η := h.md.1.1.1.1

theorem Facts.cont_q {γ : ℝ} {g : PlaneField} {c : Contour} (h : Facts γ g c) : Continuous (quantumCurve γ g c).η := by
  obtain ⟨τ, hτ, -, -⟩ := h.clk
  rw [S17_N7.quantumCurve_eq τ hτ]
  exact h.cont.comp τ.symm.continuous

/-- Only a null set of quantum times is at a bad point. -/
theorem Facts.null_times {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {g : PlaneField} {c : Contour} (h : Facts γ g c) :
    volume ((quantumCurve γ g c).η ⁻¹' (Prod.mk c ⁻¹' (Bad γ ∪ Tw))) = 0 := by
  have hm : MeasurableSet (Prod.mk c ⁻¹' (Bad γ ∪ Tw)) :=
    ((measurableSet_bad hγ).union measurableSet_tw).preimage measurable_prodMk_left
  refine time_null (planeArea γ g) _ h.cont_q h.time hm ?_
  rw [preimage_union, tw_section h.cont]
  refine measure_union_null h.null ?_
  obtain ⟨τ, -, -, hc⟩ := h.clk
  have e : c.η = (retime (quantumCurve γ g c) τ).η := congrArg Contour.η hc
  rw [e]
  exact twice_null _ _ h.cont_q h.time τ

/-! ### A fixed time other than zero -/

theorem clock_density (γ : ℝ) (μ : Measure ℂ) (a : Contour) (ha : Continuous a.η) (hμ : MeasureTime μ a)
    (f : ℂ → ℝ) (hf : Continuous f) (s : ℝ) :
    clock (μ.withDensity fun z => ENNReal.ofReal (Real.exp (γ * f z))) a s =
      ∫ v in (0 : ℝ)..s, Real.exp (γ * f (a.η v)) := by
  have hw : Continuous fun z => Real.exp (γ * f z) := Real.continuous_exp.comp (continuous_const.mul hf)
  have key : ∀ u v : ℝ, u ≤ v →
      ((μ.withDensity fun z => ENNReal.ofReal (Real.exp (γ * f z))) (a.η '' Icc u v)).toReal =
        ∫ x in u..v, Real.exp (γ * f (a.η x)) := fun u v huv => by
    rw [withDensity_apply _ (isCompact_Icc.image ha).measurableSet,
      ← S17_N17W.integral_interval μ a ha hμ _ hw u v huv,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => (Real.exp_pos _).le) hw.aestronglyMeasurable]
  unfold clock Contour.interval
  split_ifs with h
  · exact key 0 s h
  · rw [key s 0 (not_le.1 h).le, ← intervalIntegral.integral_symm]

/-- A curve in area time leaves the origin and the unit circle between any two times. -/
theorem exists_rat_off (c : Contour) (hc : Continuous c.η) (hA : c.areaTime) {a b : ℝ} (hab : a < b) :
    ∃ r : ℚ, (r : ℝ) ∈ Ioo a b ∧ c.η r ∈ off := by
  obtain ⟨t, ht, hoff⟩ : ∃ t ∈ Icc ((2 * a + b) / 3) ((a + 2 * b) / 3), c.η t ∈ off := by
    by_contra h
    have hsub : c.η '' Icc ((2 * a + b) / 3) ((a + 2 * b) / 3) ⊆ offᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hoff
      exact h ⟨t, ht, hoff⟩
    have h0 := measure_mono_null hsub volume_off_compl
    have h1 := hA ((2 * a + b) / 3) ((a + 2 * b) / 3) (by linarith)
    unfold Contour.interval at h1
    rw [h1, ENNReal.ofReal_eq_zero] at h0
    linarith
  have ho : IsOpen (c.η ⁻¹' off ∩ Ioo a b) := (isOpen_off.preimage hc).inter isOpen_Ioo
  obtain ⟨r, hr⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨t, hoff, by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨r, hr.2, hr.1⟩

/-- A clock value beyond `r`, on the side of `T`, puts a bad point at time `T`. -/
def Ev (γ T : ℝ) (f : PlaneTest) (r : ℚ) : Set (PlaneField × Contour) :=
  {p | p.2 ∈ S17_N17_2.Md ∧ S17_N7.Good γ p.1 p.2 ∧
    (if 0 < T then 0 < (r : ℝ) ∧ S17_N7.qclock (planeArea γ p.1) (fun q => p.2.η q) r < T
      else (r : ℝ) < 0 ∧ T < S17_N7.qclock (planeArea γ p.1) (fun q => p.2.η q) r) ∧
    0 < f (p.2.η r) ∧ (p.2, (S17_N7.qc γ p.1 p.2).η T) ∈ Bad γ ∪ Tw}

theorem measurableSet_ev {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (T : ℝ) (f : PlaneTest) (r : ℚ) :
    MeasurableSet (Ev γ T f r) := by
  have mq : Measurable fun p : PlaneField × Contour =>
      S17_N7.qclock (planeArea γ p.1) (fun q => p.2.η q) r :=
    S17_N7.measurable_qclock hγ (Prod.fst : PlaneField × Contour → PlaneField) measurable_fst
      (fun (p : PlaneField × Contour) (q : ℚ) => p.2.η (q : ℝ))
      (fun q : ℚ => (meas_eval (q : ℝ)).comp measurable_snd) r
  refine (S17_N17_2.meas_md.preimage measurable_snd).inter
    ((S17_N7.measurableSet_good hγ Prod.fst Prod.snd measurable_fst measurable_snd).inter
      (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)))
  · have e : {p : PlaneField × Contour |
          if 0 < T then 0 < (r : ℝ) ∧ S17_N7.qclock (planeArea γ p.1) (fun q => p.2.η q) r < T
          else (r : ℝ) < 0 ∧ T < S17_N7.qclock (planeArea γ p.1) (fun q => p.2.η q) r} =
        if 0 < T then {p : PlaneField × Contour | 0 < (r : ℝ)} ∩
            {p | S17_N7.qclock (planeArea γ p.1) (fun q => p.2.η q) r < T}
          else {p : PlaneField × Contour | (r : ℝ) < 0} ∩
            {p | T < S17_N7.qclock (planeArea γ p.1) (fun q => p.2.η q) r} := by
      split_ifs <;> rfl
    change MeasurableSet {p : PlaneField × Contour |
      if 0 < T then 0 < (r : ℝ) ∧ S17_N7.qclock (planeArea γ p.1) (fun q => p.2.η q) r < T
      else (r : ℝ) < 0 ∧ T < S17_N7.qclock (planeArea γ p.1) (fun q => p.2.η q) r}
    rw [e]
    refine MeasurableSet.ite' (fun _ => ?_) fun _ => ?_
    · exact (MeasurableSet.const _).inter (measurableSet_lt mq measurable_const)
    · exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const mq)
  · exact measurableSet_lt measurable_const
      (f.contDiff.continuous.measurable.comp ((meas_eval (r : ℝ)).comp measurable_snd))
  · exact ((measurableSet_bad hγ).union measurableSet_tw).preimage (measurable_snd.prodMk
      (S17_N7.measurable_qc_eval hγ Prod.fst Prod.snd measurable_fst measurable_snd (fun _ => T) measurable_const))

theorem regular_smul (f : PlaneTest) (u : ℝ) (φ : PlaneTest) :
    regular ⊤ (fun z => u * f z) φ = u * ∫ z, f z * φ z := by
  have hc : Continuous fun z => u * f z := continuous_const.mul f.contDiff.continuous
  rw [Lib.N25_2.regular_apply (hc.locallyIntegrable.locallyIntegrableOn _), ← integral_const_mul]
  simp only [mul_assoc]

theorem measurable_shift (f : PlaneTest) :
    Measurable fun q : ℝ × PlaneField => q.2 + regular ⊤ (fun z => q.1 * f z) := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have e : (fun q : ℝ × PlaneField => (q.2 + regular ⊤ (fun z => q.1 * f z)) φ) =
      fun q => q.2 φ + q.1 * ∫ z, f z * φ z := funext fun q => by
    show q.2 φ + regular ⊤ (fun z => q.1 * f z) φ = _
    rw [regular_smul]
  rw [e]
  exact ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).add (measurable_fst.mul_const _)

/-- For a fixed contour the event has probability zero. -/
theorem ev_null {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (T : ℝ) (f : PlaneTest) (hf0 : ∀ z, 0 ≤ f z)
    (hfs : tsupport f ⊆ off) (r : ℚ) (c : Contour) (hg : ∀ᵐ g ∂coneField γ (4 - γ ^ 2), Facts γ g c)
    [IsProbabilityMeasure (coneField γ (4 - γ ^ 2))] :
    coneField γ (4 - γ ^ 2) ((fun g => (g, c)) ⁻¹' Ev γ T f r) = 0 := by
  set μ := coneField γ (4 - γ ^ 2) with hμ
  set A : Set PlaneField := (fun g => (g, c)) ⁻¹' Ev γ T f r with hA
  have mA : MeasurableSet A := (measurableSet_ev hγ T f r).preimage measurable_prodMk_right
  have mS := mA.preimage (measurable_shift f)
  obtain ⟨M, hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.contDiff.continuous
  have h1 : ∀ᵐ g ∂μ, (volume.restrict (Ioc (0 : ℝ) 1))
      ((fun u => (u, g)) ⁻¹' ((fun q : ℝ × PlaneField => q.2 + regular ⊤ (fun z => q.1 * f z)) ⁻¹' A)) = 0 := by
    filter_upwards [hg] with g hF
    rw [Measure.restrict_apply (mS.preimage measurable_prodMk_right)]
    by_cases hne : ∃ u : ℝ, g + regular ⊤ (fun z => u * f z) ∈ A
    swap
    · refine measure_mono_null (fun u hu => ?_) (measure_empty (μ := volume))
      exact (hne ⟨u, hu.1⟩).elim
    obtain ⟨u₀, -, -, hside₀, hf₀, -⟩ := hne
    obtain ⟨τ, hτ, hτ0, hc⟩ := hF.clk
    have hZ := hF.null_times hγ
    have hηc := hF.cont_q
    have htime := hF.time
    have hcont := hF.cont
    generalize quantumCurve γ g c = η at hc hZ hηc htime
    have hcu : ∀ u : ℝ, Continuous fun z => u * f z := fun u => continuous_const.mul f.contDiff.continuous
    have hcs : ∀ u : ℝ, HasCompactSupport fun z => u * f z := fun u => f.hasCompactSupport.mul_left
    choose τ' _ hsymm _ using fun u : ℝ =>
      S17_N17W.clock_withDensity γ (planeArea γ g) η τ hτ0 hηc htime (fun z => u * f z) (hcu u) (hcs u)
    have hρ : ∀ u t : ℝ, (τ' u).symm (τ t) = clock (planeArea γ (g + regular ⊤ (fun z => u * f z))) c t := by
      intro u t
      rw [S17_N17W.planeArea_add γ g hF.area _ (hcu u) (hcs u), hsymm,
        ← clock_density γ (planeArea γ g) η hηc htime _ (hcu u), ← clock_retime _ η τ hτ0, ← hc]
    have hcr : c.η r = η.η (τ r) := congrFun (congrArg Contour.η hc) r
    have hr : if 0 < T then 0 < τ r else τ r < 0 := by
      split_ifs at hside₀ ⊢ with h
      · rw [← hτ0]; exact τ.strictMono hside₀.1
      · rw [← hτ0]; exact τ.strictMono hside₀.1
    refine measure_mono_null ?_ (null_shift (γ := γ) (M := M) (T := T) (r := τ r) hγ.1
      (φ := fun x => f (η.η x)) (f.contDiff.continuous.comp hηc) (fun x => hf0 _)
      (fun x => le_trans (le_abs_self _) (hM _)) hZ (hcr ▸ hf₀) hr (fun u => τ' u T)
      (fun u _ => (hsymm u _).symm.trans ((τ' u).symm_apply_apply T)))
    rintro u ⟨hu, huI⟩
    obtain ⟨-, hgood, hside, -, hbad⟩ := hu
    set ρ : ℝ ≃o ℝ := τ.trans (τ' u).symm with hρdef
    have hρ' : ∀ t, ρ t = clock (planeArea γ (g + regular ⊤ (fun z => u * f z))) c t := fun t => hρ u t
    have hq : S17_N7.qclock (planeArea γ (g + regular ⊤ (fun z => u * f z))) (fun q => c.η q) r =
        (τ' u).symm (τ r) := by
      rw [S17_N7.qclock_eq _ c hcont, hρ]
    have hv : (S17_N7.qc γ (g + regular ⊤ (fun z => u * f z)) c).η T = η.η (τ' u T) := by
      rw [S17_N7.qc_good hgood, S17_N7.quantumCurve_eq ρ hρ']
      show c.η (ρ.symm T) = _
      have : c.η (ρ.symm T) = η.η (τ (ρ.symm T)) := congrFun (congrArg Contour.η hc) _
      rw [this]
      exact congrArg η.η (τ.apply_symm_apply _)
    refine ⟨⟨huI.1.le, huI.2⟩, ?_, ?_⟩
    · change (if 0 < T then 0 < (r : ℝ) ∧ S17_N7.qclock _ _ r < T else (r : ℝ) < 0 ∧ T < S17_N7.qclock _ _ r) at hside
      rw [hq] at hside
      split_ifs at hside ⊢ with h
      · exact (τ' u).symm_apply_lt.1 hside.2
      · exact (τ' u).lt_symm_apply.1 hside.2
    · change (c, _) ∈ Bad γ ∪ Tw at hbad
      rw [hv] at hbad
      exact hbad
  have h2 : ((volume.restrict (Ioc (0 : ℝ) 1)).prod μ)
      ((fun q : ℝ × PlaneField => q.2 + regular ⊤ (fun z => q.1 * f z)) ⁻¹' A) = 0 := by
    rw [Measure.prod_apply_symm mS, lintegral_congr_ae h1, lintegral_zero]
  have h3 := (Measure.measure_prod_null mS).1 h2
  have : (ae (volume.restrict (Ioc (0 : ℝ) 1))).NeBot := ae_restrict_neBot.2 (by simp)
  obtain ⟨u, huI, hu⟩ := ((ae_restrict_mem measurableSet_Ioc).and h3).exists
  -- undo the shift by absolute continuity
  set f' : PlaneTest := ⟨fun z => -u * f z, contDiff_const.mul f.contDiff, f.hasCompactSupport.mul_left,
    fun _ _ => trivial⟩ with hf'
  have hsup : tsupport f' ⊆ off :=
    (closure_mono (Function.support_mul_subset_right (fun _ => -u) (f : ℂ → ℝ))).trans hfs
  have hac := S17_N17W.ac_shift γ (4 - γ ^ 2) hγ (by nlinarith [hγ.1, hγ.2]) f' hsup fun s _ => by
    have h := intervalIntegral.integral_nonneg (a := 0) (b := 2 * π) (μ := volume)
      (f := fun θ => u * f (circleMap 0 s θ)) (by positivity) fun θ _ => mul_nonneg huI.1.le (hf0 _)
    have e : (fun θ => f' (circleMap 0 s θ)) = fun θ => -(u * f (circleMap 0 s θ)) :=
      funext fun θ => neg_mul _ _
    rw [e, intervalIntegral.integral_neg]
    linarith
  set B : Set PlaneField := Prod.mk u ⁻¹' ((fun q : ℝ × PlaneField => q.2 + regular ⊤ (fun z => q.1 * f z)) ⁻¹' A)
    with hB
  have mB : MeasurableSet B := mS.preimage measurable_prodMk_left
  have mshift : Measurable fun g : PlaneField => g + regular ⊤ f' := by
    refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
    exact (LQGMetric.measurable_distOn_apply φ).add measurable_const
  have h4 := hac (show coneField γ (4 - γ ^ 2) B = 0 from hu)
  rw [Measure.map_apply mshift mB] at h4
  have e : (fun g : PlaneField => g + regular ⊤ f') ⁻¹' B = A := by
    have h0 : ∀ g : PlaneField, g + regular ⊤ f' + regular ⊤ (fun z => u * f z) = g := fun g => by
      refine DFunLike.ext _ _ fun φ => ?_
      show g φ + regular ⊤ (fun z => -u * f z) φ + regular ⊤ (fun z => u * f z) φ = g φ
      rw [regular_smul, regular_smul]
      ring
    ext g
    show g + regular ⊤ f' + regular ⊤ (fun z => u * f z) ∈ A ↔ g ∈ A
    rw [h0]
  rwa [e] at h4

theorem ae_fixed {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (T : ℝ) (hT : T ≠ 0)
    [IsProbabilityMeasure (coneField γ (4 - γ ^ 2))] [IsProbabilityMeasure (curveLaw γ)]
    (hF : ∀ᵐ p ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ), Facts γ p.1 p.2) :
    ∀ᵐ p ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ),
      (p.2, (quantumCurve γ p.1 p.2).η T) ∉ Bad γ ∪ Tw := by
  obtain ⟨ι, _, f, hf0, hfs, hcov⟩ := exists_bumps
  have hswap : ∀ᵐ c ∂curveLaw γ, ∀ᵐ g ∂coneField γ (4 - γ ^ 2), Facts γ g c :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := curveLaw γ)
      (ν := coneField γ (4 - γ ^ 2))).quasiMeasurePreserving.ae hF)
  have hE : ∀ (k : ι) (r : ℚ), ((coneField γ (4 - γ ^ 2)).prod (curveLaw γ)) (Ev γ T (f k) r) = 0 := fun k r => by
    rw [Measure.prod_apply_symm (measurableSet_ev hγ T (f k) r)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hswap] with c hc
    exact ev_null hγ T (f k) (hf0 k) (hfs k) r c hc
  filter_upwards [hF, ae_all_iff.2 fun k => ae_all_iff.2 fun r => measure_eq_zero_iff_ae_notMem.1 (hE k r)]
    with p hp hE' hbad
  obtain ⟨g, c⟩ := p
  obtain ⟨τ, hτ, hτ0, -⟩ := hp.clk
  change (c, (quantumCurve γ g c).η T) ∈ Bad γ ∪ Tw at hbad
  have hgood : S17_N7.Good γ g c := ⟨hp.md.1.1.1, τ, hτ⟩
  have hq : ∀ r : ℚ, S17_N7.qclock (planeArea γ g) (fun q => c.η q) r = τ r := fun r => by
    rw [S17_N7.qclock_eq _ c hp.cont, hτ]
  have harea := S17_N17_2.area_of_md hp.md
  obtain ⟨r, hside, hoff⟩ : ∃ r : ℚ, (if 0 < T then 0 < (r : ℝ) ∧ τ r < T else (r : ℝ) < 0 ∧ T < τ r) ∧
      c.η r ∈ off := by
    by_cases h : 0 < T
    · have hσ : 0 < τ.symm T := by
        rw [τ.lt_symm_apply, hτ0]; exact h
      obtain ⟨r, hr, hoff⟩ := exists_rat_off c hp.cont harea hσ
      refine ⟨r, ?_, hoff⟩
      rw [ite_eq_left h]
      exact ⟨hr.1, τ.lt_symm_apply.1 hr.2⟩
    · have hσ : τ.symm T < 0 := by
        rw [τ.symm_apply_lt, hτ0]; exact lt_of_le_of_ne (not_lt.1 h) hT
      obtain ⟨r, hr, hoff⟩ := exists_rat_off c hp.cont harea hσ
      refine ⟨r, ?_, hoff⟩
      rw [ite_eq_right h]
      exact ⟨hr.2, τ.symm_apply_lt.1 hr.1⟩
  obtain ⟨k, hk⟩ := hcov _ hoff
  refine hE' k r ⟨hp.md, hgood, ?_, hk, ?_⟩
  · rw [hq]
    exact hside
  · change (c, (S17_N7.qc γ g c).η T) ∈ Bad γ ∪ Tw
    rw [S17_N7.qc_good hgood]
    exact hbad

/-! ### The statement -/

/-- The walks at quantum time `t` are locally injective if the curve seen from the area time of `t` is calm. -/
theorem loc_walk {γ : ℝ} {g : PlaneField} {c : Contour} (h : Facts γ g c) (τ : ℝ ≃o ℝ)
    (hτ : ∀ t, τ t = clock (planeArea γ g) c t) (t : ℝ) (hcalm : Calm γ (reroot c (τ.symm t))) (i : Side) :
    Loc (walk (γ ^ 2) (quantumCurve γ g c) t i) := by
  have harea := S17_N17_2.area_of_md h.md
  have hmt : MeasureTime volume (reroot c (τ.symm t)) := fun a b hab => by
    set s := τ.symm t
    have e : (reroot c s).interval a b = (fun z => z + c.η s) ⁻¹' c.interval (s + a) (s + b) := by
      unfold Contour.interval reroot
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨s + x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, (sub_add_cancel _ _).symm⟩
      · rintro ⟨y, hy, hyz⟩
        refine ⟨y - s, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
        show c.η (s + (y - s)) - c.η s = z
        rw [add_sub_cancel, hyz, add_sub_cancel_right]
    rw [e, measure_preimage_add_right, harea _ _ (by linarith), add_sub_add_left_eq_sub]
  obtain ⟨τ'', h0, hr⟩ := reroot_retime c τ.symm t
  have hclk : clocked volume (reroot (quantumCurve γ g c) t) = reroot c (τ.symm t) := by
    refine clocked_unique hmt τ'' h0 ?_
    rw [S17_N7.quantumCurve_eq τ hτ]
    exact hr
  unfold walk
  rw [hclk]
  exact loc_map (hcalm i) (Lib.N5_2.continuous_translate _) (Lib.N5_2L.translate_injective _)

theorem n18_8 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, ∀ t ∈ markTimes (η x) z ∪ range T ∪ range s, ∀ i,
      ∀ a ∈ Ioo (0 : ℝ) 1, ∃ d : ℝ, 0 < d ∧ InjOn (walk (γ ^ 2) (η x) t i).run (Icc (a - d) (a + d)) := by
  intro η
  have hW : 0 < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  have := hC.prob
  have hcurve := isProb_curve hγ
  have hcone : IsProbabilityMeasure (coneField γ (4 - γ ^ 2)) := by
    refine ⟨?_⟩
    rw [← hC.field.2, Measure.map_apply_of_aemeasurable hC.field.1 MeasurableSet.univ, preimage_univ, measure_univ]
  set μ := coneField γ (4 - γ ^ 2) with hμ
  set Q := μ.prod (curveLaw γ) with hQ
  have hCQ : Coupled γ Q Prod.fst Prod.snd := by
    refine ⟨inferInstance, ⟨measurable_fst.aemeasurable, ?_⟩, ⟨measurable_snd.aemeasurable, ?_⟩, ?_⟩
    · exact measurePreserving_fst.map_eq
    · exact measurePreserving_snd.map_eq
    · exact indepFun_prod (X := fun g : PlaneField => g) (Y := fun c : Contour => c) measurable_id measurable_id
  have hcone' : ∀ᵐ g ∂μ, AreaReadings γ (restrictField deletedPlane g) ∧
      (∀ x, planeArea γ g (Metric.ball 0 x) < ⊤) := by
    filter_upwards [MoT.ae_cone_area hγ hW] with g hg using ⟨hg.1, hg.2.1⟩
  have hbad : ∀ᵐ p ∂Q, planeArea γ p.1 (Prod.mk p.2 ⁻¹' Bad γ) = 0 := by
    have mS : MeasurableSet {q : (PlaneField × Contour) × ℂ | (q.1.2, q.2) ∈ Bad γ} :=
      (measurableSet_bad hγ).preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have mf := S17_N7.measurable_mass (fun a : PlaneField × Contour => planeArea γ a.1)
      ((S17_N7.measurable_planeArea hγ).comp measurable_fst) (fun a => S17_N7.planeArea_zero γ _)
      (fun a k => S17_N7.planeArea_ann γ _ k) _ mS
    refine (Measure.ae_prod_iff_ae_ae (mf (measurableSet_singleton 0))).2 ?_
    filter_upwards [hcone'] with g hg
    have : IsLocallyFiniteMeasure (planeArea γ g) := ⟨fun w => ⟨Metric.ball 0 (‖w‖ + 1),
      Metric.isOpen_ball.mem_nhds (by simp), hg.2 _⟩⟩
    exact ae_null_bad hγ (planeArea γ g)
  have hfacts : ∀ᵐ p ∂Q, Facts γ p.1 p.2 := by
    have h1 : ∀ᵐ p ∂Q, p.2 ∈ S17_N17_2.Md :=
      (Measure.quasiMeasurePreserving_snd (μ := μ)).ae (S17_N17_2.ae_md (flowing_sq hγ))
    have h2 : ∀ᵐ p ∂Q, AreaReadings γ (restrictField deletedPlane p.1) :=
      (Measure.quasiMeasurePreserving_fst (ν := curveLaw γ)).ae (hcone'.mono fun _ hg => hg.1)
    filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ Q Prod.fst Prod.snd hCQ, h1, h2, hbad] with p hp h1 h2 h3
    obtain ⟨ht, -, -, -, -, τ, hτ, hτ0, hc⟩ := hp
    exact ⟨h1, ht, ⟨τ, hτ, hτ0, hc⟩, h2, h3⟩
  have hcalm : ∀ᵐ p ∂Q, Calm γ p.2 ∧ ∀ k, Calm γ (reroot p.2 (p.2.through (z k))) :=
    (Measure.quasiMeasurePreserving_snd (μ := μ)).ae
      ((ae_calm hγ).and (ae_all_iff.2 fun k => ae_calm_mark hγ (z k)))
  have hfix : ∀ᵐ p ∂Q, ∀ k, T k ≠ 0 → (p.2, (quantumCurve γ p.1 p.2).η (T k)) ∉ Bad γ ∪ Tw := by
    refine ae_all_iff.2 fun k => ?_
    by_cases hk : T k = 0
    · exact Eventually.of_forall fun p h => (h hk).elim
    · filter_upwards [ae_fixed hγ (T k) hk hfacts] with p hp _ using hp
  have main : ∀ᵐ p ∂Q, ∀ᵐ s : Fin n → ℝ, ∀ t ∈ markTimes (quantumCurve γ p.1 p.2) z ∪ range T ∪ range s, ∀ i,
      Loc (walk (γ ^ 2) (quantumCurve γ p.1 p.2) t i) := by
    filter_upwards [hfacts, hcalm, hfix] with p hp hc hfx
    obtain ⟨g, c⟩ := p
    obtain ⟨τ, hτ, hτ0, hret⟩ := hp.clk
    have hgd : c ∈ Gd := hp.md.1.1
    -- away from the bad points
    have away : ∀ t : ℝ, (c, (quantumCurve γ g c).η t) ∉ Bad γ ∪ Tw → ∀ i,
        Loc (walk (γ ^ 2) (quantumCurve γ g c) t i) := fun t ht i => by
      have e : c.η (τ.symm t) = (quantumCurve γ g c).η t := by
        rw [S17_N7.quantumCurve_eq τ hτ]
        rfl
      refine loc_walk hp τ hτ t (calm_of_notMem hgd _ ?_) i
      rwa [e]
    have hZ := hp.null_times hγ
    filter_upwards [ae_all_iff.2 fun j : Fin n =>
      (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin n => (volume : Measure ℝ)) j).ae
        (measure_eq_zero_iff_ae_notMem.1 hZ)] with s hs t ht i
    rcases ht with (⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨j, rfl⟩
    · -- a mark
      have hbdd : BddBelow (c.η ⁻¹' {z k}) := by
        have hev : ∀ᶠ x in atBot, c.η x ∈ ({z k} : Set ℂ)ᶜ :=
          (pole_iff.1 hgd.1.2.1) isCompact_singleton.compl_mem_cocompact
        obtain ⟨a, ha⟩ := hev.exists_forall_of_atBot
        exact ⟨a, fun x hx => le_of_not_ge fun hxa => ha x hxa hx⟩
      have hne : (c.η ⁻¹' {z k}).Nonempty := hgd.2 (z k)
      have hthr : (quantumCurve γ g c).through (z k) = τ (c.through (z k)) := by
        have e : (quantumCurve γ g c).η ⁻¹' {z k} = τ '' (c.η ⁻¹' {z k}) := by
          have e' : c.η ⁻¹' {z k} = τ ⁻¹' ((quantumCurve γ g c).η ⁻¹' {z k}) := by
            have : c.η = (quantumCurve γ g c).η ∘ τ := congrArg Contour.η hret
            rw [this]
            rfl
          rw [e', image_preimage_eq _ τ.surjective]
        unfold Contour.through
        rw [e, τ.map_csInf' hne hbdd]
      refine loc_walk hp τ hτ _ ?_ i
      dsimp only
      rw [hthr, τ.symm_apply_apply]
      exact hc.2 k
    · -- a fixed time
      by_cases hk : T k = 0
      · have h0 : τ.symm (T k) = 0 := τ.injective (by rw [τ.apply_symm_apply, hτ0, hk])
        refine loc_walk hp τ hτ _ ?_ i
        rw [h0, reroot_zero hp.md.1.2.1]
        exact hc.1
      · exact away _ (hfx k hk) i
    · exact away _ (hs j) i
  have hmap : P.map (fun x => (h x, ξ x)) = Q := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hC.field.1 hC.curve.1).1 hC.indep, hC.field.2, hC.curve.2]
  rw [← hmap] at main
  exact ae_of_ae_map (hC.field.1.prodMk hC.curve.1) main

end MoT.Pf.S18_N8
