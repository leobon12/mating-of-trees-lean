import MoT.Num.N11_7Red
import MoT.Num.N11_7Bdry
import MoT.S11TA

/-! # The part of the chord after a large time, uniformly in the weight

The bound uses the convergence of the chord stopped at time one as an assumption. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint InteractingSLE
open scoped NNReal ENNReal Real BoundedContinuousFunction
namespace MoT.Num.N11_7

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- The chord comes within `r` of the origin of the plane at some rational time after `c`. -/
def visits (c r : ℝ) : Set Stage := {a | ∃ q : ℚ≥0, c ≤ (q : ℝ) ∧ ‖a.η (q : ℝ≥0)‖ < r}

theorem measurableSet_visits (c r : ℝ) : MeasurableSet (visits c r) := by
  have e : visits c r = ⋃ q : {q : ℚ≥0 // c ≤ (q : ℝ)}, {a : Stage | ‖a.η ((q.1 : ℚ≥0) : ℝ≥0)‖ < r} := by
    ext a; simp [visits]
  rw [e]
  exact MeasurableSet.iUnion fun q => measurableSet_lt (measurable_eta _).norm measurable_const

/-- A continuous chord which is small at some time after `c` is small at a rational time after `c`. -/
theorem mem_visits {a : Stage} (hc : Continuous a.η) {c r s : ℝ} (hs : 0 ≤ s) (hcs : c ≤ s)
    (h : ‖a.η s.toNNReal‖ < r) : a ∈ visits c r := by
  have hf : Continuous fun t : ℝ => ‖a.η t.toNNReal‖ := (hc.comp continuous_real_toNNReal).norm
  have hO : IsOpen {t : ℝ | ‖a.η t.toNNReal‖ < r} := isOpen_lt hf continuous_const
  obtain ⟨e, he, he'⟩ := Metric.isOpen_iff.1 hO s h
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s < s + e by linarith)
  have hq0 : (0 : ℝ) ≤ q := hs.trans hq1.le
  have hq0' : 0 ≤ q := by exact_mod_cast hq0
  have e1 : ((q.toNNRat : ℚ≥0) : ℝ) = q := by exact_mod_cast Rat.coe_toNNRat q hq0'
  refine ⟨q.toNNRat, by rw [e1]; linarith, ?_⟩
  have h1 : (q : ℝ) ∈ Metric.ball s e := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
  have h2 : ((q.toNNRat : ℚ≥0) : ℝ≥0) = (q : ℝ).toNNReal := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ hq0, ← e1]; norm_cast
  rw [h2]; exact he' h1

/-- The function which is one on the curves which pass through the origin during `[τ, 1]`, and vanishes on those
which stay at distance `1 / k` from it. -/
def nearZero (τ k : ℝ) (hτ : τ.toNNReal ≤ 1) : C(ℝ≥0∞, Sph) →ᵇ ℝ := by
  refine BoundedContinuousFunction.mkOfBound
    ⟨fun g => max 0 (1 - k.toNNReal * sInf ((fun u => dist (g u) (pt 0)) '' Icc (τ.toNNReal : ℝ≥0∞) 1)), ?_⟩ 1 ?_
  · refine continuous_const.max (continuous_const.sub (continuous_const.mul ?_))
    have h : Continuous fun p : C(ℝ≥0∞, Sph) × ℝ≥0∞ => dist (p.1 p.2) (pt 0) :=
      continuous_eval.dist continuous_const
    exact isCompact_Icc.continuous_sInf (f := fun (g : C(ℝ≥0∞, Sph)) (u : ℝ≥0∞) => dist (g u) (pt 0)) h
  · intro g g'
    have key : ∀ h : C(ℝ≥0∞, Sph), max 0 (1 - (k.toNNReal : ℝ) *
        sInf ((fun u => dist (h u) (pt 0)) '' Icc (τ.toNNReal : ℝ≥0∞) 1)) ∈ Icc (0 : ℝ) 1 := by
      intro h
      refine ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (mul_nonneg (NNReal.coe_nonneg _) ?_))⟩
      exact Real.sInf_nonneg fun x ⟨u, _, hu⟩ => hu ▸ dist_nonneg
    have h1 := Real.dist_le_of_mem_Icc (key g) (key g')
    rwa [sub_zero] at h1

theorem tail_of_fin {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2)
    (hfin : ∀ F : C(ℝ≥0∞, Sph) →ᵇ ℝ,
      Tendsto (fun ρ => ∫ a, F (stopAt 1 (chord a)) ∂stageLaw (γ ^ 2) (.adjacent ρ 0)) (𝓝[>] (γ ^ 2 / 2 - 2))
        (𝓝 (∫ a, F (stopAt 1 (chord a)) ∂stageLaw (γ ^ 2) (.adjacent (γ ^ 2 / 2 - 2) 0))))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ᶠ ρ in 𝓝[>] (γ ^ 2 / 2 - 2),
      (stageLaw (γ ^ 2) (.adjacent ρ 0)).real {a | δ < dist (chord a) (stopAt T (chord a))} ≤ ε := by
  have hγ2 : 0 < γ ^ 2 := pow_pos hγ.1 2
  have hk : ordinary (γ ^ 2) := ⟨hγ2, by nlinarith [hγ.1, hγ.2]⟩
  have h0 : (-2 : ℝ) < 0 := by norm_num
  set crit : ℝ := γ ^ 2 / 2 - 2 with hcrit
  have hcrit2 : -2 < crit := by linarith
  have hcrit0 : crit < 0 := by rw [hcrit]; nlinarith [hγ.1, hγ.2]
  obtain ⟨x, hx, R, hR, hgood⟩ := good_stage hγ (ε := ε / 3) (by positivity)
  set c : ℝ := 2 - γ ^ 2 / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  set α : ℝ := x / (54 * (R * (1 + 2 / c))) with hα
  have hα0 : 0 < α := by
    have : 0 < R := lt_of_lt_of_le one_pos hR
    have : 0 < 2 / c := div_pos two_pos hc0
    positivity
  set d : ℝ := α / 68 with hd
  have hd0 : 0 < d := by positivity
  obtain ⟨τ0, hτ0, hτ01, hruns⟩ := hgood d hd0
  set τ : ℝ := min τ0 (d ^ 2) with hτdef
  have hτ : 0 < τ := lt_min hτ0 (pow_pos hd0 2)
  have hτ1 : τ < 1 := (min_le_left _ _).trans_lt hτ01
  have hsτ : √τ ≤ d := by
    have h := Real.sqrt_le_sqrt (show τ ≤ d ^ 2 from min_le_right _ _)
    rwa [Real.sqrt_sq hd0.le] at h
  have hτn : τ.toNNReal ≤ 1 := Real.toNNReal_le_one.2 hτ1.le
  -- at the critical weight the chord does not come back to the origin
  have hprobc := MoT.S11T.stage_prob (k := γ ^ 2) hγ2 hcrit2 h0
  have hfc := stage_facts hk hcrit2 h0
  have hlim : Tendsto (fun k : ℕ => ∫ a, nearZero τ k hτn (stopAt 1 (chord a)) ∂stageLaw (γ ^ 2) (.adjacent crit 0))
      atTop (𝓝 0) := by
    have hm : ∀ k : ℕ, AEStronglyMeasurable (fun a => nearZero τ k hτn (stopAt 1 (chord a)))
        (stageLaw (γ ^ 2) (.adjacent crit 0)) := fun k => by
      let : MeasurableSpace C(ℝ≥0∞, Sph) := borel _
      have : BorelSpace C(ℝ≥0∞, Sph) := ⟨rfl⟩
      exact (((nearZero τ k hτn).continuous.measurable.comp (continuous_stopAt 1).measurable).comp_aemeasurable
        (aemeasurable_chord (hfc.2.mono fun a ha => ha.2))).aestronglyMeasurable
    have h := tendsto_integral_of_dominated_convergence (μ := stageLaw (γ ^ 2) (.adjacent crit 0))
      (F := fun (k : ℕ) a => nearZero τ k hτn (stopAt 1 (chord a))) (f := fun _ => (0 : ℝ))
      (fun _ => 1) hm (integrable_const _) (fun k => Eventually.of_forall fun a => ?_) ?_
    · simpa using h
    · rw [Real.norm_eq_abs, abs_le]
      refine ⟨(neg_nonpos.2 zero_le_one).trans (le_max_left _ _), max_le zero_le_one (sub_le_self _ ?_)⟩
      refine mul_nonneg (NNReal.coe_nonneg _) (Real.sInf_nonneg fun y ⟨u, _, hu⟩ => hu ▸ dist_nonneg)
    · filter_upwards [MoT.S11T.stage_simple hk hcrit2 h0, hfc.2] with a ha ha'
      set f : ℝ≥0∞ → ℝ := fun u => dist (stopAt 1 (chord a) u) (pt 0) with hf
      have hfcont : Continuous f := (stopAt 1 (chord a)).continuous.dist continuous_const
      have hne : (Icc (τ.toNNReal : ℝ≥0∞) 1).Nonempty := nonempty_Icc.2 (by exact_mod_cast hτn)
      obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_sInf_image_eq hne hfcont.continuousOn
      have hpos : 0 < sInf (f '' Icc (τ.toNNReal : ℝ≥0∞) 1) := by
        rw [hmin]
        refine dist_pos.2 fun h => ?_
        have hut : u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hu.2
        have h1 : stopAt 1 (chord a) u = pt (a.η u.toNNReal) := by
          show chord a (min u ((1 : ℕ) : ℝ≥0∞)) = _
          rw [Nat.cast_one, min_eq_left hu.2, chord_apply ha'.2, zoom_one_of_ne_top a hut]
        rw [h1] at h
        have h2 : a.η u.toNNReal = a.η 0 := by rw [ha.2.2.1]; exact OnePoint.coe_injective h
        have h3 := ha.2.1 h2
        have h4 : (τ.toNNReal : ℝ≥0∞) ≤ 0 := by
          rcases (ENNReal.toNNReal_eq_zero_iff u).1 h3 with h5 | h5
          · exact h5 ▸ hu.1
          · exact absurd h5 hut
        exact (Real.toNNReal_pos.2 hτ).not_ge (by exact_mod_cast h4)
      refine tendsto_const_nhds.congr' ?_
      have h1 : ∀ᶠ k : ℕ in atTop, 1 ≤ (k : ℝ) * sInf (f '' Icc (τ.toNNReal : ℝ≥0∞) 1) :=
        (tendsto_natCast_atTop_atTop.atTop_mul_const hpos).eventually_ge_atTop 1
      filter_upwards [h1] with k hk1
      symm
      show max 0 (1 - ((k : ℝ).toNNReal : ℝ) * sInf (f '' Icc (τ.toNNReal : ℝ≥0∞) 1)) = 0
      rw [Real.coe_toNNReal _ (Nat.cast_nonneg k)]
      exact max_eq_left (by linarith)
  obtain ⟨k, hk1, hkpos⟩ := ((hlim.eventually_lt_const (show (0 : ℝ) < ε / 12 by positivity)).and
    (eventually_gt_atTop 0)).exists
  have hkr : (0 : ℝ) < k := Nat.cast_pos.2 hkpos
  -- a radius about the origin of the plane on which the test function is at least one half
  obtain ⟨ρ1, hρ1, hρ1'⟩ : ∃ ρ1 > 0, ∀ z : ℂ, ‖z‖ ≤ ρ1 → dist (pt z) (pt 0) ≤ 1 / (2 * k) := by
    have h := (continuous_pt'.tendsto 0).eventually (Metric.closedBall_mem_nhds (pt 0) (ε := 1 / (2 * k))
      (by positivity))
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨r / 2, by positivity, fun z hz => ?_⟩
    have := hr' (y := z) (by rw [dist_zero_right]; linarith)
    exact this
  set r0 : ℝ := min ρ1 (α / 2) with hr0
  have hr00 : 0 < r0 := lt_min hρ1 (by positivity)
  have hbound : r0 + 26 * d + 8 * √τ ≤ x / (54 * (R * (1 + 2 / c))) := by
    rw [← hα]
    have h1 : r0 ≤ α / 2 := min_le_right _ _
    have h2 : d = α / 68 := hd
    linarith
  -- near the critical weight
  have hρev : ∀ᶠ ρ in 𝓝[>] crit, ρ ∈ Ioo crit 0 := Ioo_mem_nhdsGT hcrit0
  have hnear : ∀ᶠ ρ in 𝓝[>] crit,
      (∫ a, nearZero τ k hτn (stopAt 1 (chord a)) ∂stageLaw (γ ^ 2) (.adjacent ρ 0)) < ε / 6 :=
    (hfin (nearZero τ k hτn)).eventually_lt_const (hk1.trans (by linarith))
  have hkey : ∀ᶠ ρ in 𝓝[>] crit, (stageLaw (γ ^ 2) (.adjacent ρ 0)).real (visits 1 (r0 / 12)) ≤ ε := by
    filter_upwards [hρev, hnear] with ρ hρ hρn
    have hρ2 : -2 < ρ := hcrit2.trans hρ.1
    have hf := stage_facts hk hρ2 h0
    obtain ⟨e, X, -, hlaw, hbad⟩ := hruns ρ ⟨hρ.1.le, hρ.2.le⟩
    have hP : IsProbabilityMeasure (stageLaw (γ ^ 2) (.adjacent ρ 0)) := MoT.S11T.stage_prob hγ2 hρ2 h0
    have : IsProbabilityMeasure e.law := by
      refine ⟨?_⟩
      have h1 := congrArg (fun μ : Measure Stage => μ univ) hlaw.2
      simp only [Measure.map_apply_of_aemeasurable hlaw.1 MeasurableSet.univ, preimage_univ] at h1
      rw [h1, measure_univ]
    let : MeasurableSpace C(ℝ≥0∞, Sph) := borel _
    have : BorelSpace C(ℝ≥0∞, Sph) := ⟨rfl⟩
    set Φ : Stage → ℝ := fun a => nearZero τ k hτn (stopAt 1 (chord a)) with hΦ
    have hΦm : AEMeasurable Φ (stageLaw (γ ^ 2) (.adjacent ρ 0)) :=
      ((nearZero τ k hτn).continuous.measurable.comp (continuous_stopAt 1).measurable).comp_aemeasurable
        (aemeasurable_chord (hf.2.mono fun a ha => ha.2))
    have hΦX : AEMeasurable (fun ω => Φ (X ω)) e.law := (hlaw.2 ▸ hΦm).comp_aemeasurable hlaw.1
    have hint : ∫ ω, Φ (X ω) ∂e.law = ∫ a, Φ a ∂stageLaw (γ ^ 2) (.adjacent ρ 0) := by
      rw [← hlaw.2]
      exact (integral_map hlaw.1 (hlaw.2.symm ▸ hΦm).aestronglyMeasurable).symm
    have hΦ0 : ∀ a, 0 ≤ Φ a := fun a => le_max_left _ _
    have hΦi : Integrable (fun ω => Φ (X ω)) e.law := by
      refine Integrable.of_bound hΦX.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hΦ0 _)]
      refine max_le zero_le_one (sub_le_self _ ?_)
      exact mul_nonneg (NNReal.coe_nonneg _) (Real.sInf_nonneg fun y ⟨u, _, hu⟩ => hu ▸ dist_nonneg)
    have hmark : e.law.real {ω | 1 / 2 ≤ Φ (X ω)} ≤ ε / 3 := by
      have h := mul_meas_ge_le_integral_of_nonneg (μ := e.law) (Eventually.of_forall fun ω => hΦ0 (X ω)) hΦi (1 / 2)
      rw [hint] at h
      linarith
    have hae : ∀ᵐ ω ∂e.law, Continuous (S11G.zoom (X ω) 1) := by
      have h1 := hf.2
      rw [← hlaw.2] at h1
      exact (ae_of_ae_map hlaw.1 h1).mono fun ω h => h.2
    have hsub : ∀ᵐ ω ∂e.law, ω ∈ X ⁻¹' visits 1 (r0 / 12) →
        ω ∈ {ω | ¬ Good γ x R τ0 d (X ω)} ∪ {ω | 1 / 2 ≤ Φ (X ω)} := by
      filter_upwards [hae] with ω hω hv
      by_contra h
      simp only [mem_union, not_or, mem_setOf_eq, not_not, not_le] at h
      obtain ⟨hg, hsmallΦ⟩ := h
      obtain ⟨q, hq1, hq2⟩ := hv
      have hfar : ∀ s ∈ Icc τ 1, r0 < ‖(X ω).η s.toNNReal‖ := by
        intro s hs
        by_contra hle
        rw [not_lt] at hle
        have hs0 : 0 ≤ s := hτ.le.trans hs.1
        have hsm : (s.toNNReal : ℝ≥0∞) ≤ 1 := by exact_mod_cast Real.toNNReal_le_one.2 hs.2
        have hmem : (s.toNNReal : ℝ≥0∞) ∈ Icc (τ.toNNReal : ℝ≥0∞) 1 :=
          ⟨by exact_mod_cast Real.toNNReal_le_toNNReal hs.1, hsm⟩
        have h1 : stopAt 1 (chord (X ω)) (s.toNNReal : ℝ≥0∞) = pt ((X ω).η s.toNNReal) := by
          show chord (X ω) (min (s.toNNReal : ℝ≥0∞) ((1 : ℕ) : ℝ≥0∞)) = _
          rw [Nat.cast_one, min_eq_left hsm, chord_apply hω, zoom_one_of_ne_top _ ENNReal.coe_ne_top,
            ENNReal.toNNReal_coe]
        have h2 : sInf ((fun u => dist (stopAt 1 (chord (X ω)) u) (pt 0)) '' Icc (τ.toNNReal : ℝ≥0∞) 1)
            ≤ 1 / (2 * k) := by
          refine csInf_le_of_le ⟨0, fun y ⟨u, _, hu⟩ => hu ▸ dist_nonneg⟩ ⟨_, hmem, rfl⟩ ?_
          simp only [h1]
          exact hρ1' _ (hle.trans (min_le_left _ _))
        have h3 : 1 / 2 ≤ Φ (X ω) := by
          refine le_trans ?_ (le_max_right _ _)
          rw [Real.coe_toNNReal _ (Nat.cast_nonneg k)]
          have h4 := mul_le_mul_of_nonneg_left h2 hkr.le
          have h5 : (k : ℝ) * (1 / (2 * k)) = 1 / 2 := by field_simp
          linarith
        exact hsmallΦ.not_ge h3
      have hsmall : ∀ t ∈ Icc 0 τ, |(X ω).W t.toNNReal| ≤ d ∧ |(X ω).V .left 0 t.toNNReal| ≤ d ∧
          |(X ω).V .right 0 t.toNNReal| ≤ d := fun t ht =>
        hg.small t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
      have hfin' := far_after_one (U := fun t => (X ω).W t.toNNReal) (η := fun t => (X ω).η t.toNNReal)
        (v := fun t => (X ω).V .left 0 t.toNNReal) (p := fun t => (X ω).V .right 0 t.toNNReal)
        (hg.cont.comp continuous_real_toNNReal) (by simpa using hg.curve.W0) hg.curve.trace hg.curve.inj
        hg.curve.inH hg.curve.inf hg.gapL.cont hg.gapR.cont hg.forceL hg.forceR hx hR hc0 hg.gapL hg.gapR
        hτ hτ1 hsmall hfar hr00 hbound
      have h6 := hfin' q hq1
      have eq : ((q : ℝ)).toNNReal = (q : ℝ≥0) := by
        apply NNReal.eq
        rw [Real.coe_toNNReal _ (NNRat.cast_nonneg q)]
        norm_cast
      rw [eq] at h6
      exact lt_asymm h6 hq2
    have h1 : (stageLaw (γ ^ 2) (.adjacent ρ 0)).real (visits 1 (r0 / 12))
        = e.law.real (X ⁻¹' visits 1 (r0 / 12)) := by
      rw [← hlaw.2, measureReal_def, measureReal_def,
        Measure.map_apply_of_aemeasurable hlaw.1 (measurableSet_visits _ _)]
    rw [h1]
    have h2 : e.law.real (X ⁻¹' visits 1 (r0 / 12))
        ≤ e.law.real ({ω | ¬ Good γ x R τ0 d (X ω)} ∪ {ω | 1 / 2 ≤ Φ (X ω)}) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    refine h2.trans ((measureReal_union_le _ _).trans ?_)
    linarith
  -- scaling
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z : ℂ, M ≤ ‖z‖ → dist (pt z) pole < δ / 2 := by
    have h : ∀ᶠ z in coclosedCompact ℂ, dist (pt z) pole < δ / 2 :=
      OnePoint.tendsto_coe_infty.eventually
        (show Metric.ball pole (δ / 2) ∈ 𝓝 (pole : Sph) from Metric.ball_mem_nhds pole (half_pos hδ))
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap, eventually_atTop] at h
    obtain ⟨M, hM⟩ := h
    exact ⟨M, fun z hz => hM _ hz z rfl⟩
  have hT : ∀ᶠ T : ℕ in atTop, (√(T : ℝ))⁻¹ * M < r0 / 12 := by
    have h : Tendsto (fun T : ℕ => (√(T : ℝ))⁻¹ * M) atTop (𝓝 (0 * M)) :=
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop).mul_const M
    rw [zero_mul] at h
    exact h.eventually_lt_const (by positivity)
  filter_upwards [hT, eventually_gt_atTop 0] with T hT hT0
  filter_upwards [hkey, hρev] with ρ hk2 hρ
  have hρ2 : -2 < ρ := hcrit2.trans hρ.1
  have hf := stage_facts hk hρ2 h0
  have hP : IsProbabilityMeasure (stageLaw (γ ^ 2) (.adjacent ρ 0)) := MoT.S11T.stage_prob hγ2 hρ2 h0
  have hTn : (T : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hT0.ne'
  have hTr : (0 : ℝ) < T := Nat.cast_pos.2 hT0
  have hsub : ∀ᵐ a ∂stageLaw (γ ^ 2) (.adjacent ρ 0), a ∈ {a | δ < dist (chord a) (stopAt T (chord a))} →
      a ∈ Lib.N61_1.sdil (T : ℝ≥0) ⁻¹' visits 1 (r0 / 12) := by
    filter_upwards [MoT.S11T.stage_simple hk hρ2 h0, hf.2] with a ha ha' hbad
    by_contra hnot
    have hfar : ∀ s : ℝ≥0, (T : ℝ≥0) ≤ s → M ≤ ‖a.η s‖ := by
      intro s hs
      by_contra hlt
      rw [not_le] at hlt
      apply hnot
      have h1 : ((T : ℝ≥0) : ℝ≥0) * (s / T) = s := mul_div_cancel₀ s hTn
      have hc' : Continuous (Lib.N61_1.sdil (T : ℝ≥0) a).η := by
        show Continuous fun t => (((√((T : ℝ≥0) : ℝ))⁻¹ : ℝ) : ℂ) * a.η ((T : ℝ≥0) * t)
        exact continuous_const.mul (ha.1.comp (continuous_const.mul continuous_id))
      refine mem_visits hc' (s := ((s / T : ℝ≥0) : ℝ)) (NNReal.coe_nonneg _) ?_ ?_
      · rw [NNReal.coe_div, le_div_iff₀ (by simpa using hTr), one_mul]
        exact_mod_cast hs
      · rw [Real.toNNReal_coe]
        show ‖(((√((T : ℝ≥0) : ℝ))⁻¹ : ℝ) : ℂ) * a.η ((T : ℝ≥0) * (s / T))‖ < r0 / 12
        rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), NNReal.coe_natCast]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.2 (Real.sqrt_nonneg _))) hT
    have hnear' : ∀ u : ℝ≥0∞, (T : ℝ≥0∞) ≤ u → dist (chord a u) pole < δ / 2 := by
      intro u hu
      by_cases hut : u = ⊤
      · rw [hut, chord_apply ha'.2, zoom_one_top, dist_self]; exact half_pos hδ
      rw [chord_apply ha'.2, zoom_one_of_ne_top a hut]
      refine hM _ (hfar _ ?_)
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hut]
      simpa using hu
    have hdist : dist (chord a) (stopAt T (chord a)) ≤ δ := by
      refine (ContinuousMap.dist_le hδ.le).2 fun u => ?_
      show dist (chord a u) (chord a (min u T)) ≤ δ
      rcases le_total u (T : ℝ≥0∞) with h | h
      · rw [min_eq_left h, dist_self]; exact hδ.le
      · rw [min_eq_right h]
        have h1 := hnear' u h
        have h2 := hnear' T le_rfl
        have h3 := dist_triangle_right (chord a u) (chord a T) pole
        linarith
    exact (not_lt.2 hdist) hbad
  have h1 : (stageLaw (γ ^ 2) (.adjacent ρ 0)).real (Lib.N61_1.sdil (T : ℝ≥0) ⁻¹' visits 1 (r0 / 12))
      = (stageLaw (γ ^ 2) (.adjacent ρ 0)).real (visits 1 (r0 / 12)) := by
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply (Lib.N61_1.measurable_sdil hTn) (measurableSet_visits _ _),
      MoT.S11T.stage_scale hγ2 hρ2 h0 hTn]
  have h2 : (stageLaw (γ ^ 2) (.adjacent ρ 0)).real {a | δ < dist (chord a) (stopAt T (chord a))}
      ≤ (stageLaw (γ ^ 2) (.adjacent ρ 0)).real (Lib.N61_1.sdil (T : ℝ≥0) ⁻¹' visits 1 (r0 / 12)) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  exact h2.trans (h1.le.trans hk2)

end MoT.Num.N11_7
