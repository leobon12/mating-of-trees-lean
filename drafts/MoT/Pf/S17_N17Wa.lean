import MoT.SfcCone
import MoT.SrfOpen
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N25_2FieldBasics

/-!
# Node 17.N17.W, the deterministic part

Adding a continuous function `f` with compact support to the field multiplies the area by `e^{γ f}`, and a curve parametrized by the
old area is then parametrized by the new area through an increasing change of time with an explicit inverse.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S17_N17W

theorem restrict_add (h : PlaneField) (f : ℂ → ℝ) (hf : Continuous f) :
    restrictField deletedPlane (h + regular ⊤ f) = restrictField deletedPlane h + regular deletedPlane f := by
  have hle : deletedPlane ≤ (⊤ : Window) := le_top
  refine DFunLike.ext _ _ fun φ => ?_
  show restrictField deletedPlane (h + regular ⊤ f) φ = restrictField deletedPlane h φ + regular deletedPlane f φ
  rw [IGBlueprint.Lib.N2_3R.restrictField_apply hle, IGBlueprint.Lib.N2_3R.restrictField_apply hle]
  show h (asTest ⊤ φ) + regular ⊤ f (asTest ⊤ φ) = h (asTest ⊤ φ) + regular deletedPlane f φ
  have hval : ∀ z, (asTest ⊤ φ) z = φ z := fun z => by
    rw [IGBlueprint.Lib.N2_3R.asTest_eq hle]
    simp [IGBlueprint.Lib.N2_3R.incl, TestFunction.monoCLM_apply, hle]
  rw [IGBlueprint.Lib.N25_2.regular_apply (hf.locallyIntegrable.locallyIntegrableOn _),
    IGBlueprint.Lib.N25_2.regular_apply (hf.locallyIntegrable.locallyIntegrableOn _)]
  congr 2
  funext z
  rw [hval]

/-- The area of `h + f` is `e^{γ f}` times the area of `h`. -/
theorem planeArea_add (γ : ℝ) (h : PlaneField) (hA : AreaReadings γ (restrictField deletedPlane h)) (f : ℂ → ℝ)
    (hf : Continuous f) (_hs : HasCompactSupport f) :
    planeArea γ (h + regular ⊤ f) = (planeArea γ h).withDensity fun z => ENNReal.ofReal (Real.exp (γ * f z)) := by
  unfold planeArea
  rw [restrict_add h f hf]
  exact hA.add f hf.continuousOn

/-- The integral of a continuous function for the time measure along a curve. -/
theorem integral_interval (μ : Measure ℂ) (a : Contour) (ha : Continuous a.η) (hμ : MeasureTime μ a)
    (w : ℂ → ℝ) (hw : Continuous w) (u v : ℝ) (huv : u ≤ v) :
    ∫ z in a.η '' Icc u v, w z ∂μ = ∫ s in u..v, w (a.η s) := by
  set S : ℝ → ℝ → Set ℂ := fun s t => a.η '' Icc s t with hS
  have hc : ∀ s t, IsCompact (S s t) := fun s t => isCompact_Icc.image ha
  have hfin : ∀ s t, s ≤ t → μ (S s t) = ENNReal.ofReal (t - s) := fun s t hst => hμ s t hst
  have hlt : ∀ s t, s ≤ t → μ (S s t) < ⊤ := fun s t hst => by rw [hfin s t hst]; exact ENNReal.ofReal_lt_top
  have hreal : ∀ s t, s ≤ t → μ.real (S s t) = t - s := fun s t hst => by
    rw [measureReal_def, hfin s t hst, ENNReal.toReal_ofReal (by linarith)]
  have hint : ∀ s t, s ≤ t → IntegrableOn w (S s t) μ := fun s t hst => by
    obtain ⟨C, hC⟩ := (hc s t).exists_bound_of_continuousOn hw.continuousOn
    exact Measure.integrableOn_of_bounded (hlt s t hst).ne hw.aestronglyMeasurable
      (ae_restrict_of_forall_mem (hc s t).measurableSet hC)
  have hadd : ∀ s m t, s ≤ m → m ≤ t → ∫ z in S s t, w z ∂μ = (∫ z in S s m, w z ∂μ) + ∫ z in S m t, w z ∂μ := by
    intro s m t h1 h2
    have hun : S s t = S s m ∪ S m t := by
      simp only [hS]
      rw [← image_union, Icc_union_Icc_eq_Icc h1 h2]
    have hnull : μ (S s m ∩ S m t) = 0 := by
      have h := measure_union_add_inter (μ := μ) (S s m) (hc m t).measurableSet
      rw [← hun, hfin s t (h1.trans h2), hfin s m h1, hfin m t h2,
        ← ENNReal.ofReal_add (by linarith) (by linarith), show m - s + (t - m) = t - s by ring] at h
      exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (h.trans (add_zero _).symm)
    rw [hun]
    exact setIntegral_union₀ hnull (hc m t).measurableSet.nullMeasurableSet (hint s m h1) (hint m t h2)
  have hwa : Continuous fun s => w (a.η s) := hw.comp ha
  set G : ℝ → ℝ := fun t => (∫ z in S u t, w z ∂μ) - ∫ s in u..t, w (a.η s) with hG
  have hdiff : ∀ s t, u ≤ s → s ≤ t → ∀ c ε : ℝ, (∀ r ∈ Icc s t, |w (a.η r) - c| ≤ ε) →
      |G t - G s| ≤ 2 * ε * (t - s) := by
    intro s t hus hst c ε hε
    have h1 : G t - G s = ((∫ z in S s t, w z ∂μ) - c * (t - s)) - ((∫ r in s..t, w (a.η r)) - c * (t - s)) := by
      simp only [hG]
      rw [hadd u s t hus hst, ← intervalIntegral.integral_add_adjacent_intervals (hwa.intervalIntegrable u s)
        (hwa.intervalIntegrable s t)]
      ring
    have h2 : |(∫ z in S s t, w z ∂μ) - c * (t - s)| ≤ ε * (t - s) := by
      have e : (∫ z in S s t, w z ∂μ) - c * (t - s) = ∫ z in S s t, (w z - c) ∂μ := by
        rw [integral_sub (hint s t hst) (integrableOn_const (hlt s t hst).ne), setIntegral_const, hreal s t hst,
          smul_eq_mul, mul_comm]
      rw [e, ← hreal s t hst, ← Real.norm_eq_abs]
      refine norm_setIntegral_le_of_norm_le_const (hlt s t hst) fun z hz => ?_
      obtain ⟨r, hr, rfl⟩ := hz
      exact hε r hr
    have h3 : |(∫ r in s..t, w (a.η r)) - c * (t - s)| ≤ ε * (t - s) := by
      have e : (∫ r in s..t, w (a.η r)) - c * (t - s) = ∫ r in s..t, (w (a.η r) - c) := by
        rw [intervalIntegral.integral_sub (hwa.intervalIntegrable s t) intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [e, ← Real.norm_eq_abs, show ε * (t - s) = ε * |t - s| by rw [abs_of_nonneg (by linarith)]]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
      rw [uIoc_of_le hst] at hr
      exact hε r (Ioc_subset_Icc_self hr)
    rw [h1]
    refine (abs_sub _ _).trans ?_
    linarith
  have hGu : G u = 0 := by
    have h0 : μ (S u u) = 0 := by rw [hfin u u le_rfl, sub_self, ENNReal.ofReal_zero]
    simp only [hG, intervalIntegral.integral_same, sub_zero]
    exact setIntegral_measure_zero w h0
  have hGc : ContinuousOn G (Icc u v) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := u) (b := v)).exists_bound_of_continuousOn hwa.continuousOn
    refine (LipschitzOnWith.of_dist_le' (K := 2 * C) fun x hx y hy => ?_).continuousOn
    have key : ∀ s t, s ∈ Icc u v → t ∈ Icc u v → s ≤ t → |G t - G s| ≤ 2 * C * (t - s) := by
      intro s t hs ht hst
      refine hdiff s t hs.1 hst 0 C fun r hr => ?_
      rw [sub_zero, ← Real.norm_eq_abs]
      exact hC r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total x y with h | h
    · rw [abs_sub_comm (G x), abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 h)]
      exact key x y hx hy h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact key y x hy hx h
  have hder : ∀ x ∈ Ico u v, HasDerivWithinAt G 0 (Ici x) x := by
    intro x hx
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 (hwa.continuousAt (x := x)) (ε / 2) (by linarith)
    filter_upwards [Ico_mem_nhdsGE (show x < x + δ by linarith)] with y hy
    have h := hdiff x y hx.1 hy.1 (w (a.η x)) (ε / 2) fun r hr => by
      have : dist r x < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr.1)]
        linarith [hr.2, hy.2]
      exact (hδ' this).le
    rw [smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hy.1)]
    refine h.trans_eq ?_
    ring
  have := constant_of_has_deriv_right_zero hGc hder v (right_mem_Icc.2 huv)
  rw [hGu] at this
  exact sub_eq_zero.1 this

/-- The curve parametrized by the area of `e^{γ f} μ`. -/
theorem clock_withDensity (γ : ℝ) (μ : Measure ℂ) (a : Contour) (σ : ℝ ≃o ℝ) (hσ : σ 0 = 0) (ha : Continuous a.η)
    (hμ : MeasureTime μ a) (f : ℂ → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ (∀ t, τ.symm t = ∫ v in (0 : ℝ)..t, Real.exp (γ * f (a.η v))) ∧
      clocked (μ.withDensity fun z => ENNReal.ofReal (Real.exp (γ * f z))) (retime a σ) = retime a τ := by
  set w : ℂ → ℝ := fun z => Real.exp (γ * f z) with hw_def
  have hw : Continuous w := Real.continuous_exp.comp (continuous_const.mul hf)
  have hwa : Continuous fun s => w (a.η s) := hw.comp ha
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hf
  set c : ℝ := Real.exp (-(|γ| * C)) with hc_def
  have hc : 0 < c := Real.exp_pos _
  have hcw : ∀ z, c ≤ w z := fun z => by
    refine Real.exp_le_exp.2 ?_
    have h1 : |γ * f z| ≤ |γ| * C := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa using hC z) (abs_nonneg _)
    exact (abs_le.1 h1).1
  set T : ℝ → ℝ := fun t => ∫ v in (0 : ℝ)..t, w (a.η v) with hT
  have hTsub : ∀ s t, T t - T s = ∫ v in s..t, w (a.η v) := fun s t =>
    intervalIntegral.integral_interval_sub_left (hwa.intervalIntegrable 0 t) (hwa.intervalIntegrable 0 s)
  have hlow : ∀ s t, s ≤ t → c * (t - s) ≤ T t - T s := by
    intro s t hst
    rw [hTsub]
    have := intervalIntegral.integral_mono_on hst (intervalIntegrable_const (μ := volume) (c := c)) (hwa.intervalIntegrable s t)
      (fun x _ => hcw (a.η x))
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  have hmono : StrictMono T := fun s t hst => by
    have := hlow s t hst.le
    have := mul_pos hc (sub_pos.2 hst)
    linarith
  have hT0 : T 0 = 0 := intervalIntegral.integral_same
  have hTc : Continuous T := intervalIntegral.continuous_primitive (fun s t => hwa.intervalIntegrable s t) 0
  have htop : Tendsto T atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hc)
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := hlow 0 t ht
    rw [hT0, sub_zero, sub_zero] at this
    exact this
  have hbot : Tendsto T atBot atBot := by
    refine tendsto_atBot_mono' atBot ?_ (tendsto_id.const_mul_atBot hc)
    filter_upwards [eventually_le_atBot 0] with t ht
    have := hlow t 0 ht
    rw [hT0, zero_sub, zero_sub, mul_neg, neg_le_neg_iff] at this
    exact this
  set e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective T (hTc.surjective htop hbot) with he
  have hecoe : ∀ t, e t = T t := fun t => rfl
  have he0 : e.symm 0 = 0 := by
    apply e.injective
    rw [e.apply_symm_apply, hecoe, hT0]
  set ν : Measure ℂ := μ.withDensity fun z => ENNReal.ofReal (w z) with hν
  have hmt : MeasureTime ν (retime a e.symm) := by
    intro s t hst
    have hI : (retime a e.symm).interval s t = a.η '' Icc (e.symm s) (e.symm t) := by
      unfold IGBlueprint.Contour.interval retime
      rw [image_comp, OrderIso.image_Icc]
    have hst' : e.symm s ≤ e.symm t := e.symm.monotone hst
    have hcpt : IsCompact (a.η '' Icc (e.symm s) (e.symm t)) := isCompact_Icc.image ha
    have hfin : μ (a.η '' Icc (e.symm s) (e.symm t)) ≠ ⊤ := by
      have := hμ _ _ hst'
      unfold IGBlueprint.Contour.interval at this
      rw [this]; exact ENNReal.ofReal_ne_top
    have hint : IntegrableOn w (a.η '' Icc (e.symm s) (e.symm t)) μ := by
      obtain ⟨D, hD⟩ := hcpt.exists_bound_of_continuousOn hw.continuousOn
      exact Measure.integrableOn_of_bounded hfin hw.aestronglyMeasurable
        (ae_restrict_of_forall_mem hcpt.measurableSet hD)
    rw [hI, hν, withDensity_apply _ hcpt.measurableSet,
      ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun z => (Real.exp_pos _).le),
      integral_interval μ a ha hμ w hw _ _ hst', ← hTsub, ← hecoe, ← hecoe, e.apply_symm_apply, e.apply_symm_apply]
  refine ⟨e.symm, he0, fun t => rfl, ?_⟩
  refine Sfc.clocked_unique hmt (σ.trans e) ?_ ?_
  · rw [OrderIso.trans_apply, hσ, hecoe, hT0]
  · unfold retime
    congr 1
    funext x
    simp only [Function.comp_apply, OrderIso.trans_apply, OrderIso.symm_apply_apply]

end MoT.Pf.S17_N17W
