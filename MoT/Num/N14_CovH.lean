import MoT.Num.N14_CovG

/-! # Conformal covariance of the intensity measure -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14.Cov

open MoT MoT.Anc MoT.Sk15

/-- **14.3, covariance.** `Λ_{f(E)} = f_*(|f'|^d Λ_E)` for a conformal change of upper half neighbourhoods of a real interval with
positive boundary derivative, whenever the local limits exist with their almost sure properties for both sets. -/
theorem n14_3_cov {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (E E' : Set ℝ) (hE : IsClosed E)
    (hE' : IsClosed E') (N : Set ℂ) (hN : IsOpen N) (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f N) (hi : InjOn f N)
    (hreal : ∀ t : ℝ, (t : ℂ) ∈ N → (f t).im = 0 ∧ 0 < (deriv f t).re ∧ (deriv f t).im = 0)
    (hup : ∀ z ∈ N, 0 < z.im → 0 < (f z).im) (x y R R' : ℝ) (hx : 0 < x) (hxy : x < y) (hy : y < R)
    (hI : ∀ t ∈ Icc x y, (t : ℂ) ∈ N) (hx' : 0 < (f x).re) (hy' : (f y).re < R')
    (hEE : ∀ t ∈ Icc x y, t ∈ E ↔ (f t).re ∈ E')
    (hg : CountGood γ w (Ioo x y) E R) (hg' : CountGood γ w (Ioo (f x).re (f y).re) E' R')
    (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    lam γ w (Ioo (f x).re (f y).re) E' R' φ =
      lam γ w (Ioo x y) E R (fun t => φ (f t).re * ENNReal.ofReal (‖deriv f t‖ ^ dExp γ w)) := by
  have hcont : ContinuousOn (fun t : ℝ => (f t).re) (Icc x y) := fun t ht =>
    (Complex.continuous_re.continuousAt.comp
      ((hf _ (hI t ht)).continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hmono : StrictMonoOn (fun t : ℝ => (f t).re) (Icc x y) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc x y) hcont fun t ht => ?_
    have ht' : t ∈ Icc x y := interior_subset ht
    have h := ((hf _ (hI t ht')).differentiableAt.hasDerivAt).real_of_complex
    rw [h.deriv]
    exact (hreal t (hI t ht')).2.1
  set g : ℝ → ℝ := (Ioo x y).indicator (fun t => (f t).re) with hgdef
  have hgm : Measurable g := by
    rw [hgdef, ← piecewise_eq_indicator]
    exact (hcont.mono Ioo_subset_Icc_self).measurable_piecewise continuousOn_const measurableSet_Ioo
  have hgJ : ∀ t ∈ Ioo x y, g t = (f t).re := fun t ht => indicator_of_mem ht _
  set dens : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (‖deriv f t‖ ^ dExp γ w) with hdens
  have hdm : Measurable dens :=
    (((measurable_deriv f).comp Complex.measurable_ofReal).norm.pow_const _).ennreal_ofReal
  set k' : ℝ≥0∞ := ENNReal.ofReal (R' ^ (-(cExp γ w ^ 2))) with hk'
  set k : ℝ≥0∞ := ENNReal.ofReal (R ^ (-(cExp γ w ^ 2))) with hk
  set μ1 : Measure ℝ := k' • (fieldR R').bind (mLim γ w (Ioo (f x).re (f y).re) E') with hμ1
  set μ0 : Measure ℝ := k • (fieldR R).bind (mLim γ w (Ioo x y) E) with hμ0
  set μ2 : Measure ℝ := (μ0.withDensity dens).map g with hμ2
  -- `lam` is the integral against the two measures
  have lam1 : ∀ ψ : ℝ → ℝ≥0∞, Measurable ψ →
      lam γ w (Ioo (f x).re (f y).re) E' R' ψ = ∫⁻ t, ψ t ∂μ1 := by
    intro ψ hψ
    rw [hμ1, lintegral_smul_measure, Measure.lintegral_bind hg'.meas hψ.aemeasurable]
    rfl
  have lam0 : ∀ ψ : ℝ → ℝ≥0∞, Measurable ψ → lam γ w (Ioo x y) E R ψ = ∫⁻ t, ψ t ∂μ0 := by
    intro ψ hψ
    rw [hμ0, lintegral_smul_measure, Measure.lintegral_bind hg.meas hψ.aemeasurable]
    rfl
  -- the supports
  have supp : ∀ (J E₁ : Set ℝ) (h : HField), mLim γ w J E₁ h Jᶜ = 0 := by
    intro J E₁ h
    unfold mLim
    split_ifs with H
    · exact H.choose_spec.supp
    · rfl
  have lam2 : ∀ ψ : ℝ → ℝ≥0∞, Measurable ψ →
      lam γ w (Ioo x y) E R (fun t => ψ (f t).re * dens t) = ∫⁻ t, ψ t ∂μ2 := by
    intro ψ hψ
    have e : lam γ w (Ioo x y) E R (fun t => ψ (f t).re * dens t) =
        lam γ w (Ioo x y) E R (fun t => dens t * ψ (g t)) := by
      unfold lam
      congr 1
      refine lintegral_congr fun h => lintegral_congr_ae ?_
      have hJ : ∀ᵐ t ∂mLim γ w (Ioo x y) E h, t ∈ Ioo x y := ae_iff.2 (supp _ _ h)
      filter_upwards [hJ] with t ht
      rw [hgJ t ht, mul_comm]
    have m1 : Measurable fun t => dens t * ψ (g t) := hdm.mul (hψ.comp hgm)
    rw [e, lam0 _ m1, hμ2, lintegral_map hψ hgm]
    exact (lintegral_withDensity_eq_lintegral_mul μ0 hdm (hψ.comp hgm)).symm
  have mφ : Measurable fun t => φ t := hφ
  rw [lam1 φ mφ, lam2 φ mφ]
  suffices μ1 = μ2 by rw [this]
  -- both are carried by the image interval
  have z1 : μ1 (Ioo (f x).re (f y).re)ᶜ = 0 := by
    rw [hμ1, Measure.smul_apply, Measure.bind_apply measurableSet_Ioo.compl hg'.meas]
    simp [supp]
  have z0 : μ0 (Ioo x y)ᶜ = 0 := by
    rw [hμ0, Measure.smul_apply, Measure.bind_apply measurableSet_Ioo.compl hg.meas]
    simp [supp]
  have z2 : μ2 (Ioo (f x).re (f y).re)ᶜ = 0 := by
    rw [hμ2, Measure.map_apply hgm measurableSet_Ioo.compl]
    refine withDensity_absolutelyContinuous μ0 dens (measure_mono_null (t := (Ioo x y)ᶜ) ?_ z0)
    intro t ht htJ
    refine ht ?_
    change g t ∈ Ioo (f x).re (f y).re
    rw [hgJ t htJ]
    exact ⟨hmono (left_mem_Icc.2 (htJ.1.trans htJ.2).le) (Ioo_subset_Icc_self htJ) htJ.1,
      hmono (Ioo_subset_Icc_self htJ) (right_mem_Icc.2 (htJ.1.trans htJ.2).le) htJ.2⟩
  -- they agree near every point of it
  have loc : ∀ a' ∈ Ioo (f x).re (f y).re, ∃ c d : ℝ, c < a' ∧ a' < d ∧
      μ1.restrict (Ioo c d) = μ2.restrict (Ioo c d) := by
    intro a' ha'
    obtain ⟨p, q, hp, hpa, haq, hq, hb⟩ := local_eq hγ hw' E E' N hN f hf hi hreal x y R R' hx hxy hy hI hx' hy'
      hEE hg hg' a' ha'
    have eq : ∀ χ : ℝ → ℝ, Continuous χ → HasCompactSupport χ → tsupport χ ⊆ Ioo p q → (∀ t, 0 ≤ χ t) →
        ∫⁻ t, ENNReal.ofReal (χ t) ∂μ1 = ∫⁻ t, ENNReal.ofReal (χ t) ∂μ2 := by
      intro χ h1 h2 h3 h4
      have m : Measurable fun t => ENNReal.ofReal (χ t) := h1.measurable.ennreal_ofReal
      rw [← lam1 _ m, ← lam2 _ m]
      exact hb χ h1 h2 h3 h4
    have fin1 : μ1 (Ioo p q) < ⊤ := by
      refine (measure_mono Ioo_subset_Icc_self).trans_lt ?_
      rw [hμ1, Measure.smul_apply, Measure.bind_apply measurableSet_Icc hg'.meas, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (hg'.mean _ isCompact_Icc (Icc_subset_Ioo hp hq))
    -- a bump equal to one on a smaller interval
    set p1 : ℝ := (p + a') / 2 with hp1
    set q1 : ℝ := (a' + q) / 2 with hq1
    set p0 : ℝ := (p + p1) / 2 with hp0
    set q0 : ℝ := (q1 + q) / 2 with hq0
    set e : ℝ := min (p1 - p0) (q0 - q1) with he
    have he0 : 0 < e := lt_min (by rw [hp0, hp1]; linarith) (by rw [hq0, hq1]; linarith)
    set χ : ℝ → ℝ := fun t => max 0 (min 1 (min (t - p0) (q0 - t) / e)) with hχ
    have hχc : Continuous χ := continuous_const.max (continuous_const.min
      (((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id)).div_const _))
    have hχK : ∀ t, χ t ≠ 0 → t ∈ Icc p0 q0 := by
      intro t ht
      by_contra h
      refine ht ?_
      have hm : min (t - p0) (q0 - t) ≤ 0 := by
        rcases not_and_or.1 h with h | h
        · exact (min_le_left _ _).trans (by linarith [not_le.1 h])
        · exact (min_le_right _ _).trans (by linarith [not_le.1 h])
      exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg hm he0.le))
    have hsub : Icc p0 q0 ⊆ Ioo p q := Icc_subset_Ioo (by rw [hp0, hp1]; linarith) (by rw [hq0, hq1]; linarith)
    have hχs : tsupport χ ⊆ Ioo p q := (closure_minimal hχK isClosed_Icc).trans hsub
    have hχcs : HasCompactSupport χ := HasCompactSupport.intro isCompact_Icc fun t ht =>
      by_contra fun h => ht (hχK t h)
    have hχ1 : ∀ t ∈ Ioo p1 q1, χ t = 1 := by
      intro t ht
      have h1 : e ≤ t - p0 := (min_le_left _ _).trans (by linarith [ht.1])
      have h2 : e ≤ q0 - t := (min_le_right _ _).trans (by linarith [ht.2])
      have h3 : 1 ≤ min (t - p0) (q0 - t) / e := (one_le_div he0).2 (le_min h1 h2)
      rw [hχ]
      dsimp only
      rw [min_eq_left h3, max_eq_right zero_le_one]
    have hχle : ∀ t, χ t ≤ 1 := fun t => max_le zero_le_one (min_le_left _ _)
    have fin2 : μ2 (Ioo p1 q1) < ⊤ := by
      have h1 : μ2 (Ioo p1 q1) ≤ ∫⁻ t, ENNReal.ofReal (χ t) ∂μ2 := by
        rw [← lintegral_indicator_one measurableSet_Ioo]
        refine lintegral_mono fun t => ?_
        by_cases ht : t ∈ Ioo p1 q1
        · rw [indicator_of_mem ht, hχ1 t ht]
          simp
        · rw [indicator_of_notMem ht]
          exact bot_le
      have h2 : ∫⁻ t, ENNReal.ofReal (χ t) ∂μ1 ≤ μ1 (Ioo p q) := by
        rw [← lintegral_indicator_one measurableSet_Ioo]
        refine lintegral_mono fun t => ?_
        by_cases ht : t ∈ Ioo p q
        · rw [indicator_of_mem ht]
          exact ENNReal.ofReal_le_one.2 (hχle t)
        · have h0 : χ t = 0 := by_contra fun h => ht (hsub (hχK t h))
          simp [h0]
      rw [← eq χ hχc hχcs hχs fun t => le_max_left _ _] at h1
      exact (h1.trans h2).trans_lt fin1
    have hpp : p < p1 := by rw [hp1]; linarith
    have hqq : q1 < q := by rw [hq1]; linarith
    refine ⟨p1, q1, by rw [hp1]; linarith, by rw [hq1]; linarith, ?_⟩
    refine restrict_eq_of_bumps ((measure_mono (Ioo_subset_Ioo hpp.le hqq.le)).trans_lt fin1) fin2
      fun ψ h1 h2 h3 h4 => ?_
    exact eq ψ h1 h2 (h3.trans (Ioo_subset_Ioo hpp.le hqq.le)) h4
  -- patch
  have hJ : μ1.restrict (Ioo (f x).re (f y).re) = μ2.restrict (Ioo (f x).re (f y).re) := by
    choose! c d hc hd heq using loc
    obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun a : Ioo (f x).re (f y).re => Ioo (c a) (d a)) fun _ => isOpen_Ioo
    have hsub : Ioo (f x).re (f y).re ⊆ ⋃ a ∈ T, Ioo (c (a : ℝ)) (d a) := by
      rw [hT]
      intro t ht
      exact mem_iUnion.2 ⟨⟨t, ht⟩, hc t ht, hd t ht⟩
    have h := (Measure.restrict_biUnion_congr (μ := μ1) (ν := μ2)
      (t := fun a : Ioo (f x).re (f y).re => Ioo (c a) (d a)) hTc).2 fun a _ => heq a a.2
    have h' := congrArg (fun m : Measure ℝ => m.restrict (Ioo (f x).re (f y).re)) h
    simp only [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 hsub] at h'
    exact h'
  rw [← Measure.restrict_eq_self_of_ae_mem (μ := μ1) (ae_iff.2 z1),
    ← Measure.restrict_eq_self_of_ae_mem (μ := μ2) (ae_iff.2 z2), hJ]

end MoT.N14.Cov
