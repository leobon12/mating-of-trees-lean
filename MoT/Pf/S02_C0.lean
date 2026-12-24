import QuantumZipper.Proofs.Probability.TailTrivial
import MoT.Pf.S02_C0b

/-!
# Section 2, piece C0: planar Brownian tools

Whitening, the strong Markov property at finite stopping times, symmetries, oscillation and the germ law.
The statements on the linear map and on symmetries are proved in `MoT.Pf.S02_C0b`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.Pf.S02_C0

open MoT.Lev InteractingSLE InteractingSLE.Sec2.Restart

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-! ## Planar Brownian motion -/

lemma isProbabilityMeasure_planar {B : ℝ≥0 → Ω → ℂ} (hB : IsPlanarBrownian 𝓕 B P) :
    IsProbabilityMeasure P := by
  have hm : Measurable fun ω => B 0 ω - B 0 ω :=
    ((hB.measurable 0).mono (𝓕.le 0) le_rfl).sub ((hB.measurable 0).mono (𝓕.le 0) le_rfl)
  have : IsProbabilityMeasure (P.map fun ω => B 0 ω - B 0 ω) := by
    rw [hB.map_sub 0 0 le_rfl]; infer_instance
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).1 this

lemma incProc_planar {B : ℝ≥0 → Ω → ℂ} (hB : IsPlanarBrownian 𝓕 B P) : IncProc 𝓕 B P := by
  have := isProbabilityMeasure_planar hB
  refine incProc_of_increments hB.measurable hB.continuous hB.indep fun t a b hab => ?_
  rw [hB.map_sub _ _ (add_le_add le_rfl hab), hB.map_sub _ _ hab, add_tsub_add_eq_tsub_left]

lemma indep_comap_ae {β : Type*} [MeasurableSpace β] {m : MeasurableSpace Ω} {f g : Ω → β}
    (hfg : f =ᵐ[P] g) (h : Indep (MeasurableSpace.comap f inferInstance) m P) :
    Indep (MeasurableSpace.comap g inferInstance) m P := by
  rw [Indep_iff] at h ⊢
  rintro _ G ⟨D, hD, rfl⟩ hG
  have e : (g ⁻¹' D : Set Ω) =ᵐ[P] f ⁻¹' D := by
    filter_upwards [hfg] with ω hω
    show (g ω ∈ D) = (f ω ∈ D)
    rw [hω]
  rw [measure_congr e, measure_congr (e.inter (EventuallyEq.refl _ G))]
  exact h _ _ ⟨D, hD, rfl⟩ hG

/-! ## (a) whitening of the process -/

/-- The law of a whitened increment. -/
lemma map_whiten_sub {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {Z : ℝ≥0 → Ω → ℝ × ℝ}
    (hZ : IsPlanarBM σ ρ Z P) (s t : ℝ≥0) (hst : s ≤ t) :
    P.map (fun ω => whiten σ ρ (Z t ω - Z s ω)) = planarGaussian (t - s) := by
  have := hZ.gauss.isProbabilityMeasure
  have hs := sin_angle_pos hρ
  set c : ℝ := Real.cos (angle ρ) with hc
  set q : ℝ := Real.sin (angle ρ) with hq
  have hcρ : c = -ρ := cos_angle hρ
  have hq2 : q ^ 2 = 1 - ρ ^ 2 := by
    have := Real.sin_sq_add_cos_sq (angle ρ)
    rw [← hc, ← hq, hcρ] at this
    linear_combination this
  set V : Bool → Ω → ℝ := fun b ω => cr b (Z t ω) - cr b (Z s ω) with hV
  have hVm : ∀ b, MemLp (V b) 2 P := fun b => (memLp_cr hZ.gauss b t).sub (memLp_cr hZ.gauss b s)
  have hVc : ∀ b b', cov[V b, V b'; P] = kc ρ b b' * σ ^ 2 * ((t : ℝ) - s) := by
    intro b b'
    have h : (s : ℝ) ≤ t := hst
    simp only [hV]
    rw [cov_diff hZ.gauss, cov_cr hZ, cov_cr hZ, cov_cr hZ, cov_cr hZ, min_self, min_self,
      min_eq_right h, min_eq_left h]
    ring
  have hVmean : ∀ b, ∫ ω, V b ω ∂P = 0 := fun b => by
    simp only [hV]
    rw [integral_sub ((memLp_cr hZ.gauss b _).integrable one_le_two)
      ((memLp_cr hZ.gauss b _).integrable one_le_two), mean_cr hZ, mean_cr hZ, sub_zero]
  set a₁ : ℝ := (σ * q)⁻¹ with ha₁
  set a₂ : ℝ := c * (σ * q)⁻¹ with ha₂
  set X : Ω → ℝ := fun ω => a₁ * V true ω + a₂ * V false ω with hX
  set Y : Ω → ℝ := fun ω => σ⁻¹ * V false ω with hY
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (a₁ • cr true + a₂ • cr false).prod (σ⁻¹ • cr false) with hL
  have hXY : HasGaussianLaw (fun ω => (X ω, Y ω)) P := by
    have h := (hZ.gauss.hasGaussianLaw_fun_sub (s := t) (t := s)).map_fun L
    have e : (fun ω => (X ω, Y ω)) = fun ω => L (Z t ω - Z s ω) := by
      funext ω
      refine Prod.ext ?_ ?_ <;>
        simp only [hX, hY, hV, hL, ContinuousLinearMap.prod_apply, add_apply, FunLike.coe_smul,
          Pi.smul_apply, smul_eq_mul, map_sub, Prod.fst_sub, Prod.snd_sub] <;> ring
    rw [e]; exact h
  have hXm : MemLp X 2 P := ((hVm true).const_mul a₁).add ((hVm false).const_mul a₂)
  have hYm : MemLp Y 2 P := (hVm false).const_mul σ⁻¹
  have hXmean : ∫ ω, X ω ∂P = 0 := by
    simp only [hX]
    rw [integral_add (((hVm true).integrable one_le_two).const_mul _)
      (((hVm false).integrable one_le_two).const_mul _), integral_const_mul, integral_const_mul,
      hVmean, hVmean, mul_zero, mul_zero, add_zero]
  have hYmean : ∫ ω, Y ω ∂P = 0 := by
    simp only [hY]
    rw [integral_const_mul, hVmean, mul_zero]
  have h1 : MemLp (fun ω => a₁ * V true ω) 2 P := (hVm true).const_mul a₁
  have h2 : MemLp (fun ω => a₂ * V false ω) 2 P := (hVm false).const_mul a₂
  have hXvar : Var[X; P] = (t : ℝ) - s := by
    rw [← covariance_self hXm.aemeasurable]
    simp only [hX]
    rw [covariance_fun_add_left h1 h2 (by exact h1.add h2),
      covariance_fun_add_right h1 h1 h2, covariance_fun_add_right h2 h1 h2]
    simp only [covariance_const_mul_left, covariance_const_mul_right, hVc, kc, ite_true,
      Bool.true_eq_false, Bool.false_eq_true, ite_false, ha₁, ha₂, hcρ]
    have hσ' := hσ.ne'
    have hq' := hs.ne'
    field_simp
    linear_combination (-((t : ℝ) - s)) * hq2
  have hYvar : Var[Y; P] = (t : ℝ) - s := by
    rw [← covariance_self hYm.aemeasurable]
    simp only [hY]
    rw [covariance_const_mul_left, covariance_const_mul_right, hVc]
    simp only [kc, ite_true]
    have hσ' := hσ.ne'
    field_simp
  have hcov : cov[X, Y; P] = 0 := by
    simp only [hX, hY]
    rw [covariance_fun_add_left h1 h2 (by exact (hVm false).const_mul σ⁻¹)]
    simp only [covariance_const_mul_left, covariance_const_mul_right, hVc, kc, ite_true,
      Bool.true_eq_false, ite_false, ha₁, ha₂, hcρ]
    ring
  have hind : IndepFun X Y P := hXY.indepFun_of_covariance_eq_zero hcov
  have hlaw : ∀ W : Ω → ℝ, HasGaussianLaw W P → ∫ ω, W ω ∂P = 0 → Var[W; P] = (t : ℝ) - s →
      P.map W = gaussianReal 0 (t - s) := by
    intro W hW hm hv
    have hWa := hW.aemeasurable
    rw [IsGaussian.eq_gaussianReal _ hW.isGaussian_map]
    congr 1
    · rw [integral_map hWa aestronglyMeasurable_id]; exact hm
    · rw [variance_id_map hWa, hv, ← NNReal.coe_sub hst, Real.toNNReal_coe]
  have hpair : P.map (fun ω => (X ω, Y ω)) = (gaussianReal 0 (t - s)).prod (gaussianReal 0 (t - s)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable).1 hind,
      hlaw X hXY.fst hXmean hXvar, hlaw Y hXY.snd hYmean hYvar]
  have e : (fun ω => whiten σ ρ (Z t ω - Z s ω)) =
      Complex.measurableEquivRealProd.symm ∘ fun ω => (X ω, Y ω) := by
    funext ω
    refine Complex.ext ?_ ?_
    · rw [whiten_re, ← hc, ← hq]
      show _ = X ω
      simp only [hX, hV, ha₁, ha₂, cr, cond_true, cond_false, Prod.fst_sub, Prod.snd_sub,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      ring
    · rw [whiten_im]
      show _ = Y ω
      simp only [hY, hV, cr, cond_false, Prod.snd_sub, ContinuousLinearMap.coe_snd']
      ring
  unfold planarGaussian
  rw [e, ← hpair, AEMeasurable.map_map_of_aemeasurable
    Complex.measurableEquivRealProd.symm.measurable.aemeasurable hXY.aemeasurable]

theorem isPlanarBrownian_whiten {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {Z : ℝ≥0 → Ω → ℝ × ℝ}
    (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) :
    ∃ B : ℝ≥0 → Ω → ℂ, IsPlanarBrownian 𝓕 B P ∧ (∀ ω, B 0 ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ t, B t ω = whiten σ ρ (Z t ω) := by
  classical
  have hgood : ∀ᵐ ω ∂P, Continuous (path Z ω) ∧ Z 0 ω = 0 := hZ.cont.and (ae_eval_zero hZ)
  set N : Set Ω := toMeasurable P {ω | ¬(Continuous (path Z ω) ∧ Z 0 ω = 0)} with hN
  have hN0 : P N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hgood
  have hNg : ∀ ω, ω ∉ N → Continuous (path Z ω) ∧ Z 0 ω = 0 := by
    intro ω hω
    by_contra hc
    exact hω (subset_toMeasurable _ _ hc)
  have hNF : ∀ t, MeasurableSet[𝓕 t] N := fun t =>
    𝓕.mono zero_le _ (h𝓕.null N (measurableSet_toMeasurable _ _) hN0)
  set B : ℝ≥0 → Ω → ℂ := fun t ω => if ω ∈ N then 0 else whiten σ ρ (Z t ω) with hB
  have hae : ∀ᵐ ω ∂P, ∀ t, B t ω = whiten σ ρ (Z t ω) := by
    have : ∀ᵐ ω ∂P, ω ∉ N := by
      rw [ae_iff]; simpa using hN0
    filter_upwards [this] with ω hω t
    simp only [hB, ite_eq_right hω]
  have hsub : ∀ s t, (fun ω => whiten σ ρ (Z t ω - Z s ω)) =ᵐ[P] fun ω => B t ω - B s ω :=
    fun s t => hae.mono fun ω h => by simp only [h, whiten_sub]
  refine ⟨B, ⟨fun t => ?_, fun ω => ?_, fun s t hst => ?_, fun s t hst => ?_⟩, fun ω => ?_, hae⟩
  · exact Measurable.ite (hNF t) measurable_const
      ((continuous_whiten σ ρ).measurable.comp (h𝓕.adapted t))
  · by_cases hω : ω ∈ N
    · simp only [hB, ite_eq_left hω]; exact continuous_const
    · simp only [hB, ite_eq_right hω]
      exact (continuous_whiten σ ρ).comp (hNg ω hω).1
  · refine indep_comap_ae (hsub s t) (indep_of_indep_of_le_left (h𝓕.indep s).symm ?_)
    have e : (fun ω => whiten σ ρ (Z t ω - Z s ω)) =
        (fun x : ℝ≥0 → ℝ × ℝ => whiten σ ρ (x (t - s))) ∘ fun ω u => Z (s + u) ω - Z s ω := by
      funext ω
      simp only [Function.comp_apply, add_tsub_cancel_of_le hst]
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      ((continuous_whiten σ ρ).measurable.comp (measurable_pi_apply _)).comap_le
  · rw [← Measure.map_congr (hsub s t)]
    exact map_whiten_sub hσ hρ hZ s t hst
  · by_cases hω : ω ∈ N
    · simp only [hB, ite_eq_left hω]
    · simp only [hB, ite_eq_right hω, (hNg ω hω).2, whiten_zero]

/-! ## (b) strong Markov at finite stopping times -/

theorem isPlanarBrownian_restart {B : ℝ≥0 → Ω → ℂ} (hB : IsPlanarBrownian 𝓕 B P) (S : Ω → ℝ≥0)
    (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) :
    IsPlanarBrownian (InteractingSLE.Sec2.Restart.restartFiltration 𝓕 S hS)
      (fun u ω => B (S ω + u) ω - B (S ω) ω) P := by
  have := isProbabilityMeasure_planar hB
  obtain ⟨h, hlaw, -⟩ := (incProc_planar hB).restart S hS
  refine ⟨h.meas, h.cont, fun s t hst => ?_, fun s t hst => ?_⟩
  · refine indep_of_indep_of_le_left (h.fut s).symm ?_
    set Y : ℝ≥0 → Ω → ℂ := fun u ω => B (S ω + u) ω - B (S ω) ω
    have e : (fun ω => Y t ω - Y s ω) = (fun x : ℝ≥0 → ℂ => x (t - s)) ∘ incPath Y s := by
      funext ω
      simp only [Function.comp_apply, incPath, add_tsub_cancel_of_le hst]
    change MeasurableSpace.comap (fun ω => Y t ω - Y s ω) inferInstance ≤ _
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  · have hF : Measurable fun x : ℝ≥0 → ℂ => x t - x s :=
      (measurable_pi_apply t).sub (measurable_pi_apply s)
    have h1 := congrArg (Measure.map fun x : ℝ≥0 → ℂ => x t - x s) hlaw
    rw [Measure.map_map hF (Measurable.of_eval fun u => h.measurable u),
      Measure.map_map hF (measurable_incPath (incProc_planar hB).measurable 0)] at h1
    have e : (fun x : ℝ≥0 → ℂ => x t - x s) ∘ incPath B 0 = fun ω => B t ω - B s ω := by
      funext ω
      simp only [Function.comp_apply, incPath, zero_add, sub_sub_sub_cancel_right]
    rw [e, hB.map_sub s t hst] at h1
    exact h1

theorem indep_restart {B : ℝ≥0 → Ω → ℂ} (hB : IsPlanarBrownian 𝓕 B P) (S : Ω → ℝ≥0)
    (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) :
    Indep hS.measurableSpace
      (MeasurableSpace.comap (fun ω (u : ℝ≥0) => B (S ω + u) ω - B (S ω) ω) MeasurableSpace.pi) P := by
  have := isProbabilityMeasure_planar hB
  exact ((incProc_planar hB).restart S hS).2.2

/-- Equality in law of the paths preserves the property of being a correlated Brownian motion. -/
lemma isPlanarBM_of_law {σ ρ : ℝ} {Z Y : ℝ≥0 → Ω → ℝ × ℝ} (hZ : IsPlanarBM σ ρ Z P)
    (hZm : ∀ t, Measurable (Z t)) (hYm : ∀ t, Measurable (Y t))
    (hlaw : P.map (fun ω t => Y t ω) = P.map (fun ω t => Z t ω))
    (hY : ∀ ω, Continuous fun t => Y t ω) : IsPlanarBM σ ρ Y P := by
  have hZp : Measurable fun ω t => Z t ω := Measurable.of_eval hZm
  have hYp : Measurable fun ω t => Y t ω := Measurable.of_eval hYm
  have key : ∀ {β : Type} [MeasurableSpace β] (F : (ℝ≥0 → ℝ × ℝ) → β), Measurable F →
      P.map (fun ω => F fun t => Y t ω) = P.map (fun ω => F fun t => Z t ω) := by
    intro β _ F hF
    have h := congrArg (Measure.map F) hlaw
    rwa [Measure.map_map hF hYp, Measure.map_map hF hZp] at h
  have hgauss : IsGaussianProcess Y P := by
    refine ⟨fun I => { aemeasurable := ?_, isGaussian_map := ?_ }⟩
    · exact ((Finset.measurable_restrict I).comp hYp).aemeasurable
    have h := congrArg (Measure.map (fun x : ℝ≥0 → ℝ × ℝ => I.restrict x)) hlaw
    rw [Measure.map_map (Finset.measurable_restrict I) hYp,
      Measure.map_map (Finset.measurable_restrict I) hZp] at h
    change IsGaussian (P.map ((fun x : ℝ≥0 → ℝ × ℝ => I.restrict x) ∘ fun ω t => Y t ω))
    rw [h]
    exact (hZ.gauss.hasGaussianLaw I).isGaussian_map
  have hint : ∀ (F : (ℝ≥0 → ℝ × ℝ) → ℝ), Measurable F →
      ∫ ω, F (fun t => Y t ω) ∂P = ∫ ω, F (fun t => Z t ω) ∂P := by
    intro F hF
    rw [← integral_map (φ := fun ω t => Y t ω) (f := F) hYp.aemeasurable hF.aestronglyMeasurable,
      ← integral_map (φ := fun ω t => Z t ω) (f := F) hZp.aemeasurable hF.aestronglyMeasurable,
      hlaw]
  have hev : ∀ (b : Bool) (t : ℝ≥0), Measurable fun x : ℝ≥0 → ℝ × ℝ => cr b (x t) := fun b t =>
    (cr b).continuous.measurable.comp (measurable_pi_apply t)
  have hmean : ∀ b t, ∫ ω, cr b (Y t ω) ∂P = 0 := fun b t => by
    rw [hint _ (hev b t), mean_cr hZ]
  refine isPlanarBM_of_cov hgauss hmean (fun b b' s t => ?_) (ae_of_all _ hY)
  have hm2 : Measurable fun x : ℝ≥0 → ℝ × ℝ => cr b (x s) * cr b' (x t) := (hev b s).mul (hev b' t)
  rw [← cov_cr hZ b b' s t]
  unfold covariance
  rw [hmean, hmean, mean_cr hZ, mean_cr hZ]
  simp only [sub_zero]
  exact hint _ hm2

theorem isPlanarBM_restart {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {Z : ℝ≥0 → Ω → ℝ × ℝ}
    (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) (hc : ∀ ω, Continuous fun t => Z t ω) (S : Ω → ℝ≥0)
    (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) :
    IsPlanarBM σ ρ (fun u ω => Z (S ω + u) ω - Z (S ω) ω) P ∧
      IsIncrFilt (InteractingSLE.Sec2.Restart.restartFiltration 𝓕 S hS) (fun u ω => Z (S ω + u) ω - Z (S ω) ω) P ∧
      Indep hS.measurableSpace
        (MeasurableSpace.comap (fun ω (u : ℝ≥0) => Z (S ω + u) ω - Z (S ω) ω) MeasurableSpace.pi) P := by
  have := hZ.gauss.isProbabilityMeasure
  have hZm : ∀ t, Measurable (Z t) := fun t => (h𝓕.adapted t).mono (𝓕.le t) le_rfl
  have hZI : IncProc 𝓕 Z P := by
    refine ⟨h𝓕.adapted, hc, h𝓕.indep, fun t => ?_⟩
    obtain ⟨B, hB, -, hae⟩ := isPlanarBrownian_whiten hσ hρ hZ h𝓕
    have hBI := incProc_planar hB
    set Φ : (ℝ≥0 → ℂ) → (ℝ≥0 → ℝ × ℝ) := fun x u => unwhiten σ ρ (x u) with hΦ
    have hΦm : Measurable Φ := Measurable.of_eval fun u =>
      (measurable_unwhiten σ ρ).comp (measurable_pi_apply u)
    have e : ∀ s, P.map (incPath Z s) = (P.map (incPath B s)).map Φ := by
      intro s
      rw [Measure.map_map hΦm (measurable_incPath hBI.measurable s)]
      refine Measure.map_congr (hae.mono fun ω h => ?_)
      funext u
      simp only [hΦ, Function.comp_apply, incPath, h, ← whiten_sub, unwhiten_whiten hσ hρ]
    rw [e, e, hBI.stat]
  obtain ⟨h, hlaw, hind⟩ := hZI.restart S hS
  refine ⟨?_, ⟨h.meas, h.fut, fun A hA h0 => ?_⟩, hind⟩
  · refine isPlanarBM_of_law hZ hZm h.measurable (hlaw.trans ?_) h.cont
    refine Measure.map_congr ((ae_eval_zero hZ).mono fun ω h0 => ?_)
    funext u
    simp only [incPath, zero_add, h0, sub_zero]
  · refine measurableSpace_le_restartFiltration hS 0 _ ?_
    refine (hS.measurableSet A).2 ⟨le_iSup (fun t => (𝓕 t : MeasurableSpace Ω)) 0 _ (h𝓕.null A hA h0),
      fun i => ?_⟩
    refine (𝓕.mono zero_le _ (h𝓕.null A hA h0)).inter (hS i)

theorem isStoppingTime_toNNReal (hN : ∀ A, MeasurableSet A → P A = 0 → MeasurableSet[𝓕 0] A) (τ : Ω → ℝ≥0∞)
    (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω < ⊤) :
    IsStoppingTime 𝓕 fun ω => ((τ ω).toNNReal : WithTop ℝ≥0) := by
  intro t
  have htop : MeasurableSet {ω | τ ω = ⊤} := by
    have hm : Measurable τ := hτ.measurable'.mono le_rfl le_rfl
    exact hm (measurableSet_singleton _)
  have h0 : P {ω | τ ω = ⊤} = 0 := by
    have := ae_iff.1 hfin
    simpa only [not_lt, top_le_iff] using this
  have e : {ω | ((τ ω).toNNReal : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} =
      {ω | τ ω ≤ (t : WithTop ℝ≥0)} ∪ {ω | τ ω = ⊤} := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, WithTop.coe_le_coe]
    induction h : τ ω using ENNReal.recTopCoe with
    | top => simp
    | coe x =>
      rw [ENNReal.toNNReal_coe]
      simp only [ENNReal.coe_ne_top, or_false]
      exact ENNReal.coe_le_coe.symm
  rw [e]
  exact (hτ t).union (𝓕.mono zero_le _ (hN _ htop h0))

/-! ## (d) oscillation -/

section RealCoordinate

variable {X : ℝ≥0 → Ω → ℝ}

open QuantumZipper.GermZeroOne QuantumZipper.TailTrivial

lemma gaussianReal_Ioi_zero {v : ℝ≥0} (hv : v ≠ 0) : gaussianReal 0 v (Ioi 0) = 2⁻¹ := by
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hsym : gaussianReal 0 v (Ioi 0) = gaussianReal 0 v (Iio 0) := by
    have h : (gaussianReal 0 v).map (fun x => -x) = gaussianReal 0 v := by
      rw [gaussianReal_map_neg, neg_zero]
    conv_lhs => rw [← h]
    rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    congr 1
    ext x
    simp
  have hsum : gaussianReal 0 v (Iio 0) + gaussianReal 0 v (Ioi 0) = 1 := by
    have hd : Disjoint (Iio (0 : ℝ)) (Ioi 0) := Set.disjoint_left.2 fun x (h1 : x < 0) (h2 : 0 < x) => lt_asymm h1 h2
    rw [← measure_union hd measurableSet_Ioi, Iio_union_Ioi, measure_compl (measurableSet_singleton _) (measure_ne_top _ _),
      measure_singleton, measure_univ, tsub_zero]
  rw [← hsym, ← two_mul] at hsum
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at hsum)

/-- A Brownian motion takes positive values at arbitrarily small times. -/
lemma ae_pos_near_zero (hX : IsPreBrownianReal X P) (hm : ∀ t, Measurable (X t))
    (hc : ∀ ω, Continuous fun t => X t ω) (h0 : ∀ ω, X 0 ω = 0) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ t ∈ Ioo 0 (epsSeq n), 0 < X t ω := by
  have := hX.isGaussianProcess.isProbabilityMeasure
  set d : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 with hd
  set E : ℕ → Set Ω := fun n => ⋃ k, {ω | d k ∈ Ioo 0 (epsSeq n) ∧ 0 < X (d k) ω} with hE
  have hmem : ∀ n ω, ω ∈ E n ↔ ∃ t ∈ Ioo 0 (epsSeq n), 0 < X t ω := by
    intro n ω
    constructor
    · intro h
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact ⟨d k, hk⟩
    · rintro ⟨t, ht, hpos⟩
      have hopen : IsOpen (Ioo 0 (epsSeq n) ∩ {s | 0 < X s ω}) :=
        isOpen_Ioo.inter (isOpen_lt continuous_const (hc ω))
      obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open hopen ⟨t, ht, hpos⟩
      exact mem_iUnion.2 ⟨k, hk⟩
  have heps : Antitone epsSeq := fun m n hmn => by
    unfold epsSeq
    gcongr
  have hEanti : Antitone E := by
    intro m n hmn ω h
    obtain ⟨t, ht, hpos⟩ := (hmem n ω).1 h
    exact (hmem m ω).2 ⟨t, ⟨ht.1, ht.2.trans_le (heps hmn)⟩, hpos⟩
  have hEpast : ∀ m n, m ≤ n → MeasurableSet[bmPast X (epsSeq m)] (E n) := by
    intro m n hmn
    refine MeasurableSet.iUnion fun k => ?_
    by_cases h : d k ∈ Ioo 0 (epsSeq n)
    · have e : {ω | d k ∈ Ioo 0 (epsSeq n) ∧ 0 < X (d k) ω} =
          (fun ω (t : Iic (epsSeq m)) => X t ω) ⁻¹'
            {x | 0 < x ⟨d k, h.2.le.trans (heps hmn)⟩} := by
        ext ω; simp [h.1, h.2]
      rw [e]
      exact ⟨_, measurableSet_lt measurable_const (measurable_pi_apply _), rfl⟩
    · have e : {ω | d k ∈ Ioo 0 (epsSeq n) ∧ 0 < X (d k) ω} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun h' => absurd h' h
      rw [e]
      exact @MeasurableSet.empty Ω (bmPast X (epsSeq m))
  have hpastle : ∀ u, bmPast X u ≤ mΩ := fun u =>
    (Measurable.of_eval fun t : Iic u => hm t).comap_le
  have hEm : ∀ n, MeasurableSet (E n) := fun n => hpastle _ _ (hEpast n n le_rfl)
  have hInt : MeasurableSet[⨅ n, bmPast X (epsSeq n)] (⋂ n, E n) := by
    rw [MeasurableSpace.measurableSet_iInf]
    intro m
    have e : (⋂ n, E n) = ⋂ n, E (n + m) :=
      Set.Subset.antisymm (fun ω h => mem_iInter.2 fun n => mem_iInter.1 h (n + m))
        fun ω h => mem_iInter.2 fun n => hEanti (Nat.le_add_right n m) (mem_iInter.1 h n)
    rw [e]
    exact MeasurableSet.iInter fun n => hEpast m _ (Nat.le_add_left m n)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => X (epsSeq n) ω) atTop (𝓝 0) := by
    refine ae_of_all _ fun ω => ?_
    have := ((hc ω).tendsto _).comp tendsto_epsSeq
    simpa only [h0, Function.comp_def] using this
  have htriv := isTrivialSigma_iInf_bmPast_of hX hm (ae_of_all _ h0) hlim _ hInt
  have hhalf : (2⁻¹ : ℝ≥0∞) ≤ P (⋂ n, E n) := by
    rw [hEanti.measure_iInter (fun n => (hEm n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    refine le_iInf fun n => ?_
    have hpos : epsSeq (n + 1) ≠ 0 := (epsSeq_pos _).ne'
    have hlt : epsSeq (n + 1) < epsSeq n := by
      unfold epsSeq
      refine inv_strictAnti₀ (by positivity) ?_
      push_cast
      exact add_lt_add_left (lt_add_one _) 1
    have h1 : P {ω | 0 < X (epsSeq (n + 1)) ω} = 2⁻¹ := by
      have hl := (hX.hasLaw_eval (epsSeq (n + 1)))
      rw [← gaussianReal_Ioi_zero hpos, ← hl.map_eq, Measure.map_apply (hm _) measurableSet_Ioi]
      rfl
    rw [← h1]
    exact measure_mono fun ω h => (hmem n ω).2 ⟨_, ⟨epsSeq_pos _, hlt⟩, h⟩
  have h1 : P (⋂ n, E n) = 1 := by
    rcases htriv with h | h
    · rw [h] at hhalf
      simp at hhalf
    · exact h
  have hInm : MeasurableSet (⋂ n, E n) := MeasurableSet.iInter hEm
  have : ∀ᵐ ω ∂P, ω ∈ ⋂ n, E n := (mem_ae_iff_prob_eq_one hInm).2 h1
  filter_upwards [this] with ω h n
  exact (hmem n ω).1 (mem_iInter.1 h n)

/-- A Brownian motion is unbounded below. -/
lemma ae_below (hX : IsPreBrownianReal X P) (hm : ∀ t, Measurable (X t))
    (hc : ∀ ω, Continuous fun t => X t ω) (h0 : ∀ ω, X 0 ω = 0) :
    ∀ᵐ ω ∂P, ∀ a : ℝ, ∃ t, X t ω < a := by
  have := hX.isGaussianProcess.isProbabilityMeasure
  set d : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 with hd
  have hdense : ∀ (Y : ℝ≥0 → Ω → ℝ), (∀ ω, Continuous fun t => Y t ω) → ∀ (a : ℝ) ω,
      (∃ k, Y (d k) ω < a) ↔ ∃ t, Y t ω < a := by
    intro Y hY a ω
    constructor
    · rintro ⟨k, hk⟩; exact ⟨_, hk⟩
    · rintro ⟨t, ht⟩
      exact (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
        (isOpen_lt (hY ω) continuous_const) ⟨t, ht⟩
  set F : ℝ → Set Ω := fun a => {ω | ∃ k, X (d k) ω < a} with hF
  have hFm : ∀ a, MeasurableSet (F a) := fun a => by
    have e : F a = ⋃ k, {ω | X (d k) ω < a} := by ext; simp [hF]
    rw [e]
    exact MeasurableSet.iUnion fun k => measurableSet_lt (hm _) measurable_const
  have hscale : ∀ (c : ℝ≥0), c ≠ 0 → ∀ a : ℝ, P (F a) = P (F (a * Real.sqrt c)) := by
    intro c hc0 a
    have hsc : (0 : ℝ) < Real.sqrt c := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hc0)
    have hY := hX.smul hc0
    set Y : ℝ≥0 → Ω → ℝ := fun t ω => (Real.sqrt c)⁻¹ * X (c * t) ω with hYdef
    have hY' : IsPreBrownianReal Y P := by
      refine hY.congr fun t => ae_of_all _ fun ω => ?_
      simp only [hYdef, div_eq_inv_mul]
    have hYm : ∀ t, Measurable (Y t) := fun t => (hm _).const_mul _
    have hYc : ∀ ω, Continuous fun t => Y t ω := fun ω =>
      continuous_const.mul ((hc ω).comp (continuous_const.mul continuous_id))
    have hXp : Measurable fun ω t => X t ω := Measurable.of_eval hm
    have hYp : Measurable fun ω t => Y t ω := Measurable.of_eval hYm
    have hlaw : ∀ (W : ℝ≥0 → Ω → ℝ), IsPreBrownianReal W P → (∀ t, Measurable (W t)) →
        IsProjectiveLimit (P.map fun ω t => W t ω) BrownianReal.projectiveFamily := by
      intro W hW hWm I
      rw [Measure.map_map (Finset.measurable_restrict I) (Measurable.of_eval hWm)]
      exact (hW.hasLaw I).map_eq
    have heq : P.map (fun ω t => Y t ω) = P.map (fun ω t => X t ω) := by
      have : IsFiniteMeasure (P.map fun ω t => Y t ω) := inferInstance
      exact (hlaw Y hY' hYm).unique (hlaw X hX hm)
    set S : Set (ℝ≥0 → ℝ) := ⋃ k, {x | x (d k) < a} with hS
    have hSm : MeasurableSet S :=
      MeasurableSet.iUnion fun k => measurableSet_lt (measurable_pi_apply _) measurable_const
    have h1 := congrArg (fun μ : Measure (ℝ≥0 → ℝ) => μ S) heq
    simp only [Measure.map_apply hYp hSm, Measure.map_apply hXp hSm] at h1
    have eX : (fun ω t => X t ω) ⁻¹' S = F a := by ext; simp [hS, hF]
    have eY : (fun ω t => Y t ω) ⁻¹' S = F (a * Real.sqrt c) := by
      ext ω
      have h2 : ω ∈ (fun ω t => Y t ω) ⁻¹' S ↔ ∃ k, Y (d k) ω < a := by simp [hS]
      rw [h2, hdense Y hYc]
      show _ ↔ ∃ k, X (d k) ω < a * Real.sqrt c
      rw [hdense X hc]
      have key : ∀ t, Y t ω < a ↔ X (c * t) ω < a * Real.sqrt c := fun t => by
        simp only [hYdef]
        rw [inv_mul_lt_iff₀ hsc, mul_comm (Real.sqrt c : ℝ)]
      constructor
      · rintro ⟨t, ht⟩; exact ⟨c * t, (key t).1 ht⟩
      · rintro ⟨t, ht⟩
        refine ⟨c⁻¹ * t, (key _).2 ?_⟩
        rwa [mul_inv_cancel_left₀ hc0]
    rw [eX, eY] at h1
    exact h1.symm
  have hconst : ∀ a : ℝ, a < 0 → P (F a) = P (F (-1)) := by
    intro a ha
    set c : ℝ≥0 := Real.toNNReal ((-a) ^ 2)⁻¹ with hcdef
    have hpos : (0 : ℝ) < ((-a) ^ 2)⁻¹ := inv_pos.2 (pow_pos (neg_pos.2 ha) 2)
    have hc0 : c ≠ 0 := (Real.toNNReal_pos.2 hpos).ne'
    rw [hscale c hc0 a]
    have : a * Real.sqrt c = -1 := by
      rw [hcdef, Real.coe_toNNReal _ hpos.le, Real.sqrt_inv, Real.sqrt_sq (neg_pos.2 ha).le, inv_neg,
        mul_neg, mul_inv_cancel₀ ha.ne]
    rw [this]
  have hF0 : P (F 0) = 1 := by
    refine (mem_ae_iff_prob_eq_one (hFm 0)).1 ?_
    have hneg := ae_pos_near_zero hX.neg (fun t => (hm t).neg) (fun ω => (hc ω).neg)
      (fun ω => by simp [h0])
    filter_upwards [hneg] with ω h
    obtain ⟨t, -, ht⟩ := h 0
    exact (hdense X hc 0 ω).2 ⟨t, by simpa using ht⟩
  have h1 : P (F (-1)) = 1 := by
    set a : ℕ → ℝ := fun k => -(1 / ((k : ℝ) + 1)) with ha
    have ha0 : ∀ k, a k < 0 := fun k => neg_neg_of_pos (by positivity)
    have hmono : Monotone fun k => F (a k) := by
      intro m n hmn ω h
      obtain ⟨k, hk⟩ := h
      refine ⟨k, hk.trans_le ?_⟩
      simp only [ha, neg_le_neg_iff]
      gcongr
    have hU : F 0 = ⋃ k, F (a k) := by
      ext ω
      simp only [hF, mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨k, hk⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 hk)
        exact ⟨n, k, by simp only [ha]; linarith⟩
      · rintro ⟨n, k, hk⟩
        exact ⟨k, hk.trans (ha0 n)⟩
    have := hmono.measure_iUnion (μ := P)
    rw [← hU, hF0] at this
    simp only [fun k => hconst (a k) (ha0 k), ciSup_const] at this
    exact this.symm
  have hall : ∀ᵐ ω ∂P, ∀ m : ℕ, ω ∈ F (-((m : ℝ) + 1)) := by
    refine ae_all_iff.2 fun m => (mem_ae_iff_prob_eq_one (hFm _)).2 ?_
    rw [hconst _ (neg_neg_of_pos (by positivity)), h1]
  filter_upwards [hall] with ω h a
  obtain ⟨m, hm'⟩ := exists_nat_gt (-a)
  obtain ⟨k, hk⟩ := h m
  exact ⟨d k, by linarith⟩

end RealCoordinate

/-- Each coordinate of a version with continuous paths, divided by `σ`, is a Brownian motion. -/
lemma isPreBrownianReal_coord {σ ρ : ℝ} (hσ : 0 < σ) {Z : ℝ≥0 → Ω → ℝ × ℝ} (hZ : IsPlanarBM σ ρ Z P)
    (b : Bool) : IsPreBrownianReal (fun t ω => σ⁻¹ * cr b (Z t ω)) P := by
  have hg : IsGaussianProcess (fun t ω => σ⁻¹ * cr b (Z t ω)) P :=
    hZ.gauss.comp_left fun _ => σ⁻¹ • cr b
  refine hg.isPreBrownianReal_of_covariance (fun t => ?_) (fun s t hst => ?_)
  · rw [integral_const_mul, mean_cr hZ, mul_zero]
  · rw [covariance_const_mul_left, covariance_const_mul_right, cov_cr hZ]
    have : kc ρ b b = 1 := by simp [kc]
    rw [this, min_eq_left (NNReal.coe_le_coe.2 hst)]
    have := hσ.ne'
    field_simp

theorem ae_oscillates {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} (hσ : 0 < σ) (hZ : IsPlanarBM σ ρ Z P) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε →
      (∃ t ∈ Ioo 0 ε, 0 < (Z t ω).1) ∧ (∃ t ∈ Ioo 0 ε, (Z t ω).1 < 0) ∧
      (∃ t ∈ Ioo 0 ε, 0 < (Z t ω).2) ∧ (∃ t ∈ Ioo 0 ε, (Z t ω).2 < 0) := by
  obtain ⟨Z', hm, hc, h0, hae⟩ := exists_cont_version hZ
  have h' := isPlanarBM_congr hZ hae
  have key : ∀ b : Bool, ∀ᵐ ω ∂P, ∀ n : ℕ,
      (∃ t ∈ Ioo 0 (QuantumZipper.GermZeroOne.epsSeq n), 0 < cr b (Z' t ω)) ∧
      (∃ t ∈ Ioo 0 (QuantumZipper.GermZeroOne.epsSeq n), cr b (Z' t ω) < 0) := by
    intro b
    have hX := isPreBrownianReal_coord hσ h' b
    have hXm : ∀ t, Measurable fun ω => σ⁻¹ * cr b (Z' t ω) := fun t =>
      ((cr b).continuous.measurable.comp (hm t)).const_mul _
    have hXc : ∀ ω, Continuous fun t => σ⁻¹ * cr b (Z' t ω) := fun ω =>
      continuous_const.mul ((cr b).continuous.comp (hc ω))
    have hX0 : ∀ ω, σ⁻¹ * cr b (Z' 0 ω) = 0 := fun ω => by simp [h0]
    have hσi : 0 < σ⁻¹ := inv_pos.2 hσ
    filter_upwards [ae_pos_near_zero hX hXm hXc hX0,
      ae_pos_near_zero hX.neg (fun t => (hXm t).neg) (fun ω => (hXc ω).neg)
        (fun ω => by simp [h0])] with ω h1 h2 n
    obtain ⟨t, ht, hpos⟩ := h1 n
    obtain ⟨s, hs, hneg⟩ := h2 n
    refine ⟨⟨t, ht, pos_of_mul_pos_right hpos hσi.le⟩, ⟨s, hs, ?_⟩⟩
    have : σ⁻¹ * cr b (Z' s ω) < 0 := by simpa using hneg
    exact neg_of_mul_neg_right this hσi.le
  filter_upwards [hae, key true, key false] with ω h h1 h2 ε hε
  obtain ⟨n, hn⟩ := (QuantumZipper.GermZeroOne.tendsto_epsSeq.eventually_lt_const hε).exists
  have up : ∀ {p : ℝ≥0 → Prop}, (∃ t ∈ Ioo 0 (QuantumZipper.GermZeroOne.epsSeq n), p t) →
      ∃ t ∈ Ioo 0 ε, p t := fun ⟨t, ht, hp⟩ => ⟨t, ⟨ht.1, ht.2.trans hn⟩, hp⟩
  simp only [← h]
  exact ⟨up (h1 n).1, up (h1 n).2, up (h2 n).1, up (h2 n).2⟩

theorem ae_unbounded_below {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} (hσ : 0 < σ) (hZ : IsPlanarBM σ ρ Z P) :
    ∀ᵐ ω ∂P, ∀ a : ℝ, (∃ t, (Z t ω).1 < a) ∧ (∃ t, (Z t ω).2 < a) := by
  obtain ⟨Z', hm, hc, h0, hae⟩ := exists_cont_version hZ
  have h' := isPlanarBM_congr hZ hae
  have key : ∀ b : Bool, ∀ᵐ ω ∂P, ∀ a : ℝ, ∃ t, cr b (Z' t ω) < a := by
    intro b
    have hX := isPreBrownianReal_coord hσ h' b
    have h := ae_below hX (fun t => ((cr b).continuous.measurable.comp (hm t)).const_mul _)
      (fun ω => continuous_const.mul ((cr b).continuous.comp (hc ω))) (fun ω => by simp [h0])
    filter_upwards [h] with ω h a
    obtain ⟨t, ht⟩ := h (σ⁻¹ * a)
    exact ⟨t, lt_of_mul_lt_mul_left ht (inv_pos.2 hσ).le⟩
  filter_upwards [hae, key true, key false] with ω h h1 h2 a
  simp only [← h]
  exact ⟨h1 a, h2 a⟩

/-! ## (e) germ law -/

theorem germ_zero_one {B : ℝ≥0 → Ω → ℂ} (hB : IsPlanarBrownian 𝓕 B P) (h0 : ∀ ω, B 0 ω = 0) (A : Set Ω)
    (hA : ∀ n : ℕ, ∃ A' : Set Ω, MeasurableSet[MeasurableSpace.comap
        (fun ω (u : Iic (((n : ℝ≥0) + 1)⁻¹)) => B u ω) MeasurableSpace.pi] A' ∧ A =ᵐ[P] A') :
    P A = 0 ∨ P A = 1 := by
  classical
  have := isProbabilityMeasure_planar hB
  have hBI := incProc_planar hB
  have hBm := hBI.measurable
  set h : ℕ → ℝ≥0 := fun n => ((n : ℝ≥0) + 1)⁻¹ with hh
  have hanti : Antitone h := fun m n hmn => by
    simp only [hh]
    gcongr
  choose A' hA' hAA' using hA
  set C : Set Ω := ⋂ m, ⋃ n, A' (n + m) with hC
  have hsig : ∀ m n, m ≤ n → MeasurableSet[𝓕 (h m)] (A' n) := by
    intro m n hmn
    refine (Measurable.comap_le ?_ : MeasurableSpace.comap
      (fun ω (u : Iic (h n)) => B u ω) MeasurableSpace.pi ≤ 𝓕 (h m)) _ (hA' n)
    refine @Measurable.of_eval _ _ _ (𝓕 (h m)) _ _ fun u => ?_
    exact (hB.measurable _).mono (𝓕.mono (le_trans u.2 (hanti hmn))) le_rfl
  have hCF : ∀ m, MeasurableSet[𝓕 (h m)] C := by
    intro m
    have e : C = ⋂ k, ⋃ n, A' (n + (k + m)) := by
      refine Set.Subset.antisymm (fun ω hω => mem_iInter.2 fun k => mem_iInter.1 hω (k + m))
        (fun ω hω => mem_iInter.2 fun k => ?_)
      obtain ⟨n, hn⟩ := mem_iUnion.1 (mem_iInter.1 hω k)
      exact mem_iUnion.2 ⟨n + m, by rwa [show n + m + k = n + (k + m) by omega]⟩
    rw [e]
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n => hsig _ _ (by omega)
  have hCA : C =ᵐ[P] A := by
    have hall : ∀ᵐ ω ∂P, ∀ n, (ω ∈ A' n ↔ ω ∈ A) := by
      refine ae_all_iff.2 fun n => ?_
      filter_upwards [hAA' n] with ω hω
      exact (Iff.of_eq hω).symm
    filter_upwards [hall] with ω hω
    refine propext ?_
    show ω ∈ C ↔ ω ∈ A
    simp only [hC, mem_iInter, mem_iUnion, hω, exists_const, forall_const]
  have hCm : MeasurableSet C := 𝓕.le _ _ (hCF 0)
  have hpath : Measurable fun ω (u : ℝ≥0) => B u ω := Measurable.of_eval hBm
  have hinc0 : incPath B 0 = fun ω u => B u ω := by
    funext ω u
    simp only [incPath, zero_add, h0, sub_zero]
  have hlaw : (P.restrict C).map (fun ω u => B u ω) = P C • P.map (fun ω u => B u ω) := by
    have hfin : ∀ I : Finset ℝ≥0, (P.restrict C).map (fun ω (i : I) => B i ω) =
        P C • P.map (fun ω (i : I) => B i ω) := by
      intro I
      have hIm : Measurable fun ω (i : I) => B i ω := Measurable.of_eval fun i => hBm _
      have hm : ∀ n, Measurable fun ω (i : I) => incPath B (h n) ω i := fun n =>
        (Finset.measurable_restrict I).comp (measurable_incPath hBm _)
      have hn : ∀ n, (P.restrict C).map (fun ω (i : I) => incPath B (h n) ω i) =
          P C • P.map (fun ω (i : I) => B i ω) := by
        intro n
        have hfut : Indep (𝓕 (h n))
            (MeasurableSpace.comap (fun ω (i : I) => incPath B (h n) ω i) MeasurableSpace.pi) P := by
          refine indep_of_indep_of_le_right (hBI.fut (h n)) ?_
          have e : (fun ω (i : I) => incPath B (h n) ω i) = I.restrict ∘ incPath B (h n) := rfl
          rw [e, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono (Finset.measurable_restrict I).comap_le
        rw [restrict_map_of_indep (𝓕.le _) (hm n) hfut (hCF n)]
        congr 1
        have e : ∀ s : ℝ≥0, P.map (fun ω (i : I) => incPath B s ω i) =
            (P.map (incPath B s)).map I.restrict := fun s =>
          (Measure.map_map (Finset.measurable_restrict I) (measurable_incPath hBm s)).symm
        rw [e, hBI.stat, ← e, hinc0]
      have hlim : ∀ ω, Tendsto (fun n (i : I) => incPath B (h n) ω i) atTop (𝓝 fun i : I => B i ω) := by
        intro ω
        have hh0 : Tendsto h atTop (𝓝 0) := by
          simpa only [hh, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
        refine tendsto_pi_nhds.2 fun i => ?_
        have h1 : Tendsto (fun n => B (h n + i) ω) atTop (𝓝 (B i ω)) := by
          have := ((hB.continuous ω).tendsto _).comp (hh0.add_const (i : ℝ≥0))
          simpa only [zero_add, Function.comp_def] using this
        have h2 : Tendsto (fun n => B (h n) ω) atTop (𝓝 0) := by
          have := ((hB.continuous ω).tendsto _).comp hh0
          simpa only [h0, Function.comp_def] using this
        have h3 := h1.sub h2
        rw [sub_zero] at h3
        exact h3
      have : IsFiniteMeasure (P C • P.map (fun ω (i : I) => B i ω)) :=
        Measure.smul_finite _ (measure_ne_top _ _)
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
      have t1 : Tendsto (fun n => ∫ ω, g (fun i : I => incPath B (h n) ω i) ∂(P.restrict C)) atTop
          (𝓝 (∫ ω, g (fun i : I => B i ω) ∂(P.restrict C))) :=
        tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
          (fun n => (g.continuous.measurable.comp (hm n)).aestronglyMeasurable)
          (integrable_const _) (fun n => ae_of_all _ fun ω => g.norm_coe_le_norm _)
          (ae_of_all _ fun ω => (g.continuous.tendsto _).comp (hlim ω))
      have t2 : ∀ n, ∫ ω, g (fun i : I => incPath B (h n) ω i) ∂(P.restrict C) =
          ∫ v, g v ∂(P C • P.map (fun ω (i : I) => B i ω)) := fun n => by
        rw [← hn n, integral_map (hm n).aemeasurable g.continuous.aestronglyMeasurable]
      rw [integral_map hIm.aemeasurable g.continuous.aestronglyMeasurable]
      exact tendsto_nhds_unique t1 (by simp only [t2]; exact tendsto_const_nhds)
    set μ : Measure (ℝ≥0 → ℂ) := P.map (fun ω u => B u ω) with hμ
    have : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff hpath.aemeasurable).2 inferInstance
    set F : ∀ I : Finset ℝ≥0, Measure (I → ℂ) := fun I => P C • μ.map I.restrict
    have : ∀ I, IsFiniteMeasure (F I) := fun I => Measure.smul_finite _ (measure_ne_top _ _)
    have h1 : IsProjectiveLimit ((P.restrict C).map fun ω u => B u ω) F := by
      intro I
      have e : μ.map I.restrict = P.map (fun ω (i : I) => B i ω) :=
        Measure.map_map (Finset.measurable_restrict I) hpath
      simp only [F, e]
      rw [Measure.map_map (Finset.measurable_restrict I) hpath]
      exact hfin I
    have h2 : IsProjectiveLimit (P C • μ) F := fun I =>
      Measure.map_smul (P C) (Finset.measurable_restrict I).aemeasurable
    exact h1.unique h2
  have hself : P (C ∩ C) = P C * P C := by
    have hle : 𝓕 (h 0) ≤ MeasurableSpace.comap (fun ω (u : ℝ≥0) => B u ω) MeasurableSpace.pi →
        True := fun _ => trivial
    have hCσ : MeasurableSet[MeasurableSpace.comap (fun ω (u : ℝ≥0) => B u ω) MeasurableSpace.pi] C := by
      have hsub : ∀ n, MeasurableSet[MeasurableSpace.comap (fun ω (u : ℝ≥0) => B u ω)
          MeasurableSpace.pi] (A' n) := by
        intro n
        refine (Measurable.comap_le ?_ : MeasurableSpace.comap
          (fun ω (u : Iic (h n)) => B u ω) MeasurableSpace.pi ≤ _) _ (hA' n)
        refine @Measurable.of_eval _ _ _ (MeasurableSpace.comap (fun ω (u : ℝ≥0) => B u ω)
          MeasurableSpace.pi) _ _ fun u => ?_
        exact (measurable_pi_apply (u : ℝ≥0)).comp (comap_measurable (fun ω (v : ℝ≥0) => B v ω))
      exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n => hsub _
    have hind : Indep (MeasurableSpace.generateFrom {C})
        (MeasurableSpace.comap (fun ω (u : ℝ≥0) => B u ω) MeasurableSpace.pi) P := by
      rw [Indep_iff]
      intro S G hS hG
      obtain ⟨s, hs, rfl⟩ := hG
      have hC' : P (C ∩ (fun ω (u : ℝ≥0) => B u ω) ⁻¹' s) =
          P C * P ((fun ω (u : ℝ≥0) => B u ω) ⁻¹' s) := by
        have := congrArg (fun μ : Measure (ℝ≥0 → ℂ) => μ s) hlaw
        simp only [Measure.map_apply hpath hs, Measure.restrict_apply (hpath hs), Measure.smul_apply,
          smul_eq_mul] at this
        rwa [inter_comm] at this
      have hSc : S = ∅ ∨ S = C ∨ S = Cᶜ ∨ S = univ := by
        rw [MeasurableSpace.generateFrom_singleton] at hS
        obtain ⟨T, -, rfl⟩ := hS
        by_cases h1 : True ∈ T <;> by_cases h2 : False ∈ T
        · refine Or.inr (Or.inr (Or.inr ?_))
          ext ω; by_cases hω : ω ∈ C <;> simp [hω, h1, h2]
        · refine Or.inr (Or.inl ?_)
          ext ω; by_cases hω : ω ∈ C <;> simp [hω, h1, h2]
        · refine Or.inr (Or.inr (Or.inl ?_))
          ext ω; by_cases hω : ω ∈ C <;> simp [hω, h1, h2]
        · refine Or.inl ?_
          ext ω; by_cases hω : ω ∈ C <;> simp [hω, h1, h2]
      have hGm := hpath hs
      rcases hSc with rfl | rfl | rfl | rfl
      · simp
      · exact hC'
      · rw [inter_comm, ← diff_eq, prob_compl_eq_one_sub hCm,
          ENNReal.sub_mul (fun _ _ => measure_ne_top _ _), one_mul, ← hC', inter_comm C]
        have := measure_inter_add_sdiff (μ := P) ((fun ω (u : ℝ≥0) => B u ω) ⁻¹' s) hCm
        exact ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) (by rwa [add_comm])
      · simp
    exact (Indep_iff _ _ _).1 hind C C (MeasurableSpace.measurableSet_generateFrom rfl) hCσ
  rw [inter_self] at hself
  rw [← measure_congr hCA]
  rcases eq_or_ne (P C) 0 with h1 | h1
  · exact Or.inl h1
  · right
    have h2 : P C * 1 = P C * P C := by rw [mul_one]; exact hself
    exact ((ENNReal.mul_right_inj h1 (measure_ne_top _ _)).1 h2).symm

end MoT.Pf.S02_C0
