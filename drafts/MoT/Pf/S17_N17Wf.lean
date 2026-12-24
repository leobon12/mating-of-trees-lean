import MoT.Pf.S17_N17We
import IGBlueprint.Laws
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Node 17.N17.W, shifting the radial process

The norm `R` of three-dimensional Brownian motion with a drift `d` along the first axis, and a bump `h` supported in a compact
subset of `(0, ∞)`: the law of `R + h` tends in total variation to the law of `R` when `h → 0`, and is absolutely continuous to
it when `0 ≤ h`. The law of `R` has a density with respect to a product measure in which one factor is a Wiener measure and
adding `h` to `R` is adding a shifted `h` to this Brownian motion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical
open QuantumZipper.CameronMartin

namespace MoT.Pf.S17_N17W

open MoT.Pf.S01_E2 (nrm measurable_nrm)

/-! ### Total variation under maps which tend to the identity -/

theorem abs_int_map_sub {Z : Type*} [MeasurableSpace Z] (μ ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (δ : ℝ) (h : ∀ S, MeasurableSet S → |μ.real S - ν.real S| ≤ δ) (f : Z → ℝ) (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (h0 : ∀ z, 0 ≤ f z) (h1 : ∀ z, f z ≤ C) : |(∫ z, f z ∂μ) - ∫ z, f z ∂ν| ≤ C * δ := by
  have hint : ∀ (m : Measure Z) [IsFiniteMeasure m], Integrable f m := fun m _ =>
    Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (h0 z)]; exact h1 z)
  have hrep : ∀ (m : Measure Z) [IsFiniteMeasure m], ∫ z, f z ∂m = ∫ t in Ioc 0 C, m.real {z | t ≤ f z} := fun m _ =>
    (hint m).integral_eq_integral_Ioc_meas_le (Eventually.of_forall h0) (Eventually.of_forall h1)
  have hI : ∀ (m : Measure Z) [IsFiniteMeasure m], IntegrableOn (fun t => m.real {z | t ≤ f z}) (Ioc 0 C) := by
    intro m _
    have anti : Antitone fun t => m.real {z | t ≤ f z} := fun s t hst =>
      measureReal_mono fun z hz => hst.trans hz
    refine Integrable.of_bound anti.measurable.aestronglyMeasurable (m.real univ) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _)
  rw [hrep μ, hrep ν, ← integral_sub (hI μ) (hI ν)]
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) C)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have key := norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioc (0 : ℝ) C)) (C := δ)
    (f := fun t => μ.real {z | t ≤ f z} - ν.real {z | t ≤ f z}) (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs]
      exact h _ (measurableSet_le measurable_const hf))
  rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter, Real.volume_real_Ioc_of_le hC, sub_zero, mul_comm] at key
  exact key

theorem tv_dens {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [TopologicalSpace.PseudoMetrizableSpace Z]
    (Λ : Measure Z) [IsFiniteMeasure Λ] {ι : Type*} (l : Filter ι) [l.IsCountablyGenerated] (T : ι → Z → Z)
    (mT : ∀ i, Measurable (T i)) (hpt : ∀ z, Tendsto (fun i => T i z) l (𝓝 z)) (δ : ι → ℝ) (hδ : Tendsto δ l (𝓝 0))
    (htv : ∀ i S, MeasurableSet S → |(Λ.map (T i)).real S - Λ.real S| ≤ δ i)
    (G : Z → ℝ) (hG : Integrable G Λ) (hG0 : ∀ z, 0 ≤ G z) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ S, MeasurableSet S → |(∫ z in T i ⁻¹' S, G z ∂Λ) - ∫ z in S, G z ∂Λ| ≤ ε := by
  obtain ⟨H0, hH0, hH0i⟩ := hG.exists_boundedContinuous_integral_sub_le (show 0 < ε / 4 by positivity)
  set H : Z → ℝ := fun z => max (H0 z) 0 with hH
  have Hc : Continuous H := H0.continuous.max continuous_const
  set C : ℝ := ‖H0‖ with hC
  have H0' : ∀ z, 0 ≤ H z := fun z => le_max_right _ _
  have H1 : ∀ z, H z ≤ C := fun z => max_le ((le_abs_self _).trans (H0.norm_coe_le_norm z)) (norm_nonneg _)
  have Hn : ∀ z, ‖H z‖ ≤ C := fun z => by rw [Real.norm_of_nonneg (H0' z)]; exact H1 z
  have Hi : Integrable H Λ := Integrable.of_bound Hc.measurable.aestronglyMeasurable C (Eventually.of_forall Hn)
  have hGH : ∫ z, ‖G z - H z‖ ∂Λ ≤ ε / 4 := by
    refine le_trans (integral_mono (hG.sub Hi).norm (hG.sub hH0i).norm fun z => ?_) hH0
    simp only [Pi.sub_apply, Real.norm_eq_abs, hH]
    have := abs_max_sub_max_le_abs (G z) (H0 z) 0
    rwa [max_eq_left (hG0 z)] at this
  have hdiff : ∀ S : Set Z, MeasurableSet S → |(∫ z in S, G z ∂Λ) - ∫ z in S, H z ∂Λ| ≤ ε / 4 := by
    intro S _
    rw [← integral_sub hG.integrableOn Hi.integrableOn, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (le_trans ?_ hGH)
    exact setIntegral_le_integral (hG.sub Hi).norm (Eventually.of_forall fun z => norm_nonneg _)
  -- the continuous density along the maps
  have hmove : Tendsto (fun i => ∫ z, ‖H z - H (T i z)‖ ∂Λ) l (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := Λ) (l := l)
      (F := fun i z => ‖H z - H (T i z)‖) (f := fun _ => 0) (fun _ => C + C)
      (Eventually.of_forall fun i =>
        ((Hc.measurable.sub (Hc.measurable.comp (mT i))).norm).aestronglyMeasurable)
      (Eventually.of_forall fun i => Eventually.of_forall fun z => by
        rw [norm_norm]; exact (norm_sub_le _ _).trans (add_le_add (Hn _) (Hn _)))
      (integrable_const _)
      (Eventually.of_forall fun z => by
        have h := ((Hc.tendsto z).comp (hpt z)).const_sub (H z)
        rw [sub_self] at h
        simpa using h.norm)
    simpa using this
  have hCδ : Tendsto (fun i => C * δ i) l (𝓝 0) := by simpa using hδ.const_mul C
  filter_upwards [hmove.eventually_le_const (show (0 : ℝ) < ε / 4 by positivity),
    hCδ.eventually_le_const (show (0 : ℝ) < ε / 4 by positivity)] with i h1 h2 S hS
  have mS : MeasurableSet (T i ⁻¹' S) := (mT i) hS
  have hHT : Integrable (fun z => H (T i z)) Λ :=
    Integrable.of_bound (Hc.measurable.comp (mT i)).aestronglyMeasurable C (Eventually.of_forall fun z => Hn _)
  -- change the integrand to the moved one
  have e1 : |(∫ z in T i ⁻¹' S, H z ∂Λ) - ∫ z in T i ⁻¹' S, H (T i z) ∂Λ| ≤ ε / 4 := by
    rw [← integral_sub Hi.integrableOn hHT.integrableOn, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (le_trans ?_ h1)
    exact setIntegral_le_integral (Hi.sub hHT).norm (Eventually.of_forall fun z => norm_nonneg _)
  -- change the measure
  have e2 : |(∫ z in T i ⁻¹' S, H (T i z) ∂Λ) - ∫ z in S, H z ∂Λ| ≤ ε / 4 := by
    have h : ∫ z in T i ⁻¹' S, H (T i z) ∂Λ = ∫ z, S.indicator H z ∂(Λ.map (T i)) := by
      rw [integral_map (mT i).aemeasurable (Hc.measurable.indicator hS).aestronglyMeasurable,
        ← integral_indicator mS]
      rfl
    rw [h, ← integral_indicator hS]
    have : IsFiniteMeasure (Λ.map (T i)) := Measure.isFiniteMeasure_map _ _
    refine (abs_int_map_sub _ _ (δ i) (htv i) _ (Hc.measurable.indicator hS) C (norm_nonneg _)
      (fun z => indicator_nonneg (fun y _ => H0' y) z) fun z => ?_).trans h2
    exact indicator_le_self' (s := S) (fun y _ => H0' y) z |>.trans (H1 z)
  have t1 := abs_sub_le (∫ z in T i ⁻¹' S, G z ∂Λ) (∫ z in T i ⁻¹' S, H z ∂Λ) (∫ z in S, G z ∂Λ)
  have t2 := abs_sub_le (∫ z in T i ⁻¹' S, H z ∂Λ) (∫ z in T i ⁻¹' S, H (T i z) ∂Λ) (∫ z in S, G z ∂Λ)
  have t3 := abs_sub_le (∫ z in T i ⁻¹' S, H (T i z) ∂Λ) (∫ z in S, H z ∂Λ) (∫ z in S, G z ∂Λ)
  have d1 := hdiff _ mS
  have d2 := hdiff S hS
  rw [abs_sub_comm] at d2
  linarith

/-! ### Past and future of Brownian motion -/

def stopP (a : ℝ≥0) (b : HalfPath) : HalfPath :=
  ⟨fun t => b (min t a), b.continuous.comp (continuous_id.min continuous_const)⟩

def shiftP (a : ℝ≥0) (b : HalfPath) : HalfPath :=
  ⟨fun t => b (a + t) - b a, (b.continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩

theorem meas_stopP (a : ℝ≥0) : Measurable (stopP a) := measurable_halfPath _ fun t => meas_eval (min t a)

theorem meas_shiftP (a : ℝ≥0) : Measurable (shiftP a) :=
  measurable_halfPath _ fun t => (meas_eval (a + t)).sub (meas_eval a)

theorem map_shiftP (a : ℝ≥0) : wiener.map (shiftP a) = wiener := by
  have : IsProbabilityMeasure (wiener.map (shiftP a)) :=
    (Measure.isProbabilityMeasure_map_iff (meas_shiftP a).aemeasurable).2 inferInstance
  refine halfPath_ext ?_
  have hco : Measurable fun b : HalfPath => (b : ℝ≥0 → ℝ) := measurable_pi_iff.2 meas_eval
  rw [Measure.map_map hco (meas_shiftP a)]
  have h := bm1.shift a
  have hcs : Measurable ((fun b : HalfPath => (b : ℝ≥0 → ℝ)) ∘ shiftP a) := hco.comp (meas_shiftP a)
  have : IsProbabilityMeasure (wiener.map ((fun b : HalfPath => (b : ℝ≥0 → ℝ)) ∘ shiftP a)) :=
    (Measure.isProbabilityMeasure_map_iff hcs.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (wiener.map fun b : HalfPath => (b : ℝ≥0 → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff hco.aemeasurable).2 inferInstance
  have h1 : IsProjectiveLimit (wiener.map ((fun b : HalfPath => (b : ℝ≥0 → ℝ)) ∘ shiftP a)) BrownianReal.projectiveFamily := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict _) hcs]
    exact (h.hasLaw I).map_eq
  have h2 : IsProjectiveLimit (wiener.map fun b : HalfPath => (b : ℝ≥0 → ℝ)) BrownianReal.projectiveFamily := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict _) hco]
    exact (bm1.hasLaw I).map_eq
  exact h1.unique h2

theorem indep_stop_shift (a : ℝ≥0) : IndepFun (stopP a) (shiftP a) wiener := by
  have h := (bm1.indepFun_shift a).symm
  rw [IndepFun_iff_Indep] at h ⊢
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h ?_) ?_
  · refine Measurable.comap_le ?_
    refine @measurable_halfPath HalfPath (MeasurableSpace.comap (fun (ω : HalfPath) (t : Set.Iic a) => (ω t.1 : ℝ))
      (inferInstance : MeasurableSpace (Set.Iic a → ℝ))) (stopP a) fun t => ?_
    exact (measurable_pi_apply (X := fun _ : Set.Iic a => ℝ) ⟨min t a, mem_Iic.2 (min_le_right _ _)⟩).comp
      (comap_measurable (fun (ω : HalfPath) (t : Set.Iic a) => (ω t.1 : ℝ)))
  · refine Measurable.comap_le ?_
    refine @measurable_halfPath HalfPath
      (MeasurableSpace.comap (fun (ω : HalfPath) (t : ℝ≥0) => ω (a + t) - ω a) inferInstance) (shiftP a) fun t => ?_
    exact (measurable_pi_apply t).comp (comap_measurable _)

def stop3 (a : ℝ≥0) (w : Fin 3 → HalfPath) : Fin 3 → HalfPath := fun i => stopP a (w i)

def shift3 (a : ℝ≥0) (w : Fin 3 → HalfPath) : Fin 3 → HalfPath := fun i => shiftP a (w i)

theorem meas_stop3 (a : ℝ≥0) : Measurable (stop3 a) :=
  measurable_pi_iff.2 fun i => (meas_stopP a).comp (measurable_pi_apply i)

theorem meas_shift3 (a : ℝ≥0) : Measurable (shift3 a) :=
  measurable_pi_iff.2 fun i => (meas_shiftP a).comp (measurable_pi_apply i)

theorem law_stop_shift (a : ℝ≥0) : W3.map (fun w => (stop3 a w, shift3 a w)) = (W3.map (stop3 a)).prod W3 := by
  have h1 : wiener.map (fun b => (stopP a b, shiftP a b)) = (wiener.map (stopP a)).prod wiener := by
    have := (indepFun_iff_map_prod_eq_prod_map_map (meas_stopP a).aemeasurable (meas_shiftP a).aemeasurable).1
      (indep_stop_shift a)
    rwa [map_shiftP] at this
  have mp : Measurable fun b => (stopP a b, shiftP a b) := (meas_stopP a).prodMk (meas_shiftP a)
  have hp : IsProbabilityMeasure (wiener.map (stopP a)) :=
    (Measure.isProbabilityMeasure_map_iff (meas_stopP a).aemeasurable).2 inferInstance
  have hq : IsProbabilityMeasure (wiener.map fun b => (stopP a b, shiftP a b)) :=
    (Measure.isProbabilityMeasure_map_iff mp.aemeasurable).2 inferInstance
  have h2 : W3.map (fun w i => (stopP a (w i), shiftP a (w i)))
      = Measure.pi fun _ : Fin 3 => (wiener.map (stopP a)).prod wiener := by
    rw [← h1]
    exact Measure.pi_map_pi fun _ => mp.aemeasurable
  have h3 : W3.map (stop3 a) = Measure.pi fun _ : Fin 3 => wiener.map (stopP a) :=
    Measure.pi_map_pi fun _ => (meas_stopP a).aemeasurable
  have e := (measurePreserving_arrowProdEquivProdArrow HalfPath HalfPath (Fin 3)
    (fun _ => wiener.map (stopP a)) (fun _ => wiener)).map_eq
  have m2 : Measurable fun (w : Fin 3 → HalfPath) i => (stopP a (w i), shiftP a (w i)) :=
    measurable_pi_iff.2 fun i => mp.comp (measurable_pi_apply i)
  rw [h3, ← e, ← h2, Measure.map_map (MeasurableEquiv.measurable _) m2]
  rfl

/-! ### The law of the radial process -/

/-- The drift along the first axis. -/
def drft (d : ℝ) (t : ℝ≥0) : Fin 3 → ℝ := fun i => if i = 0 then d * t else 0

theorem cont_nrm {f : ℝ≥0 → Fin 3 → ℝ} (h : Continuous f) : Continuous fun t => nrm (f t) :=
  continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp h)

theorem cont_tv3 (w : Fin 3 → HalfPath) : Continuous (tv3 w) := continuous_pi fun j => (w j).continuous

theorem cont_drft (d : ℝ) : Continuous (drft d) := by
  refine continuous_pi fun i => ?_
  unfold drft
  split_ifs
  · exact continuous_const.mul NNReal.continuous_coe
  · exact continuous_const

/-- The norm of Brownian motion with drift. -/
def Rd (d : ℝ) (w : Fin 3 → HalfPath) : HalfPath :=
  ⟨fun t => nrm (tv3 w t + drft d t), cont_nrm ((cont_tv3 w).add (cont_drft d))⟩

theorem meas_tv3_at (t : ℝ≥0) : Measurable fun w => tv3 w t := (measurable_pi_apply t).comp meas_tv3

theorem meas_Rd (d : ℝ) : Measurable (Rd d) :=
  measurable_halfPath _ fun t => measurable_nrm.comp ((meas_tv3_at t).add_const _)

/-- The past up to `a`, then the increments of `β` for a time `ℓ`. -/
def glue (a ℓ : ℝ≥0) (p : HalfPath × HalfPath) (t : ℝ≥0) : ℝ :=
  p.1 (min t a) + (p.2 (min (t - a) ℓ) - p.2 0)

theorem meas_glue (a ℓ t : ℝ≥0) : Measurable fun p => glue a ℓ p t :=
  ((meas_eval _).comp measurable_fst).add (((meas_eval _).comp measurable_snd).sub ((meas_eval _).comp measurable_snd))

def glueP (a ℓ : ℝ≥0) (p : HalfPath × HalfPath) : HalfPath :=
  ⟨glue a ℓ p, (p.1.continuous.comp (continuous_id.min continuous_const)).add
    ((p.2.continuous.comp ((continuous_id.sub continuous_const).min continuous_const)).sub continuous_const)⟩

theorem meas_glueP (a ℓ : ℝ≥0) : Measurable (glueP a ℓ) := measurable_halfPath _ fun t => meas_glue a ℓ t

/-- The density of the second piece. -/
def dens2 (a ℓ : ℝ≥0) (p : HalfPath × HalfPath) : ℝ≥0∞ := dens (p.1 a) ℓ p.2

theorem meas_dens2 (a ℓ : ℝ≥0) : Measurable (dens2 a ℓ) := by
  have key : {p : HalfPath × HalfPath | ∀ s ≤ ℓ, 0 ≤ p.1 a + p.2 s}
      = ⋂ s ∈ Iic ℓ, {p : HalfPath × HalfPath | 0 ≤ p.1 a + p.2 s} := by ext p; simp
  have hcl : MeasurableSet {p : HalfPath × HalfPath | ∀ s ≤ ℓ, 0 ≤ p.1 a + p.2 s} := by
    refine IsClosed.measurableSet ?_
    rw [key]
    exact isClosed_biInter fun s _ => isClosed_le continuous_const
      (((ContinuousEvalConst.continuous_eval_const a).comp continuous_fst).add
        ((ContinuousEvalConst.continuous_eval_const s).comp continuous_snd))
  refine Measurable.ite hcl ?_ measurable_const
  exact ((((meas_eval a).comp measurable_fst).add ((meas_eval ℓ).comp measurable_snd)).div
    ((meas_eval a).comp measurable_fst)).ennreal_ofReal

theorem w3_zero : ∀ᵐ w ∂W3, ∀ t : ℝ≥0, 0 < t → nrm (tv3 w t) ≠ 0 ∨ True := Eventually.of_forall fun _ _ _ => Or.inr trivial

theorem ae_nrm_ne (b : ℝ≥0) (hb : b ≠ 0) : ∀ᵐ w ∂W3, nrm (tv3 w b) ≠ 0 := by
  have h0 : ∀ᵐ w ∂W3, w 0 b ≠ 0 := by
    have hl := (bm3 0).hasLaw_eval b
    have := nullSingletonClass_gaussianReal (μ := 0) hb
    have h : ∀ᵐ x ∂(W3.map fun w => w 0 b), x ≠ 0 := by rw [hl.map_eq]; exact Measure.ae_ne _ _
    exact ae_of_ae_map hl.aemeasurable h
  filter_upwards [h0] with w hw h
  rw [nrm, norm_eq_zero, WithLp.toLp_eq_zero] at h
  exact hw (congrFun h 0)

/-- **The Markov property of the norm** at a time `a > 0`. -/
theorem markov_norm (a ℓ : ℝ≥0) (ha : a ≠ 0) :
    W3.map (nrmPath 0 (a + ℓ))
      = (((W3.map (nrmPath 0 a)).prod wiener).withDensity (dens2 a ℓ)).map (glueP a ℓ) := by
  have hA : IsProbabilityMeasure (W3.map (nrmPath 0 a)) :=
    (Measure.isProbabilityMeasure_map_iff (meas_nrmPath 0 a).aemeasurable).2 inferInstance
  have hS : IsProbabilityMeasure (W3.map (stop3 a)) :=
    (Measure.isProbabilityMeasure_map_iff (meas_stop3 a).aemeasurable).2 inferInstance
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  set K : HalfPath → ℝ≥0∞ := fun q => ∫⁻ β, dens2 a ℓ (q, β) * F (glueP a ℓ (q, β)) ∂wiener with hK
  have mK : Measurable K :=
    Measurable.lintegral_prod_right' (f := fun p => dens2 a ℓ p * F (glueP a ℓ p))
      ((meas_dens2 a ℓ).mul (mF.comp (meas_glueP a ℓ)))
  have rhs : ∫⁻ y, F y ∂((((W3.map (nrmPath 0 a)).prod wiener).withDensity (dens2 a ℓ)).map (glueP a ℓ))
      = ∫⁻ q, K q ∂(W3.map (nrmPath 0 a)) := by
    rw [lintegral_map mF (meas_glueP a ℓ)]
    refine (lintegral_withDensity_eq_lintegral_mul _ (meas_dens2 a ℓ) (mF.comp (meas_glueP a ℓ))).trans ?_
    exact lintegral_prod _ ((meas_dens2 a ℓ).mul (mF.comp (meas_glueP a ℓ))).aemeasurable
  rw [rhs, lintegral_map mF (meas_nrmPath 0 (a + ℓ)), lintegral_map mK (meas_nrmPath 0 a)]
  -- the future read from the point reached
  set J : HalfPath → HalfPath → HalfPath := fun q R => ⟨fun t => q (min t a) + (R (t - a) - R 0),
    (q.continuous.comp (continuous_id.min continuous_const)).add
      ((R.continuous.comp (continuous_id.sub continuous_const)).sub continuous_const)⟩ with hJ
  have mJ : Measurable fun p : HalfPath × HalfPath => J p.1 p.2 :=
    measurable_halfPath _ fun t => ((meas_eval _).comp measurable_fst).add
      (((meas_eval _).comp measurable_snd).sub ((meas_eval _).comp measurable_snd))
  set Φ : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) → ℝ≥0∞ :=
    fun p => F (J (nrmPath 0 a p.1) (nrmPath (tv3 p.1 a) ℓ p.2)) with hΦ
  have mnp : Measurable fun p : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) => nrmPath (tv3 p.1 a) ℓ p.2 :=
    measurable_halfPath _ fun t => by
      refine measurable_nrm.comp (measurable_pi_iff.2 fun i => ?_)
      exact ((measurable_pi_apply i).comp ((meas_tv3_at a).comp measurable_fst)).add
        ((meas_eval _).comp ((measurable_pi_apply i).comp measurable_snd))
  have mΦ : Measurable Φ := mF.comp (mJ.comp (((meas_nrmPath 0 a).comp measurable_fst).prodMk mnp))
  have hsplit : ∀ w, nrmPath 0 (a + ℓ) w
      = J (nrmPath 0 a (stop3 a w)) (nrmPath (tv3 (stop3 a w) a) ℓ (shift3 a w)) := by
    intro w
    ext t
    show nrm (fun i => (0 : Fin 3 → ℝ) i + w i (min t (a + ℓ)))
      = nrm (fun i => (0 : Fin 3 → ℝ) i + w i (min (min (min t a) a) a))
        + (nrm (fun i => w i (min a a) + (w i (a + min (t - a) ℓ) - w i a))
          - nrm (fun i => w i (min a a) + (w i (a + min 0 ℓ) - w i a)))
    have h0 : min (0 : ℝ≥0) ℓ = 0 := min_eq_left zero_le
    have h1 : min (min (min t a) a) a = min t a := by simp [min_assoc]
    simp only [h0, h1, min_self, add_zero, sub_self, Pi.zero_apply, zero_add, add_sub_cancel]
    rcases le_total t a with h | h
    · rw [tsub_eq_zero_of_le h, h0, add_zero, min_eq_left h, min_eq_left (h.trans le_self_add)]
      ring
    · have h2 : a + min (t - a) ℓ = min t (a + ℓ) := by
        rw [← min_add_add_left, add_tsub_cancel_of_le h]
      rw [min_eq_right h, h2]
      ring
  have lhs : ∫⁻ w, F (nrmPath 0 (a + ℓ) w) ∂W3 = ∫⁻ s, ∫⁻ V, Φ (s, V) ∂W3 ∂(W3.map (stop3 a)) := by
    rw [← lintegral_prod _ mΦ.aemeasurable, ← law_stop_shift a,
      lintegral_map mΦ ((meas_stop3 a).prodMk (meas_shift3 a))]
    exact lintegral_congr fun w => by rw [hsplit]
  rw [lhs, lintegral_map (f := fun s => ∫⁻ V, Φ (s, V) ∂W3) mΦ.lintegral_prod_right' (meas_stop3 a)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_nrm_ne a ha] with w hw
  have hst : tv3 (stop3 a w) a = tv3 w a := by funext i; show w i (min a a) = w i a; rw [min_self]
  have hq : nrmPath 0 a (stop3 a w) = nrmPath 0 a w := by
    ext t
    show nrm (fun i => (0 : Fin 3 → ℝ) i + w i (min (min t a) a)) = nrm (fun i => (0 : Fin 3 → ℝ) i + w i (min t a))
    simp [min_assoc]
  have hv : tv3 w a ≠ 0 := by
    intro h
    exact hw (by rw [h, nrm, WithLp.toLp_zero, norm_zero])
  have hr : nrmPath 0 a w a = nrm (tv3 w a) := by
    show nrm (fun i => (0 : Fin 3 → ℝ) i + w i (min a a)) = _
    simp only [min_self, Pi.zero_apply, zero_add]
    rfl
  have mJq : Measurable fun R => F (J (nrmPath 0 a w) R) := mF.comp (mJ.comp (measurable_const.prodMk measurable_id))
  have mb := lintegral_map (μ := W3) mJq (meas_nrmPath (tv3 w a) ℓ)
  simp only [hΦ, hst, hq]
  rw [← mb, bessel _ hv, lintegral_map mJq (meas_radPath _ ℓ)]
  refine (lintegral_withDensity_eq_lintegral_mul _ (meas_dens _ ℓ) (mJq.comp (meas_radPath _ ℓ))).trans ?_
  refine lintegral_congr fun β => ?_
  simp only [Pi.mul_apply, Function.comp_apply, dens2, hr]
  congr 2
  ext t
  show nrmPath 0 a w (min t a) + ((nrm (tv3 w a) + β (min (t - a) ℓ)) - (nrm (tv3 w a) + β (min 0 ℓ)))
    = nrmPath 0 a w (min t a) + (β (min (t - a) ℓ) - β 0)
  have h0 : min (0 : ℝ≥0) ℓ = 0 := min_eq_left zero_le
  rw [h0]
  ring

/-! ### The drift -/

theorem map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (e : α → β)
    (he : Measurable e) (f : β → ℝ≥0∞) (hf : Measurable f) : (μ.withDensity (f ∘ e)).map e = (μ.map e).withDensity f := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply he hs, withDensity_apply _ (he hs), withDensity_apply _ hs, setLIntegral_map hs hf he]
  rfl

/-- The path `d · min(t, b)`. -/
def ramp (d : ℝ) (b : ℝ≥0) : HalfPath :=
  ⟨fun t => d * (min t b : ℝ≥0), continuous_const.mul (NNReal.continuous_coe.comp (continuous_id.min continuous_const))⟩

/-- The Girsanov density. -/
def gir (d : ℝ) (b : ℝ≥0) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (d * x - d ^ 2 * b / 2))

theorem meas_gir (d : ℝ) (b : ℝ≥0) : Measurable (gir d b) := by
  unfold gir; fun_prop

theorem girsanov1 (d : ℝ) (b : ℝ≥0) :
    wiener.map (fun x => x + ramp d b) = wiener.withDensity fun x => gir d b (x b) := by
  have hX := gaussian_wiener
  set σ : ℝ≥0 →₀ ℝ := Finsupp.single b d with hσ
  have hsum : ∀ F : ℝ≥0 → ℝ, ∑ i ∈ σ.support, σ i * F i = d * F b := by
    intro F
    have h : σ.sum (fun i a => a * F i) = d * F b := Finsupp.sum_single_index (zero_mul _)
    exact h
  have hcov : ∀ j, covShift (fun t (x : HalfPath) => x t) wiener σ j = d * (min j b : ℝ≥0) := by
    intro j
    unfold covShift
    rw [hsum (fun i => covK (fun t (x : HalfPath) => x t) wiener j i)]
    congr 1
    unfold covK
    exact bm1.covariance_eval j b
  have hnorm : covNorm (fun t (x : HalfPath) => x t) wiener σ = d ^ 2 * b := by
    unfold covNorm
    rw [hsum (fun j => covShift (fun t (x : HalfPath) => x t) wiener σ j), hcov, min_self]
    ring
  have hcomb : ∀ x : HalfPath, comb (fun t (x : HalfPath) => x t) σ x = d * x b := fun x => by
    unfold comb; exact hsum (fun i => x i)
  have htilt : tiltMeasure (fun t (x : HalfPath) => x t) wiener σ = wiener.withDensity fun x => gir d b (x b) := by
    unfold tiltMeasure
    congr 1
    funext x
    unfold tiltDensity gir
    rw [hcomb, hnorm]
    rfl
  have := isProbabilityMeasure_tiltMeasure hX meas_eval cent σ
  rw [← htilt]
  refine (halfPath_ext ?_).symm
  have hco : Measurable fun x : HalfPath => (x : ℝ≥0 → ℝ) := measurable_pi_iff.2 meas_eval
  refine (map_tiltMeasure_path hX meas_eval cent σ).trans ?_
  rw [Measure.map_map hco (measurable_add_const _)]
  congr 1
  funext x j
  rw [hcov]
  rfl

/-- Three paths with the first one pushed by the ramp. -/
def driftX (d : ℝ) (b : ℝ≥0) (w : Fin 3 → HalfPath) : Fin 3 → HalfPath :=
  fun i => if i = 0 then w i + ramp d b else w i

theorem meas_driftX (d : ℝ) (b : ℝ≥0) : Measurable (driftX d b) := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold driftX
  split_ifs
  · exact (measurable_add_const _).comp (measurable_pi_apply i)
  · exact measurable_pi_apply i

theorem girsanov3 (d : ℝ) (b : ℝ≥0) : W3.map (driftX d b) = W3.withDensity fun w => gir d b (w 0 b) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => HalfPath) 0 with he
  set W2 : Measure (Fin 2 → HalfPath) := Measure.pi fun _ => wiener with hW2
  have hmp : W3.map e = wiener.prod W2 :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => wiener) 0).map_eq
  set T : HalfPath × (Fin 2 → HalfPath) → HalfPath × (Fin 2 → HalfPath) := Prod.map (fun x => x + ramp d b) id with hT
  have mT : Measurable T := (measurable_add_const _).prodMap measurable_id
  have hcomp : driftX d b = e.symm ∘ T ∘ e := by
    funext w
    apply e.injective
    rw [Function.comp_apply, Function.comp_apply, e.apply_symm_apply]
    refine Prod.ext ?_ (funext fun j => ?_)
    · show driftX d b w 0 = w 0 + ramp d b
      simp [driftX]
    · show driftX d b w (Fin.succAbove 0 j) = w (Fin.succAbove 0 j)
      simp [driftX, Fin.succ_ne_zero]
  have md : Measurable fun p : HalfPath × (Fin 2 → HalfPath) => gir d b (p.1 b) :=
    (meas_gir d b).comp ((meas_eval b).comp measurable_fst)
  have h1 : (wiener.prod W2).map T = (wiener.prod W2).withDensity fun p => gir d b (p.1 b) := by
    have hfin : IsProbabilityMeasure (wiener.map fun x => x + ramp d b) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_add_const _).aemeasurable).2 inferInstance
    rw [hT, ← Measure.map_prod_map _ _ (measurable_add_const _) measurable_id, Measure.map_id, girsanov1,
      prod_withDensity_left (f := fun x : HalfPath => gir d b (x b)) ((meas_gir d b).comp (meas_eval b))]
  rw [hcomp, ← Measure.map_map e.symm.measurable (mT.comp e.measurable), ← Measure.map_map mT e.measurable, hmp, h1]
  have h2 := map_withDensity_comp (wiener.prod W2) e.symm e.symm.measurable (fun w => gir d b (w 0 b))
    ((meas_gir d b).comp ((meas_eval b).comp (measurable_pi_apply 0)))
  have h3 : ((fun w : Fin 3 → HalfPath => gir d b (w 0 b)) ∘ e.symm) = fun p => gir d b (p.1 b) := by
    funext p
    have : e.symm p 0 = p.1 := congrArg Prod.fst (e.apply_symm_apply p)
    simp only [Function.comp_apply, this]
  rw [h3] at h2
  rw [h2, ← hmp, e.map_symm_map]

/-! ### The representation -/

/-- The direction at time `b`. -/
def dirn (b : ℝ≥0) (w : Fin 3 → HalfPath) : E3 := (nrm (tv3 w b))⁻¹ • WithLp.toLp 2 (tv3 w b)

theorem meas_dirn (b : ℝ≥0) : Measurable (dirn b) :=
  (measurable_nrm.comp (meas_tv3_at b)).inv.smul ((PiLp.continuous_toLp 2 _).measurable.comp (meas_tv3_at b))

theorem law_split (b : ℝ≥0) (hb : b ≠ 0) :
    W3.map (fun x => ((nrmPath 0 b x, dirn b x), shift3 b x)) = ((W3.map (nrmPath 0 b)).prod sphere3).prod W3 := by
  set F : (Fin 3 → HalfPath) → HalfPath × E3 := fun x => (nrmPath 0 b x, dirn b x) with hF
  have mF : Measurable F := (meas_nrmPath 0 b).prodMk (meas_dirn b)
  have hFs : ∀ x, F (stop3 b x) = F x := by
    intro x
    have hst : tv3 (stop3 b x) b = tv3 x b := by funext i; show x i (min b b) = x i b; rw [min_self]
    refine Prod.ext ?_ ?_
    · ext t
      show nrm (fun i => (0 : Fin 3 → ℝ) i + x i (min (min t b) b)) = nrm (fun i => (0 : Fin 3 → ℝ) i + x i (min t b))
      simp [min_assoc]
    · show dirn b (stop3 b x) = dirn b x
      simp only [dirn, hst]
  have hdir : W3.map F = (W3.map (nrmPath 0 b)).prod sphere3 := by
    have hrot : ∀ (U : E3 ≃ₗᵢ[ℝ] E3) w t, tv3 (rot U w) t = act U (tv3 w t) := fun U w t => rfl
    refine indep_direction (nrmPath 0 b) (meas_nrmPath 0 b) (dirn b) (meas_dirn b) (fun U w => ?_) (fun U w => ?_) ?_
    · ext t
      show nrm (fun i => (0 : Fin 3 → ℝ) i + rot U w i (min t b)) = nrm (fun i => (0 : Fin 3 → ℝ) i + w i (min t b))
      simp only [Pi.zero_apply, zero_add]
      exact nrm_act U (tv3 w (min t b))
    · unfold dirn
      rw [hrot, nrm_act, toLp_act, map_smul]
    · filter_upwards [ae_nrm_ne b hb] with w hw
      unfold dirn
      rw [norm_smul, norm_inv, show ‖WithLp.toLp 2 (tv3 w b)‖ = nrm (tv3 w b) from rfl,
        Real.norm_of_nonneg (show 0 ≤ nrm (tv3 w b) from norm_nonneg _), inv_mul_cancel₀ hw]
  have hS : IsProbabilityMeasure (W3.map (stop3 b)) :=
    (Measure.isProbabilityMeasure_map_iff (meas_stop3 b).aemeasurable).2 inferInstance
  have e : (fun x => (F x, shift3 b x)) = Prod.map F id ∘ fun x => (stop3 b x, shift3 b x) := by
    funext x
    exact Prod.ext (hFs x).symm rfl
  have e2 : (W3.map (stop3 b)).map F = W3.map F := by
    rw [Measure.map_map mF (meas_stop3 b)]
    exact congrArg (fun f => W3.map f) (funext hFs)
  show W3.map (fun x => (F x, shift3 b x)) = _
  rw [e, ← Measure.map_map (mF.prodMap measurable_id) ((meas_stop3 b).prodMk (meas_shift3 b)), law_stop_shift,
    ← Measure.map_prod_map _ _ mF measurable_id, Measure.map_id, e2, hdir]

/-- The process after the time `b` from its value there, its direction and the later increments. -/
def after (d : ℝ) (b : ℝ≥0) (p : (HalfPath × E3) × (Fin 3 → HalfPath)) (t : ℝ≥0) : ℝ :=
  if t ≤ b then p.1.1 t else nrm ((fun i => p.1.1 b * p.1.2 i) + tv3 p.2 (t - b) + drft d (t - b))

theorem meas_E3 (i : Fin 3) : Measurable fun v : E3 => v i := (PiLp.continuous_apply 2 _ i).measurable

theorem meas_after (d : ℝ) (b : ℝ≥0) : Measurable (after d b) := by
  refine measurable_pi_iff.2 fun t => ?_
  unfold after
  split_ifs
  · exact (meas_eval t).comp (measurable_fst.comp measurable_fst)
  · refine measurable_nrm.comp (((measurable_pi_iff.2 fun i => ?_).add
      ((meas_tv3_at (t - b)).comp measurable_snd)).add_const _)
    have m1 : Measurable fun p : (HalfPath × E3) × (Fin 3 → HalfPath) => p.1.1 b :=
      (meas_eval b).comp (measurable_fst.comp measurable_fst)
    have m2 : Measurable fun p : (HalfPath × E3) × (Fin 3 → HalfPath) => p.1.2 i :=
      (meas_E3 i).comp (measurable_snd.comp measurable_fst)
    exact m1.mul m2

/-- The variables of the representation: the Brownian motion on `[a, b]` comes first. -/
abbrev Zsp : Type := HalfPath × HalfPath × E3 × (Fin 3 → HalfPath)

def Mm (a : ℝ≥0) : Measure (HalfPath × E3 × (Fin 3 → HalfPath)) := (W3.map (nrmPath 0 a)).prod (sphere3.prod W3)

instance (a : ℝ≥0) : IsProbabilityMeasure (Mm a) := by
  have : IsProbabilityMeasure (W3.map (nrmPath 0 a)) :=
    (Measure.isProbabilityMeasure_map_iff (meas_nrmPath 0 a).aemeasurable).2 inferInstance
  unfold Mm; infer_instance

def Lm (a : ℝ≥0) : Measure Zsp := wiener.prod (Mm a)

instance (a : ℝ≥0) : IsProbabilityMeasure (Lm a) := by unfold Lm; infer_instance

def toY (a ℓ : ℝ≥0) (z : Zsp) : (HalfPath × E3) × (Fin 3 → HalfPath) := ((glueP a ℓ (z.2.1, z.1), z.2.2.1), z.2.2.2)

theorem meas_toY (a ℓ : ℝ≥0) : Measurable (toY a ℓ) := by
  have m1 : Measurable fun z : Zsp => (z.2.1, z.1) := (measurable_fst.comp measurable_snd).prodMk measurable_fst
  exact (((meas_glueP a ℓ).comp m1).prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
    (measurable_snd.comp (measurable_snd.comp measurable_snd))

/-- The density. -/
def Gm (d : ℝ) (a ℓ : ℝ≥0) (z : Zsp) : ℝ≥0∞ :=
  dens2 a ℓ (z.2.1, z.1) * gir d (a + ℓ) (glueP a ℓ (z.2.1, z.1) (a + ℓ) * z.2.2.1 0)

theorem meas_Gm (d : ℝ) (a ℓ : ℝ≥0) : Measurable (Gm d a ℓ) := by
  have m1 : Measurable fun z : Zsp => (z.2.1, z.1) := (measurable_fst.comp measurable_snd).prodMk measurable_fst
  have m2 : Measurable fun z : Zsp => z.2.2.1 0 :=
    (meas_E3 0).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  exact ((meas_dens2 a ℓ).comp m1).mul ((meas_gir d (a + ℓ)).comp
    ((((meas_eval (a + ℓ)).comp (meas_glueP a ℓ)).comp m1).mul m2))

def Psim (d : ℝ) (a ℓ : ℝ≥0) (z : Zsp) : ℝ≥0 → ℝ := after d (a + ℓ) (toY a ℓ z)

theorem meas_Psim (d : ℝ) (a ℓ : ℝ≥0) : Measurable (Psim d a ℓ) := (meas_after d _).comp (meas_toY a ℓ)

theorem meas_co : Measurable fun b : HalfPath => (b : ℝ≥0 → ℝ) := measurable_pi_iff.2 meas_eval

/-- The integrand in the variables of the split at the time `b`. -/
def Hm (d : ℝ) (b : ℝ≥0) (F : (ℝ≥0 → ℝ) → ℝ≥0∞) (p : (HalfPath × E3) × (Fin 3 → HalfPath)) : ℝ≥0∞ :=
  gir d b (p.1.1 b * p.1.2 0) * F (after d b p)

theorem meas_Hm (d : ℝ) (b : ℝ≥0) (F : (ℝ≥0 → ℝ) → ℝ≥0∞) (mF : Measurable F) : Measurable (Hm d b F) := by
  have m2 : Measurable fun p : (HalfPath × E3) × (Fin 3 → HalfPath) => p.1.2 0 :=
    (meas_E3 0).comp (measurable_snd.comp measurable_fst)
  exact ((meas_gir d b).comp (((meas_eval b).comp (measurable_fst.comp measurable_fst)).mul m2)).mul
    (mF.comp (meas_after d b))

theorem law_rhs (d : ℝ) (a ℓ : ℝ≥0) (F : (ℝ≥0 → ℝ) → ℝ≥0∞) (mF : Measurable F) :
    ∫⁻ y, F y ∂(((Lm a).withDensity (Gm d a ℓ)).map (Psim d a ℓ))
      = ∫⁻ z, dens2 a ℓ (z.2.1, z.1) * Hm d (a + ℓ) F (toY a ℓ z) ∂(Lm a) := by
  rw [lintegral_map mF (meas_Psim d a ℓ)]
  refine (lintegral_withDensity_eq_lintegral_mul _ (meas_Gm d a ℓ) (mF.comp (meas_Psim d a ℓ))).trans ?_
  refine lintegral_congr fun z => ?_
  exact mul_assoc _ _ _

/-- The radial process read from the process without drift near the start. -/
def Phim (d : ℝ) (b : ℝ≥0) (x : Fin 3 → HalfPath) (t : ℝ≥0) : ℝ := nrm (tv3 x t + drft d (t - b))

theorem meas_Phim (d : ℝ) (b : ℝ≥0) : Measurable (Phim d b) :=
  measurable_pi_iff.2 fun t => measurable_nrm.comp ((meas_tv3_at t).add_const _)

theorem Rd_Phim (d : ℝ) (b : ℝ≥0) (w : Fin 3 → HalfPath) (t : ℝ≥0) : Rd d w t = Phim d b (driftX d b w) t := by
  show nrm (tv3 w t + drft d t) = nrm (tv3 (driftX d b w) t + drft d (t - b))
  congr 1
  funext i
  have hsplit : (d : ℝ) * t = d * (min t b : ℝ≥0) + d * ((t - b : ℝ≥0) : ℝ) := by
    rw [← mul_add, ← NNReal.coe_add, add_comm (min t b), tsub_add_min]
  rcases eq_or_ne i 0 with hi | hi
  · subst hi
    show w 0 t + d * t = w 0 t + d * (min t b : ℝ≥0) + d * ((t - b : ℝ≥0) : ℝ)
    rw [hsplit, add_assoc]
  · have h1 : drft d t i = 0 := if_neg hi
    have h2 : drft d (t - b) i = 0 := if_neg hi
    have h3 : driftX d b w i = w i := if_neg hi
    show w i t + drft d t i = driftX d b w i t + drft d (t - b) i
    rw [h1, h2, h3]

theorem Phim_after (d : ℝ) (b : ℝ≥0) (x : Fin 3 → HalfPath) (hx : nrm (tv3 x b) ≠ 0) (hx0 : ∀ i, x i 0 = 0) :
    Phim d b x = after d b ((nrmPath 0 b x, dirn b x), shift3 b x) ∧
      nrmPath 0 b x b * dirn b x 0 = x 0 b := by
  have hq : ∀ t ≤ b, nrmPath 0 b x t = nrm (tv3 x t) := by
    intro t ht
    have : (fun i => (0 : Fin 3 → ℝ) i + x i (min t b)) = tv3 x t := by
      funext i
      rw [Pi.zero_apply, zero_add, min_eq_left ht]
      rfl
    exact congrArg nrm this
  have hval : ∀ i, nrmPath 0 b x b * dirn b x i = x i b := by
    intro i
    rw [hq b le_rfl]
    show nrm (tv3 x b) * ((nrm (tv3 x b))⁻¹ * x i b) = x i b
    rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  refine ⟨?_, hval 0⟩
  funext t
  unfold after Phim
  split_ifs with ht
  · have : drft d (t - b) = 0 := by
      funext i; simp [drft, tsub_eq_zero_of_le ht]
    rw [this, add_zero]
    exact (hq t ht).symm
  · congr 2
    funext i
    show x i t = nrmPath 0 b x b * dirn b x i + (x i (b + (t - b)) - x i b)
    rw [hval, add_tsub_cancel_of_le (not_le.1 ht).le]
    ring

theorem law_lhs (d : ℝ) (b : ℝ≥0) (hb0 : b ≠ 0) (F : (ℝ≥0 → ℝ) → ℝ≥0∞) (mF : Measurable F) :
    ∫⁻ w, F (Rd d w) ∂W3 = ∫⁻ p, Hm d b F p ∂(((W3.map (nrmPath 0 b)).prod sphere3).prod W3) := by
  have e1 : ∫⁻ w, F (Rd d w) ∂W3 = ∫⁻ x, gir d b (x 0 b) * F (Phim d b x) ∂W3 := by
    have h1 : ∀ w, F (Rd d w) = F (Phim d b (driftX d b w)) := fun w =>
      congrArg F (funext fun t => Rd_Phim d b w t)
    have mG : Measurable fun x => F (Phim d b x) := mF.comp (meas_Phim d b)
    rw [lintegral_congr h1, ← lintegral_map mG (meas_driftX d b), girsanov3]
    exact lintegral_withDensity_eq_lintegral_mul _
      ((meas_gir d b).comp ((meas_eval b).comp (measurable_pi_apply 0))) mG
  have m3 : Measurable fun x => ((nrmPath 0 b x, dirn b x), shift3 b x) :=
    ((meas_nrmPath 0 b).prodMk (meas_dirn b)).prodMk (meas_shift3 b)
  rw [e1, ← law_split b hb0, lintegral_map (meas_Hm d b F mF) m3]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_nrm_ne b hb0, ae_all_iff.2 fun j => (bm3 j).eval_zero_ae_eq_zero] with x hx hx0
  obtain ⟨h1, h2⟩ := Phim_after d b x hx hx0
  unfold Hm
  dsimp only
  rw [h2, h1]

theorem law_mid (a ℓ : ℝ≥0) (ha : a ≠ 0) (H : (HalfPath × E3) × (Fin 3 → HalfPath) → ℝ≥0∞) (mH : Measurable H) :
    ∫⁻ p, H p ∂(((W3.map (nrmPath 0 (a + ℓ))).prod sphere3).prod W3)
      = ∫⁻ z, dens2 a ℓ (z.2.1, z.1) * H (toY a ℓ z) ∂(Lm a) := by
  have hA : IsProbabilityMeasure (W3.map (nrmPath 0 a)) :=
    (Measure.isProbabilityMeasure_map_iff (meas_nrmPath 0 a).aemeasurable).2 inferInstance
  have hB : IsProbabilityMeasure (W3.map (nrmPath 0 (a + ℓ))) :=
    (Measure.isProbabilityMeasure_map_iff (meas_nrmPath 0 (a + ℓ)).aemeasurable).2 inferInstance
  rw [markov_norm a ℓ ha]
  set ν : Measure (HalfPath × HalfPath) := ((W3.map (nrmPath 0 a)).prod wiener).withDensity (dens2 a ℓ) with hν
  have hνp : IsProbabilityMeasure (ν.map (glueP a ℓ)) := by rw [hν, ← markov_norm a ℓ ha]; exact hB
  set K : HalfPath → ℝ≥0∞ := fun q => ∫⁻ y, H ((q, y.1), y.2) ∂(sphere3.prod W3) with hK
  have mA : Measurable fun p : HalfPath × E3 × (Fin 3 → HalfPath) => ((p.1, p.2.1), p.2.2) :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  have mK : Measurable K := Measurable.lintegral_prod_right' (f := fun p : HalfPath × E3 × (Fin 3 → HalfPath) => H ((p.1, p.2.1), p.2.2)) (mH.comp mA)
  have l1 : ∫⁻ p, H p ∂(((ν.map (glueP a ℓ)).prod sphere3).prod W3) = ∫⁻ r, K (glueP a ℓ r) ∂ν := by
    rw [lintegral_prod _ mH.aemeasurable,
      lintegral_prod _ (Measurable.lintegral_prod_right' (f := H) mH).aemeasurable,
      ← lintegral_map mK (meas_glueP a ℓ)]
    refine lintegral_congr fun q => ?_
    exact (lintegral_prod (fun y => H ((q, y.1), y.2))
      (mH.comp (mA.comp (measurable_const.prodMk measurable_id))).aemeasurable).symm
  rw [l1]
  have mG : Measurable fun z : Zsp => dens2 a ℓ (z.2.1, z.1) * H (toY a ℓ z) :=
    ((meas_dens2 a ℓ).comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).mul (mH.comp (meas_toY a ℓ))
  have r1 : ∫⁻ z, dens2 a ℓ (z.2.1, z.1) * H (toY a ℓ z) ∂(Lm a)
      = ∫⁻ r, dens2 a ℓ r * K (glueP a ℓ r) ∂((W3.map (nrmPath 0 a)).prod wiener) := by
    unfold Lm Mm
    have mint : Measurable fun r : HalfPath × HalfPath => dens2 a ℓ r * K (glueP a ℓ r) :=
      (meas_dens2 a ℓ).mul (mK.comp (meas_glueP a ℓ))
    rw [lintegral_prod_symm _ mG.aemeasurable,
      lintegral_prod _ (Measurable.lintegral_prod_left' (f := fun z : Zsp => dens2 a ℓ (z.2.1, z.1) * H (toY a ℓ z)) mG).aemeasurable,
      lintegral_prod _ mint.aemeasurable]
    refine lintegral_congr fun q => ?_
    have mq : Measurable fun p : (E3 × (Fin 3 → HalfPath)) × HalfPath =>
        dens2 a ℓ (q, p.2) * H (toY a ℓ (p.2, q, p.1)) :=
      mG.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
    rw [lintegral_lintegral_swap (f := fun y β => dens2 a ℓ (q, β) * H (toY a ℓ (β, q, y))) mq.aemeasurable]
    refine lintegral_congr fun β => ?_
    have mKq : Measurable fun y : E3 × (Fin 3 → HalfPath) => H ((glueP a ℓ (q, β), y.1), y.2) :=
      mH.comp (mA.comp (measurable_const.prodMk measurable_id))
    exact lintegral_const_mul (dens2 a ℓ (q, β)) mKq
  rw [r1, hν]
  exact lintegral_withDensity_eq_lintegral_mul _ (meas_dens2 a ℓ) (mK.comp (meas_glueP a ℓ))

/-- **The law of the radial process**. -/
theorem law_R (d : ℝ) (a ℓ : ℝ≥0) (ha : a ≠ 0) :
    (W3.map (Rd d)).map (fun b : HalfPath => (b : ℝ≥0 → ℝ)) = ((Lm a).withDensity (Gm d a ℓ)).map (Psim d a ℓ) := by
  have hb0 : a + ℓ ≠ 0 := fun h => ha (add_eq_zero.1 h).1
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have mFc : Measurable fun y : HalfPath => F y := mF.comp meas_co
  rw [lintegral_map mF meas_co, lintegral_map mFc (meas_Rd d), law_lhs d (a + ℓ) hb0 F mF,
    law_mid a ℓ ha _ (meas_Hm d (a + ℓ) F mF), law_rhs d a ℓ F mF]

/-! ### Shifting -/

/-- Add the path `g` to the Brownian motion on `[a, b]`. -/
def Tm (g : HalfPath) (z : Zsp) : Zsp := (z.1 + g, z.2)

theorem meas_Tm (g : HalfPath) : Measurable (Tm g) :=
  ((measurable_add_const g).comp measurable_fst).prodMk measurable_snd

/-- A bump between `a` and `a + ℓ`. -/
structure Bump (a ℓ : ℝ≥0) (h : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 h
  low : ∀ t ≤ (a : ℝ), h t = 0
  high : ∀ t, (a : ℝ) + ℓ ≤ t → h t = 0

def shf (a : ℝ≥0) (h : ℝ → ℝ) (s : ℝ) : ℝ := h (a + s)

theorem smooth_shf {a ℓ : ℝ≥0} {h : ℝ → ℝ} (H : Bump a ℓ h) : ContDiff ℝ 2 (shf a h) :=
  H.smooth.comp (contDiff_const.add contDiff_id)

theorem Psim_Tm (d : ℝ) (a ℓ : ℝ≥0) (h : ℝ → ℝ) (H : Bump a ℓ h) (z : Zsp) :
    Psim d a ℓ (Tm (gPath (shf a h) (smooth_shf H).continuous) z) = Psim d a ℓ z + fun t : ℝ≥0 => h t := by
  set g := gPath (shf a h) (smooth_shf H).continuous with hg
  have hglue : ∀ t, glueP a ℓ (z.2.1, z.1 + g) t = glueP a ℓ (z.2.1, z.1) t + h t := by
    intro t
    have h0 : h (a + ((0 : ℝ≥0) : ℝ)) = 0 := H.low _ (by simp)
    have h1 : h (a + ((min (t - a) ℓ : ℝ≥0) : ℝ)) = h t := by
      rcases le_total t a with ht | ht
      · rw [tsub_eq_zero_of_le ht, min_eq_left zero_le, h0, H.low _ (NNReal.coe_le_coe.2 ht)]
      · rcases le_total (t - a) ℓ with h2 | h2
        · rw [min_eq_left h2, ← NNReal.coe_add, add_tsub_cancel_of_le ht]
        · have h3 : a + ℓ ≤ t := by
            have := add_le_add (le_refl a) h2
            rwa [add_tsub_cancel_of_le ht] at this
          rw [min_eq_right h2, H.high _ le_rfl, H.high _ (by exact_mod_cast h3)]
    show z.2.1 (min t a) + ((z.1 (min (t - a) ℓ) + h (a + ((min (t - a) ℓ : ℝ≥0) : ℝ)))
          - (z.1 0 + h (a + ((0 : ℝ≥0) : ℝ))))
        = z.2.1 (min t a) + (z.1 (min (t - a) ℓ) - z.1 0) + h t
    rw [h0, h1]
    ring
  have hb : h ((a + ℓ : ℝ≥0) : ℝ) = 0 := H.high _ (by simp)
  funext t
  show after d (a + ℓ) ((glueP a ℓ (z.2.1, z.1 + g), z.2.2.1), z.2.2.2) t
    = after d (a + ℓ) ((glueP a ℓ (z.2.1, z.1), z.2.2.1), z.2.2.2) t + h t
  unfold after
  dsimp only
  split_ifs with ht
  · exact hglue t
  · have h2 : h t = 0 := H.high _ (by exact_mod_cast (not_le.1 ht).le)
    simp only [hglue, hb, h2, add_zero]

theorem Gm_Tm (d : ℝ) (a ℓ : ℝ≥0) (h : ℝ → ℝ) (H : Bump a ℓ h) (h0 : ∀ t, 0 ≤ h t) (z : Zsp) :
    Gm d a ℓ z ≤ Gm d a ℓ (Tm (gPath (shf a h) (smooth_shf H).continuous) z) := by
  set g := gPath (shf a h) (smooth_shf H).continuous with hg
  have hb : h ((a : ℝ) + ℓ) = 0 := H.high _ le_rfl
  have ha0 : h a = 0 := H.low _ le_rfl
  have hgl : g ℓ = 0 := hb
  have hg0 : g 0 = 0 := by show h (a + ((0 : ℝ≥0) : ℝ)) = 0; simpa using ha0
  have hend : glueP a ℓ (z.2.1, z.1 + g) (a + ℓ) = glueP a ℓ (z.2.1, z.1) (a + ℓ) := by
    show z.2.1 (min (a + ℓ) a) + ((z.1 (min (a + ℓ - a) ℓ) + g (min (a + ℓ - a) ℓ)) - (z.1 0 + g 0))
      = z.2.1 (min (a + ℓ) a) + (z.1 (min (a + ℓ - a) ℓ) - z.1 0)
    rw [add_tsub_cancel_left, min_self, hgl, hg0, add_zero, add_zero]
  unfold Gm Tm
  dsimp only
  rw [hend]
  refine mul_le_mul' ?_ le_rfl
  unfold dens2 dens
  dsimp only
  by_cases hc : ∀ s ≤ ℓ, 0 ≤ z.2.1 a + z.1 s
  · have hc' : ∀ s ≤ ℓ, 0 ≤ z.2.1 a + (z.1 + g) s := fun s hs => by
      show 0 ≤ z.2.1 a + (z.1 s + h (a + (s : ℝ)))
      linarith [hc s hs, h0 (a + (s : ℝ))]
    rw [if_pos hc, if_pos hc', ContinuousMap.add_apply, hgl, add_zero]
  · rw [if_neg hc]
    exact zero_le

/-- Every measurable set of paths is read off the values. -/
theorem meas_sub_co (S : Set HalfPath) (hS : MeasurableSet S) :
    ∃ S' : Set (ℝ≥0 → ℝ), MeasurableSet S' ∧ S = (fun b : HalfPath => (b : ℝ≥0 → ℝ)) ⁻¹' S' := by
  have : Measurable[MeasurableSpace.comap (fun b : HalfPath => (b : ℝ≥0 → ℝ)) inferInstance] (id : HalfPath → HalfPath) :=
    @measurable_halfPath HalfPath (MeasurableSpace.comap (fun b : HalfPath => (b : ℝ≥0 → ℝ)) inferInstance) id
      fun t => (measurable_pi_apply t).comp (comap_measurable _)
  obtain ⟨S', hS', h⟩ := this hS
  exact ⟨S', hS', h.symm⟩

section Main

variable (d : ℝ) (a ℓ : ℝ≥0)

theorem prob_G (ha : a ≠ 0) : IsProbabilityMeasure ((Lm a).withDensity (Gm d a ℓ)) := by
  have h1 : IsProbabilityMeasure (W3.map (Rd d)) :=
    (Measure.isProbabilityMeasure_map_iff (meas_Rd d).aemeasurable).2 inferInstance
  have h2 : IsProbabilityMeasure ((W3.map (Rd d)).map fun b : HalfPath => (b : ℝ≥0 → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff meas_co.aemeasurable).2 inferInstance
  rw [law_R d a ℓ ha] at h2
  exact (Measure.isProbabilityMeasure_map_iff (meas_Psim d a ℓ).aemeasurable).1 h2

/-- The law of `R` and of `R + h`, read on a set of paths. -/
theorem read_R (ha : a ≠ 0) (h : ℝ → ℝ) (H : Bump a ℓ h) (S' : Set (ℝ≥0 → ℝ)) (hS' : MeasurableSet S') :
    let g := gPath (shf a h) (smooth_shf H).continuous
    let p := gPath h H.smooth.continuous
    W3.map (Rd d) ((fun b : HalfPath => (b : ℝ≥0 → ℝ)) ⁻¹' S') = (Lm a).withDensity (Gm d a ℓ) (Psim d a ℓ ⁻¹' S') ∧
      (W3.map (Rd d)).map (fun b => b + p) ((fun b : HalfPath => (b : ℝ≥0 → ℝ)) ⁻¹' S')
        = (Lm a).withDensity (Gm d a ℓ) (Tm g ⁻¹' (Psim d a ℓ ⁻¹' S')) := by
  intro g p
  have key : ∀ S'' : Set (ℝ≥0 → ℝ), MeasurableSet S'' →
      W3.map (Rd d) ((fun b : HalfPath => (b : ℝ≥0 → ℝ)) ⁻¹' S'')
        = (Lm a).withDensity (Gm d a ℓ) (Psim d a ℓ ⁻¹' S'') := by
    intro S'' hS''
    rw [← Measure.map_apply meas_co hS'', law_R d a ℓ ha, Measure.map_apply (meas_Psim d a ℓ) hS'']
  refine ⟨key S' hS', ?_⟩
  have m1 : Measurable fun f : ℝ≥0 → ℝ => f + fun t : ℝ≥0 => h t := measurable_add_const _
  rw [Measure.map_apply (measurable_add_const p) (meas_co hS')]
  have e : (fun b : HalfPath => b + p) ⁻¹' ((fun b : HalfPath => (b : ℝ≥0 → ℝ)) ⁻¹' S')
      = (fun b : HalfPath => (b : ℝ≥0 → ℝ)) ⁻¹' ((fun f : ℝ≥0 → ℝ => f + fun t : ℝ≥0 => h t) ⁻¹' S') := rfl
  rw [e, key _ (m1 hS')]
  congr 1
  ext z
  show Psim d a ℓ z + (fun t : ℝ≥0 => h t) ∈ S' ↔ Psim d a ℓ (Tm g z) ∈ S'
  rw [Psim_Tm d a ℓ h H]

/-- **Absolute continuity** of the law of `R + h` for `0 ≤ h`. -/
theorem R_ac (ha : a ≠ 0) (h : ℝ → ℝ) (H : Bump a ℓ h) (h0 : ∀ t, 0 ≤ h t) :
    (W3.map (Rd d)).map (fun b => b + gPath h H.smooth.continuous) ≪ W3.map (Rd d) := by
  refine Measure.AbsolutelyContinuous.mk fun S hS hz => ?_
  obtain ⟨S', hS', rfl⟩ := meas_sub_co S hS
  obtain ⟨e1, e2⟩ := read_R d a ℓ ha h H S' hS'
  rw [e2]
  rw [e1] at hz
  set g := gPath (shf a h) (smooth_shf H).continuous with hg
  have hW : wiener.map (fun x => x + g) ≪ wiener := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
    have hflat : ∀ t, (ℓ : ℝ) + 1 ≤ t → deriv (shf a h) t = 0 := by
      intro t ht
      have : shf a h =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds (show (ℓ : ℝ) < t by linarith)] with s hs
        exact H.high _ (by have := mem_Ioi.1 hs; linarith)
      rw [this.deriv_eq, deriv_const]
    have := (wiener_shift (shf a h) ((ℓ : ℝ) + 1) (smooth_shf H) (by simpa [shf] using H.low a le_rfl)
      (by positivity) hflat A hA).1
    have hA0' : wiener.real A = 0 := by rw [measureReal_def, hA0, ENNReal.toReal_zero]
    rw [hA0', mul_zero] at this
    have h2 : (wiener.map fun x => x + g).real A = 0 := by
      have := sq_nonpos_iff _ |>.1 this
      exact this
    have hfin : IsFiniteMeasure (wiener.map fun x => x + g) := Measure.isFiniteMeasure_map _ _
    exact (measureReal_eq_zero_iff).1 h2
  have hΛ : (Lm a).map (Tm g) ≪ Lm a := by
    have hfin : IsFiniteMeasure (wiener.map fun x => x + g) := Measure.isFiniteMeasure_map _ _
    have e : (Lm a).map (Tm g) = (wiener.map fun x => x + g).prod (Mm a) := by
      have := Measure.map_prod_map wiener (Mm a) (measurable_add_const g) measurable_id
      rw [Measure.map_id] at this
      exact this.symm
    rw [e]
    exact hW.prod Measure.AbsolutelyContinuous.rfl
  set Sz : Set Zsp := Psim d a ℓ ⁻¹' S' with hSz
  have mSz : MeasurableSet Sz := (meas_Psim d a ℓ) hS'
  have h1 : ∀ᵐ z ∂(Lm a), z ∈ Sz → Gm d a ℓ z = 0 := by
    rw [withDensity_apply _ mSz, setLIntegral_eq_zero_iff mSz (meas_Gm d a ℓ)] at hz
    exact hz
  have h2 : ∀ᵐ z ∂(Lm a), Tm g z ∈ Sz → Gm d a ℓ (Tm g z) = 0 :=
    ae_of_ae_map (meas_Tm g).aemeasurable (hΛ.ae_le h1)
  have mTS : MeasurableSet (Tm g ⁻¹' Sz) := (meas_Tm g) mSz
  rw [withDensity_apply _ mTS, setLIntegral_eq_zero_iff mTS (meas_Gm d a ℓ)]
  filter_upwards [h2] with z hz2 hzS
  exact le_antisymm ((Gm_Tm d a ℓ h H h0 z).trans (hz2 hzS).le) zero_le

/-- **Total variation**: `R + Σ uᵢ hᵢ` tends to `R`. -/
theorem R_tv (ha : a ≠ 0) (n : ℕ) (h : Fin n → ℝ → ℝ) (H : ∀ i, Bump a ℓ (h i))
    (p : (Fin n → ℝ) → HalfPath) (hp : ∀ u (t : ℝ≥0), p u t = ∑ i, u i * h i t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 (0 : Fin n → ℝ), ∀ S : Set HalfPath, MeasurableSet S →
      |((W3.map (Rd d)).map (fun b => b + p u)).real S - (W3.map (Rd d)).real S| ≤ ε := by
  set hs : (Fin n → ℝ) → ℝ → ℝ := fun u t => ∑ i, u i * h i t with hhs
  have Hs : ∀ u, Bump a ℓ (hs u) := fun u =>
    ⟨ContDiff.sum fun i _ => contDiff_const.mul (H i).smooth,
      fun t ht => Finset.sum_eq_zero fun i _ => by rw [(H i).low t ht, mul_zero],
      fun t ht => Finset.sum_eq_zero fun i _ => by rw [(H i).high t ht, mul_zero]⟩
  set g : (Fin n → ℝ) → HalfPath := fun u => gPath (shf a (hs u)) (smooth_shf (Hs u)).continuous with hg
  have gcont : Continuous g := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    show Continuous fun q : (Fin n → ℝ) × ℝ≥0 => ∑ i, q.1 i * h i (a + (q.2 : ℝ))
    refine continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul ?_
    exact (H i).smooth.continuous.comp (continuous_const.add (NNReal.continuous_coe.comp continuous_snd))
  have g0 : g 0 = 0 := by
    ext t
    show ∑ i, (0 : Fin n → ℝ) i * h i (a + (t : ℝ)) = 0
    simp
  -- the energy
  set M : ℝ := (ℓ : ℝ) + 1 with hM
  have hsh : ∀ i, ContDiff ℝ 2 (shf a (h i)) := fun i => smooth_shf (H i)
  have hsum : ∀ u, shf a (hs u) = fun s => ∑ i, u i * shf a (h i) s := fun u => rfl
  have hd1 : ∀ i, Differentiable ℝ (shf a (h i)) := fun i => (hsh i).differentiable (by norm_num)
  have hd2 : ∀ i, ContDiff ℝ 1 (deriv (shf a (h i))) := fun i =>
    ((contDiff_succ_iff_deriv (n := 1)).1 (by simpa [one_add_one_eq_two] using hsh i)).2.2
  have dd : ∀ u s, deriv (deriv (shf a (hs u))) s = ∑ i, u i * deriv (deriv (shf a (h i))) s := by
    intro u s
    have e1 : deriv (shf a (hs u)) = fun s => ∑ i, u i * deriv (shf a (h i)) s := by
      funext x
      rw [hsum, deriv_fun_sum fun i _ => (hd1 i x).const_mul _]
      exact Finset.sum_congr rfl fun i _ => deriv_const_mul _ (hd1 i x)
    rw [e1, deriv_fun_sum fun i _ => ((hd2 i).differentiable one_ne_zero s).const_mul _]
    exact Finset.sum_congr rfl fun i _ => deriv_const_mul _ ((hd2 i).differentiable one_ne_zero s)
  have hen : Continuous fun u => energy (shf a (hs u)) M := by
    have e : (fun u => energy (shf a (hs u)) M) = fun u => ∫ s in (0 : ℝ)..M,
        -(∑ i, u i * deriv (deriv (shf a (h i))) s) * ∑ i, u i * shf a (h i) s := by
      funext u
      unfold energy
      simp only [dd]
      rfl
    rw [e]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    show Continuous fun q : (Fin n → ℝ) × ℝ =>
      -(∑ i, q.1 i * deriv (deriv (shf a (h i))) q.2) * ∑ i, q.1 i * shf a (h i) q.2
    refine (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul
      (((hd2 i).continuous_deriv le_rfl).comp continuous_snd)).neg.mul
      (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul
        ((hsh i).continuous.comp continuous_snd))
  set δ : (Fin n → ℝ) → ℝ := fun u => Real.sqrt (Real.exp (energy (shf a (hs u)) M) - 1) with hδ
  have hδ0 : Tendsto δ (𝓝 0) (𝓝 0) := by
    have hc : Continuous δ := ((Real.continuous_exp.comp hen).sub continuous_const).sqrt
    have h0 : δ 0 = 0 := by
      have : energy (shf a (hs 0)) M = 0 := by
        unfold energy
        have : shf a (hs 0) = fun _ => 0 := by funext s; rw [hsum]; simp
        rw [this]
        simp
      simp only [hδ, this, Real.exp_zero, sub_self, Real.sqrt_zero]
    exact h0 ▸ hc.tendsto 0
  have hflat : ∀ u t, M ≤ t → deriv (shf a (hs u)) t = 0 := by
    intro u t ht
    have : shf a (hs u) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds (show (ℓ : ℝ) < t by rw [hM] at ht; linarith)] with s hs'
      exact (Hs u).high _ (by have := mem_Ioi.1 hs'; linarith)
    rw [this.deriv_eq, deriv_const]
  have htv : ∀ u S, MeasurableSet S → |((Lm a).map (Tm (g u))).real S - (Lm a).real S| ≤ δ u := by
    intro u S hS
    have hfin : IsProbabilityMeasure (wiener.map fun x => x + g u) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_add_const _).aemeasurable).2 inferInstance
    have e : (Lm a).map (Tm (g u)) = (wiener.map fun x => x + g u).prod (Mm a) := by
      have := Measure.map_prod_map wiener (Mm a) (measurable_add_const (g u)) measurable_id
      rw [Measure.map_id] at this
      exact this.symm
    have sect : ∀ (m : Measure HalfPath) [IsProbabilityMeasure m],
        (m.prod (Mm a)).real S = ∫ y, m.real ((fun x => (x, y)) ⁻¹' S) ∂(Mm a) ∧
          Integrable (fun y => m.real ((fun x => (x, y)) ⁻¹' S)) (Mm a) := by
      intro m _
      have mm : Measurable fun y => m ((fun x => (x, y)) ⁻¹' S) := measurable_measure_prodMk_right hS
      refine ⟨?_, ?_⟩
      · rw [measureReal_def, Measure.prod_apply_symm hS,
          ← integral_toReal mm.aemeasurable (Eventually.of_forall fun y => measure_lt_top _ _)]
        rfl
      · refine Integrable.of_bound mm.ennreal_toReal.aestronglyMeasurable 1 (Eventually.of_forall fun y => ?_)
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_le_one
    obtain ⟨a1, i1⟩ := sect (wiener.map fun x => x + g u)
    obtain ⟨a2, i2⟩ := sect wiener
    rw [e]
    unfold Lm
    rw [a1, a2, ← integral_sub i1 i2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := δ u) (Eventually.of_forall fun y => ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs]
      exact (wiener_shift (shf a (hs u)) M (smooth_shf (Hs u)) (by simpa [shf] using (Hs u).low a le_rfl)
        (by positivity) (hflat u) _ (measurable_prodMk_right hS)).2
    · rw [probReal_univ, mul_one]
  have hG := prob_G d a ℓ ha
  have hfinG : ∫⁻ z, Gm d a ℓ z ∂(Lm a) ≠ ⊤ := by
    have := measure_ne_top ((Lm a).withDensity (Gm d a ℓ)) univ
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  set Gr : Zsp → ℝ := fun z => (Gm d a ℓ z).toReal with hGr
  have hGi : Integrable Gr (Lm a) := integrable_toReal_of_lintegral_ne_top (meas_Gm d a ℓ).aemeasurable hfinG
  have hGlt : ∀ᵐ z ∂(Lm a), Gm d a ℓ z < ⊤ := ae_lt_top (meas_Gm d a ℓ) hfinG
  have hreal : ∀ S : Set Zsp, MeasurableSet S → ((Lm a).withDensity (Gm d a ℓ)).real S = ∫ z in S, Gr z ∂(Lm a) := by
    intro S hS
    rw [measureReal_def, withDensity_apply _ hS, hGr, integral_toReal (meas_Gm d a ℓ).aemeasurable
      (ae_restrict_of_ae hGlt)]
  have hpt : ∀ z, Tendsto (fun u => Tm (g u) z) (𝓝 0) (𝓝 z) := by
    intro z
    have hc : Continuous fun u => Tm (g u) z := (continuous_const.add gcont).prodMk continuous_const
    have h0 : Tm (g 0) z = z := by
      rw [g0]
      unfold Tm
      rw [add_zero]
    have := hc.tendsto 0
    rwa [h0] at this
  have := tv_dens (Lm a) (𝓝 (0 : Fin n → ℝ)) (fun u => Tm (g u)) (fun u => meas_Tm _) hpt δ hδ0 htv Gr hGi
    (fun z => ENNReal.toReal_nonneg) ε hε
  filter_upwards [this] with u hu S hS
  obtain ⟨S', hS', rfl⟩ := meas_sub_co S hS
  obtain ⟨e1, e2⟩ := read_R d a ℓ ha (hs u) (Hs u) S' hS'
  have hpu : p u = gPath (hs u) (Hs u).smooth.continuous := by
    ext t
    exact hp u t
  have mS : MeasurableSet (Psim d a ℓ ⁻¹' S') := (meas_Psim d a ℓ) hS'
  rw [measureReal_def, measureReal_def, hpu, e2, e1, ← measureReal_def, ← measureReal_def,
    hreal _ mS, hreal (Tm (g u) ⁻¹' (Psim d a ℓ ⁻¹' S')) ((meas_Tm (g u)) mS)]
  exact hu _ mS

end Main

end MoT.Pf.S17_N17W
