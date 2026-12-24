import MoT.S26TR12Def
import MoT.S26TR11A

/-!
# 26.Tr12, part CA: countably many tests determine an area, and the median chart is continuous in them

`tests φ m` are the integrals of a dense sequence `φ` of continuous functions on the sphere against the area `m`. For finite areas convergence of the tests is
weak convergence on the compact sphere (`tests_all`); it passes to the median chart (`centred_lim`, from 26.Tr4); and the law of a random area
with a number is determined by the law of its tests with the number (`law_ext`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal BoundedContinuousFunction Real

namespace MoT.S26TR12

open MoT.Pf.S24_N10 MoT.Sk26

local instance : SecondCountableTopology Sph := Lib.CurveBorel.sph_secondCountable
local instance : BorelSpace Sph := ⟨rfl⟩

variable {φ : ℕ → C(Sph, ℝ)}

theorem cont_pt (f : C(Sph, ℝ)) : Continuous fun z : ℂ => f (pt z) := f.continuous.comp OnePoint.continuous_coe

theorem int_pt (f : C(Sph, ℝ)) (m : Measure ℂ) [IsFiniteMeasure m] : Integrable (fun z => f (pt z)) m :=
  Integrable.of_bound (cont_pt f).aestronglyMeasurable ‖f‖ (Eventually.of_forall fun _ => f.norm_coe_le_norm _)

theorem exists_dense : ∃ φ : ℕ → C(Sph, ℝ), DenseRange φ := by
  let : MetricSpace Sph := TopologicalSpace.metrizableSpaceMetric Sph
  exact TopologicalSpace.exists_dense_seq _

theorem near_int {f g : C(Sph, ℝ)} {m : Measure ℂ} [IsFiniteMeasure m] :
    |∫ z, f (pt z) ∂m - ∫ z, g (pt z) ∂m| ≤ ‖f - g‖ * m.real univ := by
  rw [← integral_sub (int_pt f m) (int_pt g m), ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun z => (f - g).norm_coe_le_norm (pt z))

/-- Convergence of the tests is weak convergence on the sphere. -/
theorem tests_all (hφ : DenseRange φ) {m : Measure ℂ} [IsFiniteMeasure m] {mn : ℕ → Measure ℂ} (hn : ∀ n, IsFiniteMeasure (mn n))
    (h : Tendsto (fun n => tests φ (mn n)) atTop (𝓝 (tests φ m))) (f : C(Sph, ℝ)) :
    Tendsto (fun n => ∫ z, f (pt z) ∂mn n) atTop (𝓝 (∫ z, f (pt z) ∂m)) := by
  have h1 : ∀ i, Tendsto (fun n => ∫ z, φ i (pt z) ∂mn n) atTop (𝓝 (∫ z, φ i (pt z) ∂m)) := tendsto_pi_nhds.1 h
  -- the masses are bounded
  obtain ⟨i, hi⟩ := hφ.exists_dist_lt (1 : C(Sph, ℝ)) (ε := 1 / 2) (by norm_num)
  have hmass : ∀ᶠ n in atTop, (mn n).real univ ≤ 2 * (∫ z, φ i (pt z) ∂m + 1) := by
    filter_upwards [(h1 i).eventually_lt_const (lt_add_one _)] with n hlt
    have h2 := near_int (f := 1) (g := φ i) (m := mn n)
    rw [← dist_eq_norm] at h2
    have h3 : ∫ z : ℂ, (1 : C(Sph, ℝ)) (pt z) ∂mn n = (mn n).real univ := by simp
    rw [h3] at h2
    have h4 : (0 : ℝ) ≤ (mn n).real univ := measureReal_nonneg
    nlinarith [(abs_le.1 h2).2]
  set C := 2 * (∫ z, φ i (pt z) ∂m + 1) with hC
  set K := |C| + m.real univ + 1 with hK
  have hK0 : 0 < K := by have := abs_nonneg C; have : (0 : ℝ) ≤ m.real univ := measureReal_nonneg; positivity
  refine Metric.tendsto_atTop'.2 fun ε hε => ?_
  obtain ⟨j, hj⟩ := hφ.exists_dist_lt f (ε := ε / (3 * K)) (by positivity)
  have hj' : ‖f - φ j‖ < ε / (3 * K) := by rwa [← dist_eq_norm]
  have hj3 : ‖f - φ j‖ * K < ε / 3 := by
    calc ‖f - φ j‖ * K < ε / (3 * K) * K := by gcongr
      _ = ε / 3 := by field_simp
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmass.and (Metric.tendsto_nhds.1 (h1 j) (ε / 3) (by positivity)))
  refine ⟨N, fun n hn' => ?_⟩
  obtain ⟨a1, a2⟩ := hN n hn'.le
  have b1 := near_int (f := f) (g := φ j) (m := mn n)
  have b2 := near_int (f := f) (g := φ j) (m := m)
  have c1 : ‖f - φ j‖ * (mn n).real univ ≤ ‖f - φ j‖ * K := by
    gcongr
    have := le_abs_self C
    have : (0 : ℝ) ≤ m.real univ := measureReal_nonneg
    linarith
  have c2 : ‖f - φ j‖ * m.real univ ≤ ‖f - φ j‖ * K := by
    gcongr
    have := abs_nonneg C
    linarith
  rw [Real.dist_eq] at a2 ⊢
  rw [abs_lt] at a2 ⊢
  rw [abs_le] at b1 b2
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, a2.1, a2.2]

/-- The tests determine a finite area. -/
theorem tests_inj (hφ : DenseRange φ) {m m' : Measure ℂ} [IsFiniteMeasure m] [IsFiniteMeasure m'] (h : tests φ m = tests φ m') : m = m' := by
  have h1 : ∀ f : C(Sph, ℝ), ∫ z, f (pt z) ∂m = ∫ z, f (pt z) ∂m' := fun f => by
    have := tests_all hφ (m := m') (mn := fun _ => m) (fun _ => inferInstance) (by rw [h]; exact tendsto_const_nhds) f
    exact tendsto_nhds_unique tendsto_const_nhds this
  have hp : MeasurableEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  have h2 : m.map pt = m'.map pt := by
    have := Measure.isFiniteMeasure_map m (pt : ℂ → Sph)
    have := Measure.isFiniteMeasure_map m' (pt : ℂ → Sph)
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [hp.integral_map, hp.integral_map]
    exact h1 f.toContinuousMap
  have h3 := congrArg (Measure.comap (pt : ℂ → Sph)) h2
  rwa [hp.comap_map, hp.comap_map] at h3

/-! ## The median chart -/

theorem centred_eq {m : Measure ℂ} (hm : IsHalfArea m) : centredArea (m.map S26TR11.cay) 1 = centred m ∧ (m.map S26TR11.cay).map (rootAt 1) = m := by
  have h1 : (m.map S26TR11.cay).map (rootAt 1) = m := by
    rw [Measure.map_map (S26TR4.measurable_rootAt 1) S26TR11.measurable_cay]
    conv_rhs => rw [← Measure.map_id (μ := m)]
    exact Measure.map_congr ((S26TR11.ae_pos hm).mono fun z hz => S26TR11.rootAt_cay hz)
  refine ⟨?_, h1⟩
  unfold centredArea centred
  rw [h1]

/-- **The median chart is continuous in the tests.** -/
theorem centred_lim (hφ : DenseRange φ) {m : Measure ℂ} (hm : IsHalfArea m) {mn : ℕ → Measure ℂ} (hn : ∀ n, IsHalfArea (mn n))
    (h : Tendsto (fun n => tests φ (mn n)) atTop (𝓝 (tests φ m))) :
    Tendsto (fun n => tests φ (centred (mn n))) atTop (𝓝 (tests φ (centred m))) := by
  have := hm.1
  have hf : ∀ n, IsFiniteMeasure (mn n) := fun n => (hn n).1
  have hc := S26TR11.measurable_cay
  have hcar : ∀ m : Measure ℂ, IsHalfArea m → m.map S26TR11.cay (Metric.closedBall 0 1)ᶜ = 0 := fun m hm => by
    rw [Measure.map_apply hc Metric.isClosed_closedBall.measurableSet.compl]
    refine measure_mono_null (fun z hz => ?_) hm.2.1
    exact fun hz' => hz (mem_closedBall_zero_iff.2 (S26TR11.norm_cay hz').le)
  refine tendsto_pi_nhds.2 fun i => ?_
  have key := S26TR4.continuous_centred (m.map S26TR11.cay) (fun n => (mn n).map S26TR11.cay) 1 (fun _ => 1) norm_one tendsto_const_nhds
    (by rw [(centred_eq hm).2]; exact hm) (fun n => Measure.isFiniteMeasure_map _ _) (fun n => hcar _ (hn n)) (fun g => ?_) (φ i)
  · simp only [(centred_eq hm).1, (centred_eq (hn _)).1] at key
    exact key
  · have hr : ∀ m : Measure ℂ, IsHalfArea m → (m.map S26TR11.cay).restrict (Metric.closedBall 0 1) = m.map S26TR11.cay := fun m hm =>
      Measure.restrict_eq_self_of_ae_mem (hcar m hm)
    obtain ⟨f, hf'⟩ := S26TR11.exists_test g.continuous
    have e : ∀ m : Measure ℂ, IsHalfArea m → ∫ z in Metric.closedBall 0 1, g z ∂m.map S26TR11.cay = ∫ z, f (pt z) ∂m := fun m hm => by
      rw [hr m hm, integral_map hc.aemeasurable g.continuous.aestronglyMeasurable]
      exact integral_congr_ae ((S26TR11.ae_pos hm).mono fun z hz => (hf' z hz).symm)
    simp only [e _ hm, e _ (hn _)]
    exact tests_all hφ hf h f

/-! ## The law of a random area -/

/-- The mass of a set is a function of the tests. -/
theorem meas_of_tests (hφ : DenseRange φ) {E : Type} (mE : MeasurableSpace E) {μ : E → Measure ℂ} (hμ : ∀ e, IsFiniteMeasure (μ e))
    (h : Measurable fun e => tests φ (μ e)) : Measurable μ := by
  have hint : ∀ f : C(Sph, ℝ), Measurable fun e => ∫ z, f (pt z) ∂μ e := fun f => by
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (hφ f)
    choose i hi using hu
    refine measurable_of_tendsto_metrizable (f := fun n e => tests φ (μ e) (i n)) (fun n => measurable_pi_iff.1 h (i n)) (tendsto_pi_nhds.2 fun e => ?_)
    have := hμ e
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using (tendsto_iff_dist_tendsto_zero.1 hlim).mul_const ((μ e).real univ)))
    rw [Real.dist_eq, dist_eq_norm, ← hi n]
    exact near_int
  have hp : MeasurableEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  have key : ∀ C : Set Sph, IsClosed C → Measurable fun e => μ e (pt ⁻¹' C) := fun C hC => by
    refine measurable_of_tendsto_metrizable (f := fun n e => ENNReal.ofReal (∫ z, ((hC.apprSeq n (pt z) : ℝ≥0) : ℝ) ∂μ e))
      (fun n => (hint ⟨fun x => ((hC.apprSeq n x : ℝ≥0) : ℝ), by fun_prop⟩).ennreal_ofReal) (tendsto_pi_nhds.2 fun e => ?_)
    have := hμ e
    have := Measure.isFiniteMeasure_map (μ e) (pt : ℂ → Sph)
    have h1 := HasOuterApproxClosed.tendsto_lintegral_apprSeq hC ((μ e).map pt)
    rw [hp.map_apply] at h1
    refine h1.congr fun n => ?_
    rw [hp.lintegral_map, lintegral_coe_eq_integral]
    exact int_pt ⟨fun x => ((hC.apprSeq n x : ℝ≥0) : ℝ), by fun_prop⟩ (μ e)
  refine Measurable.measure_of_isPiSystem (S := {s | ∃ t ∈ {C : Set Sph | IsClosed C}, pt ⁻¹' t = s}) ?_ (isPiSystem_isClosed.comap _) ?_ ?_
  · have h1 := hp.comap_eq
    rw [← h1, BorelSpace.measurable_eq (α := Sph), borel_eq_generateFrom_isClosed, MeasurableSpace.comap_generateFrom]
    rfl
  · rintro _ ⟨C, hC, rfl⟩; exact key C hC
  · simpa using key univ isClosed_univ

/-- **The law of (area, number) is determined by the law of (tests, number).** -/
theorem law_ext (hφ : DenseRange φ) {μ ν : Measure (Measure ℂ × ℝ)} (hμ : ∀ᵐ p ∂μ, IsFiniteMeasure p.1) (hν : ∀ᵐ p ∂ν, IsFiniteMeasure p.1)
    {t : Measure ℂ × ℝ → ℕ → ℝ} (ht : Measurable t) (he : ∀ p : Measure ℂ × ℝ, IsFiniteMeasure p.1 → t p = tests φ p.1)
    (h : μ.map (fun p => (t p, p.2)) = ν.map (fun p => (t p, p.2))) : μ = ν := by
  let F := {p : Measure ℂ × ℝ // IsFiniteMeasure p.1}
  let G : Measure ℂ × ℝ → (ℕ → ℝ) × ℝ := fun p => (t p, p.2)
  have hG : Measurable G := ht.prodMk measurable_snd
  let mF : MeasurableSpace F := MeasurableSpace.comap (fun p : F => G p.1) inferInstance
  have hGF : Measurable fun p : F => G p.1 := comap_measurable _
  have hval : Measurable (Subtype.val : F → Measure ℂ × ℝ) := by
    have h2 : Measurable fun p : F => (G p.1).2 := measurable_snd.comp hGF
    refine Measurable.prodMk (meas_of_tests hφ mF (fun p => p.2) ?_) h2
    have e : (fun p : F => tests φ p.1.1) = fun p : F => (G p.1).1 := funext fun p => (he p.1 p.2).symm
    have h3 : Measurable fun p : F => (G p.1).1 := measurable_fst.comp hGF
    rw [e]; exact h3
  ext A hA
  obtain ⟨B, hB, hAB⟩ := hval hA
  have h1 : ∀ ρ : Measure (Measure ℂ × ℝ), (∀ᵐ p ∂ρ, IsFiniteMeasure p.1) → ρ A = ρ.map G B := fun ρ hρ => by
    rw [Measure.map_apply hG hB]
    refine measure_congr (hρ.mono fun p hp => propext ?_)
    exact (Set.ext_iff.1 hAB ⟨p, hp⟩).symm
  rw [h1 μ hμ, h1 ν hν]
  exact congrArg (fun ρ : Measure ((ℕ → ℝ) × ℝ) => ρ B) h

/-- A Borel form of the tests. -/
theorem exists_tests (φ : ℕ → C(Sph, ℝ)) : ∃ t : Measure ℂ → ℕ → ℝ, Measurable t ∧ ∀ m, IsFiniteMeasure m → t m = tests φ m := by
  refine ⟨fun m i => (∫⁻ z, ENNReal.ofReal (φ i (pt z)) ∂m).toReal - (∫⁻ z, ENNReal.ofReal (-φ i (pt z)) ∂m).toReal,
    measurable_pi_iff.2 fun i => ?_, fun m hm => funext fun i => (integral_eq_lintegral_pos_part_sub_lintegral_neg_part (int_pt (φ i) m)).symm⟩
  have hc := (cont_pt (φ i)).measurable
  exact (Measure.measurable_lintegral hc.ennreal_ofReal).ennreal_toReal.sub (Measure.measurable_lintegral hc.neg.ennreal_ofReal).ennreal_toReal

end MoT.S26TR12
