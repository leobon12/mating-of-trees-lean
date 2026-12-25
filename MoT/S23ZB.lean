import MoT.S10Cd
import MoT.S24BRBH
import QuantumZipper.Proofs.LQG.WedgeToolkit

/-!
# The semicircle averages of the sample are the radial path

For a free field `G` on the half-plane and its sample `smp ∘ G`: the raw value at a semicircle about `0` is the mean of `G` over it
(`circ_val`), and almost surely the regularized radial average is the radial path at all radii at once (`rad_all`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding H
open QuantumZipper (IsAdmissibleH Hbar H FieldSample IsFreeGFFModConstH radAvgReg kernelCov neumannH foldedCircle)
open MoT.S03F1 (kerH IsFree IsMean Averages pot potT)
open MoT.S03F3 (semiAt)
open MoT.S10 (smp dens df kd smp_free smp_dens measurable_smp df_law measurable_df adm_dens)
open scoped NNReal ENNReal Real

namespace MoT.S23Z

theorem zero_mem_Hbar : (0 : ℂ) ∈ Hbar := by simp [Hbar]

theorem adm_semiAt (x : ℝ) : IsAdmissibleH (semiAt x) :=
  QuantumZipper.isAdmissibleH_foldedCircle zero_mem_Hbar (Real.exp_pos x)

theorem dens_univ {ρ : HTest} (h0 : ∀ z, 0 ≤ ρ z) (h1 : ∫ z, ρ z = 1) : dens ρ univ = 1 := by
  unfold dens
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (S03F1.integrable_test ρ) (ae_of_all _ h0), h1, ENNReal.ofReal_one]

/-- The potential of the measure is the potential of the density. -/
theorem pot_dens {ρ : HTest} (h0 : ∀ z, 0 ≤ ρ z) (z : ℂ) : ∫ w, neumannH z w ∂dens ρ = potT kerH ρ z := by
  have e : dens ρ = volume.withDensity fun z => ((ρ z).toNNReal : ℝ≥0∞) := rfl
  rw [e, integral_withDensity_eq_integral_smul ρ.continuous.measurable.real_toNNReal]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  show (ρ w).toNNReal • neumannH z w = neumannH z w * ρ w
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (h0 w), mul_comm]

/-- The energy of the difference is small when the potentials are close. -/
theorem kd_small {σ ν : Measure ℂ} (hσ : IsAdmissibleH σ) (hν : IsAdmissibleH ν) [IsProbabilityMeasure σ] [IsProbabilityMeasure ν]
    {R ε : ℝ} (h1 : ∀ᵐ z ∂σ, ‖z‖ ≤ R) (h2 : ∀ᵐ z ∂ν, ‖z‖ ≤ R)
    (h : ∀ z, ‖z‖ ≤ R → |(∫ w, neumannH z w ∂σ) - ∫ w, neumannH z w ∂ν| ≤ ε) : |kd σ ν σ ν| ≤ 2 * ε := by
  have a1 := (QuantumZipper.integrable_neumannH_prod hσ hσ).integral_prod_left
  have a2 := (QuantumZipper.integrable_neumannH_prod hσ hν).integral_prod_left
  have a3 := (QuantumZipper.integrable_neumannH_prod hν hσ).integral_prod_left
  have a4 := (QuantumZipper.integrable_neumannH_prod hν hν).integral_prod_left
  have e : kd σ ν σ ν = (∫ z, ((∫ w, neumannH z w ∂σ) - ∫ w, neumannH z w ∂ν) ∂σ) -
      ∫ z, ((∫ w, neumannH z w ∂σ) - ∫ w, neumannH z w ∂ν) ∂ν := by
    rw [integral_sub a1 a2, integral_sub a3 a4]
    unfold kd kernelCov
    ring
  have b1 : ‖∫ z, ((∫ w, neumannH z w ∂σ) - ∫ w, neumannH z w ∂ν) ∂σ‖ ≤ ε := by
    refine (norm_integral_le_of_norm_le_const (C := ε) (h1.mono fun z hz => h z hz)).trans ?_
    simp
  have b2 : ‖∫ z, ((∫ w, neumannH z w ∂σ) - ∫ w, neumannH z w ∂ν) ∂ν‖ ≤ ε := by
    refine (norm_integral_le_of_norm_le_const (C := ε) (h2.mono fun z hz => h z hz)).trans ?_
    simp
  rw [e]
  rw [Real.norm_eq_abs] at b1 b2
  refine (abs_sub _ _).trans ?_
  linarith

theorem kd_lim {σ : Measure ℂ} (hσ : IsAdmissibleH σ) [IsProbabilityMeasure σ] {r : ℝ} (hr : ∀ᵐ z ∂σ, ‖z‖ ≤ r)
    {ρ : ℕ → HTest} (hρ : Averages kerH σ ρ) :
    Tendsto (fun n => kd σ (dens (ρ n)) σ (dens (ρ n))) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hρ.bdd
  have hl := Metric.tendstoUniformlyOn_iff.1 (hρ.lim (max R r))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hl (ε / 4) (by positivity))
  refine ⟨N, fun n hn => ?_⟩
  have hp : IsProbabilityMeasure (dens (ρ n)) := ⟨dens_univ (hρ.nonneg n) (hρ.mass n)⟩
  have h2 : ∀ᵐ z ∂dens (ρ n), ‖z‖ ≤ max R r := by
    have hmz : Measurable fun z => ENNReal.ofReal (ρ n z) := ENNReal.measurable_ofReal.comp (ρ n).continuous.measurable
    refine (ae_withDensity_iff hmz).2 (Eventually.of_forall fun z hz => ?_)
    by_contra h
    exact hz (by rw [hR n z ((le_max_left _ _).trans_lt (not_le.1 h)), ENNReal.ofReal_zero])
  have h3 := kd_small hσ (adm_dens (ρ n)) (hr.mono fun z hz => hz.trans (le_max_right R r)) h2 (ε := ε / 4) fun z hz => by
    have h4 := hN n hn z (mem_closedBall_zero_iff.2 hz)
    rw [pot_dens (hρ.nonneg n), ← Real.dist_eq]
    exact h4.le
  rw [Real.dist_eq, sub_zero]
  linarith

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → HField}

/-- **The raw value of the sample at a semicircle is the mean of the field.** -/
theorem circ_val (hG : IsFree hWin kerH P G) (hm : Measurable G) {x : ℝ} {X : Ω → ℝ} (hX : IsMean kerH P G (semiAt x) X) :
    ∀ᵐ ω ∂P, smp (G ω) (semiAt x) = X ω := by
  have := hG.prob
  have hσ := adm_semiAt x
  have hσp : IsProbabilityMeasure (semiAt x) := (S03F3.semiAt_isPin x).prob
  obtain ⟨ρ, hρ, -, -⟩ := S24BRB.exists_avg (S03F3.semiAt_isPin x) (S03F3.norm_semiAt x)
  have hk := kd_lim hσ ((S03F3.norm_semiAt x).mono fun z hz => hz.le) hρ
  have hu : ∀ n, semiAt x univ = dens (ρ n) univ := fun n => by rw [dens_univ (hρ.nonneg n) (hρ.mass n), measure_univ]
  have h1 : ∀ n, eLpNorm (fun ω => G ω (ρ n) - smp (G ω) (semiAt x)) 2 P =
      ENNReal.ofReal (√(kd (semiAt x) (dens (ρ n)) (semiAt x) (dens (ρ n)))) := fun n => by
    obtain ⟨h0, hL⟩ := df_law hG hm hσ (adm_dens (ρ n)) (hu n)
    have hgm : MemLp (df G (semiAt x) (dens (ρ n))) 2 P := by
      have h2 := memLp_id_gaussianReal (μ := 0) (v := (kd (semiAt x) (dens (ρ n)) (semiAt x) (dens (ρ n))).toNNReal) 2
      rw [← hL.map_eq] at h2
      exact (memLp_map_measure_iff aestronglyMeasurable_id hL.aemeasurable).1 h2
    have hsq : ∫ ω, df G (semiAt x) (dens (ρ n)) ω ^ 2 ∂P = kd (semiAt x) (dens (ρ n)) (semiAt x) (dens (ρ n)) := by
      have h3 : ∫ y, y ^ 2 ∂(P.map (df G (semiAt x) (dens (ρ n)))) = ∫ ω, df G (semiAt x) (dens (ρ n)) ω ^ 2 ∂P :=
        integral_map hL.aemeasurable (by fun_prop)
      rw [← h3, hL.map_eq]
      have h4 := variance_id_gaussianReal (μ := 0) (v := (kd (semiAt x) (dens (ρ n)) (semiAt x) (dens (ρ n))).toNNReal)
      rw [variance_eq_integral measurable_id.aemeasurable] at h4
      simp only [id, integral_id_gaussianReal, sub_zero] at h4
      rw [h4, Real.coe_toNNReal _ h0]
    have hc : eLpNorm (fun ω => G ω (ρ n) - smp (G ω) (semiAt x)) 2 P = eLpNorm (df G (semiAt x) (dens (ρ n))) 2 P := by
      rw [← eLpNorm_neg (df G (semiAt x) (dens (ρ n)))]
      refine eLpNorm_congr_ae ?_
      filter_upwards [smp_dens hG (hρ.nonneg n)] with ω hω
      show G ω (ρ n) - smp (G ω) (semiAt x) = -(smp (G ω) (semiAt x) - smp (G ω) (dens (ρ n)))
      rw [hω]; ring
    rw [hc, S03F1.eLpNorm_two hgm, hsq]
  have h2 : Tendsto (fun n => eLpNorm (fun ω => G ω (ρ n) - smp (G ω) (semiAt x)) 2 P) atTop (𝓝 0) := by
    simp only [h1]
    have h3 := (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.tendsto.comp hk
    simpa [Function.comp_def] using h3
  have hsm : AEMeasurable (fun ω => smp (G ω) (semiAt x)) P := ((measurable_smp _).comp hm).aemeasurable
  obtain ⟨ms, hms, h3⟩ := S24BRB.sub_ae (fun n => S24BRB.aem_eval hm.aemeasurable (ρ n)) hsm h2
  obtain ⟨ls, hls, h4⟩ := S24BRB.sub_ae (fun n => S24BRB.aem_eval hm.aemeasurable (ρ (ms n))) hX.meas
    ((hX.lim ρ hρ).comp hms.tendsto_atTop)
  filter_upwards [h3, h4] with ω a b
  exact tendsto_nhds_unique (a.comp hls.tendsto_atTop) b

/-- **The regularized radial average is the radial path, at all radii at once.** -/
theorem rad_all (hG : IsFree hWin kerH P G) (hm : Measurable G) {R : Ω → C(ℝ, ℝ)}
    (hR : ∀ x, IsMean kerH P G (semiAt x) fun ω => R ω x) :
    ∀ᵐ ω ∂P, ∀ x, radAvgReg (smp (G ω)) (Real.exp x) = R ω x := by
  have := hG.prob
  obtain ⟨F, hF⟩ := QuantumZipper.WedgeTK.exists_isRegVersion (smp_free hG hm)
  have h1 : ∀ᵐ ω ∂P, ∀ q : ℚ, F ω (0, Real.exp q) = R ω q := by
    refine ae_all_iff.2 fun q => ?_
    filter_upwards [hF.raw 0 zero_mem_Hbar _ (Real.exp_pos q), circ_val hG hm (hR q)] with ω a b
    rw [a, ← b]; rfl
  filter_upwards [hF.ae_good, h1] with ω a b x
  rw [a.radAvgReg_eq (Real.exp_pos x)]
  have hc : Continuous fun y : ℝ => F ω (0, Real.exp y) :=
    (hF.cont ω).comp_continuous (by fun_prop) fun y => ⟨zero_mem_Hbar, Real.exp_pos y⟩
  exact congrFun (Rat.denseRange_cast.equalizer hc (R ω).continuous (funext b)) x

end MoT.S23Z
