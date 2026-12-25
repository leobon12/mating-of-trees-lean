import QuantumZipper.Proofs.Thm11.FrozenLocalDynkin

/-! # A supermartingale from a drift that is at most zero

`E` is a finite-dimensional real space, `B` one Brownian motion, `e` a fixed vector, and the state solves
`U_t = u + ∫₀ᵗ b(U_s) ds + B_t e` with a bounded Lipschitz drift `b`. Let `F` be of class `C³` on an open set `O`,
let `K` be a compact subset of `O`, and let the generator `dynkinGen b e F = DF(b) + (1/2) D²F(e, e)` be at most `0`
on `K`.

`dynkin_le`: if the state stays in `K` from a stopping time `σ` to a bounded stopping time `τ`, on an event `A` of the
past of `σ`, then the integral over `A` of `F` of the state is not larger at `τ` than at `σ`. Nothing is assumed about
the sign of `F`.

The proof replaces `F` by a function with compact support which equals `F` near `K`, uses Itô's formula in the form of
Dynkin, and samples the bounded continuous martingale at `σ` and at `τ`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace MoT.N23

open QuantumZipper QuantumZipper.FrozenMart

/-- A function of class `C³` on an open set agrees near a compact subset with a function of class `C³` with
compact support. -/
private theorem driftSuper_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {O K : Set E} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O) {F : E → ℝ} (hF : ContDiffOn ℝ 3 F O) :
    ∃ g : E → ℝ, ContDiff ℝ 3 g ∧ HasCompactSupport g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] F := by
  obtain ⟨f, hfd, -, hfc, hfO, hf1⟩ := exists_cutoff_of_isCompact hK hO hKO
  refine ⟨fun x => f x * F x, ?_, hfc.mul_right, fun x hx => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ O
    · exact hfd.contDiffAt.mul (hF.contDiffAt (hO.mem_nhds hx))
    · have hx' : x ∉ tsupport f := fun h => hx (hfO h)
      rw [notMem_tsupport_iff_eventuallyEq] at hx'
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hx'] with y hy
      rw [hy, Pi.zero_apply, zero_mul]
  · filter_upwards [hf1 x hx] with y hy
    rw [hy, Pi.one_apply, one_mul]

/-- The function and its first three derivatives are bounded by one constant. -/
private theorem driftSuper_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ 3 g) (hgc : HasCompactSupport g) :
    ∃ C : ℝ, (∀ x, |g x| ≤ C) ∧ ∀ x, ‖fderiv ℝ g x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 g x‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 3 g x‖ ≤ C := by
  obtain ⟨C0, h0⟩ := hg.continuous.bounded_above_of_compact_support hgc
  obtain ⟨C1, h1⟩ := (hg.continuous_fderiv (by norm_num)).bounded_above_of_compact_support (hgc.fderiv (𝕜 := ℝ))
  obtain ⟨C2, h2⟩ := (hg.continuous_iteratedFDeriv (m := 2) (by norm_num)).bounded_above_of_compact_support
    (hgc.iteratedFDeriv 2)
  obtain ⟨C3, h3⟩ := (hg.continuous_iteratedFDeriv (m := 3) (by norm_num)).bounded_above_of_compact_support
    (hgc.iteratedFDeriv 3)
  refine ⟨max (max C0 C1) (max C2 C3), fun x => ?_, fun x => ⟨?_, ?_, ?_⟩⟩
  · exact (h0 x).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (h1 x).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (h2 x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h3 x).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The generator of a function with bounded derivatives is bounded, for a bounded drift. -/
private theorem driftSuper_gen_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : E → E} {e : E} {g : E → ℝ}
    {C Mb : ℝ} (hbM : ∀ x, ‖b x‖ ≤ Mb) (hD : ∀ x, ‖fderiv ℝ g x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 g x‖ ≤ C) (x : E) :
    |dynkinGen b e g x| ≤ C * Mb + 1 / 2 * (C * ‖e‖ ^ 2) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hD x).1
  have h1 : |fderiv ℝ g x (b x)| ≤ C * Mb := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ g x).le_opNorm (b x)).trans (mul_le_mul (hD x).1 (hbM x) (norm_nonneg _) hC)
  have h2 : |iteratedFDeriv ℝ 2 g x ![e, e]| ≤ C * ‖e‖ ^ 2 :=
    (Dynkin.abs_iteratedFDeriv_two_vec_le _ x e).trans (mul_le_mul_of_nonneg_right (hD x).2 (by positivity))
  unfold dynkinGen
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  gcongr

/-- A bounded stopping time is measurable. -/
private theorem driftSuper_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0))) : Measurable τ := by
  refine measurable_of_Iic fun t => ?_
  have h := 𝓕.le t _ (hτ t)
  simp only [WithTop.coe_le_coe] at h
  exact h

/-- A continuous process, sampled at a measurable time, is measurable. -/
private theorem driftSuper_sample {Ω : Type*} [mΩ : MeasurableSpace Ω] {X : ℝ≥0 → Ω → ℝ} (hXc : ∀ ω, Continuous (X · ω))
    (hXm : ∀ t, Measurable (X t)) {τ : Ω → ℝ≥0} (hτ : Measurable τ) : Measurable fun ω => X (τ ω) ω :=
  (measurable_uncurry_of_continuous_of_measurable hXc hXm).comp (hτ.prodMk measurable_id)

/-- A bounded continuous martingale has the same integral at two bounded stopping times over an event of the past of the
first. -/
private theorem driftSuper_sampling {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P) (hc : ∀ ω, Continuous (M · ω)) {C : ℝ}
    (hbd : ∀ t ω, |M t ω| ≤ C) {σ τ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)))
    (hτ : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0))) (T : ℝ≥0) (hστ : ∀ ω, σ ω ≤ τ ω) (hτT : ∀ ω, τ ω ≤ T)
    {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) :
    ∫ ω in A, M (τ ω) ω ∂P = ∫ ω in A, M (σ ω) ω ∂P := by
  have key : ∀ (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime 𝓕 (fun ω => (ρ ω : WithTop ℝ≥0))), (∀ ω, ρ ω ≤ T) →
      MeasurableSet[hρ.measurableSpace] A → ∫ ω in A, M (ρ ω) ω ∂P = ∫ ω in A, M T ω ∂P := by
    intro ρ hρ hρT hAρ
    have hA' : MeasurableSet A := hρ.measurableSpace_le _ hAρ
    have h1 : Measurable[hρ.measurableSpace] (1 : Ω → ℝ) := measurable_const
    have hY : Measurable[hρ.measurableSpace] (A.indicator (1 : Ω → ℝ)) := h1.indicator hAρ
    have hYb : ∀ ω, |A.indicator (1 : Ω → ℝ) ω| ≤ 1 := by
      intro ω
      by_cases h : ω ∈ A <;> simp [h]
    have h := ItoLite.integral_mul_stoppedValue_eq_of_le hM hc hbd hρ (t := T)
      (fun ω => WithTop.coe_le_coe.2 (hρT ω)) hY hYb
    rw [ItoLite.setIntegral_eq_integral_indicator_one_mul hA', ItoLite.setIntegral_eq_integral_indicator_one_mul hA']
    exact h
  rw [key τ hτ hτT (hσ.measurableSpace_mono hτ (fun ω => WithTop.coe_le_coe.2 (hστ ω)) _ hA),
    key σ hσ (fun ω => (hστ ω).trans (hτT ω)) hA]

/-- **Dynkin's inequality between two stopping times.** `U` solves `U_t = u + ∫₀ᵗ b(U) + B_t e`. On the event `A` of the
past of `σ` the process stays, from `σ` to `τ`, in a compact subset of the open set on which `F` is smooth, and there
`LF ≤ 0`. -/
theorem dynkin_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (𝓕 : Filtration ℝ≥0 mΩ) (hBad : ∀ t, Measurable[𝓕 t] (B t))
    (hpast : ∀ t, 𝓕 t ≤ MeasurableSpace.comap (fun ω (r : Set.Iic t) => B r ω) MeasurableSpace.pi)
    {b : E → E} {Lb : ℝ≥0} {Mb : ℝ} (hb : LipschitzWith Lb b) (hbM : ∀ x, ‖b x‖ ≤ Mb)
    {u e : E} {U : ℝ≥0 → Ω → E}
    (hU : ∀ ω (t : ℝ≥0), U t ω = u + (∫ r in (0 : ℝ)..t, b (U r.toNNReal ω)) + B t ω • e)
    {O K : Set E} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    {F : E → ℝ} (hF : ContDiffOn ℝ 3 F O) (hLF : ∀ x ∈ K, dynkinGen b e F x ≤ 0)
    {σ τ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)))
    (hτ : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0))) (T : ℝ≥0) (hστ : ∀ ω, σ ω ≤ τ ω) (hτT : ∀ ω, τ ω ≤ T)
    {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A)
    (hUK : ∀ ω ∈ A, ∀ t, σ ω ≤ t → t ≤ τ ω → U t ω ∈ K) :
    IntegrableOn (fun ω => F (U (σ ω) ω)) A P ∧ IntegrableOn (fun ω => F (U (τ ω) ω)) A P ∧
      ∫ ω in A, F (U (τ ω) ω) ∂P ≤ ∫ ω in A, F (U (σ ω) ω) ∂P := by
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hA' : MeasurableSet A := hσ.measurableSpace_le _ hA
  have hσm : Measurable σ := driftSuper_measurable hσ
  have hτm : Measurable τ := driftSuper_measurable hτ
  have hUc : ∀ ω, Continuous (U · ω) := Dynkin.continuous_of_integralEq hBc hb.continuous hbM hU
  have hUm : ∀ t, Measurable (U t) := fun t =>
    (Dynkin.measurable_of_integralEq 𝓕 hBad hBc hb hbM hU hUc t).mono (𝓕.le t) le_rfl
  -- the function with compact support and its generator
  obtain ⟨g, hg, hgc, hgF⟩ := driftSuper_cutoff hO hK hKO hF
  obtain ⟨C, hC, hD⟩ := driftSuper_bound hg hgc
  have hgenc : Continuous (dynkinGen b e g) := Dynkin.continuous_dynkinGen hg hb.continuous e
  have hgen : ∀ x, |dynkinGen b e g x| ≤ C * Mb + 1 / 2 * (C * ‖e‖ ^ 2) :=
    driftSuper_gen_le hbM fun x => ⟨(hD x).1, (hD x).2.1⟩
  have hgen0 : ∀ x ∈ K, dynkinGen b e g x ≤ 0 := by
    intro x hx
    have h : dynkinGen b e g x = dynkinGen b e F x := by
      simp only [dynkinGen, (hgF x hx).fderiv_eq, ((hgF x hx).iteratedFDeriv ℝ 2).eq_of_nhds]
    rw [h]
    exact hLF x hx
  -- the martingale, constant after the time `T`
  have hM := martingale_min_const (Dynkin.dynkin_additive hB hBc 𝓕 hBad hpast hb hbM hU hg hD) T
  set M : ℝ≥0 → Ω → ℝ := fun t ω => g (U t ω) - g u - ∫ r in (0 : ℝ)..t, dynkinGen b e g (U r.toNNReal ω) with hMdef
  have hpath : ∀ ω, Continuous fun r : ℝ => dynkinGen b e g (U r.toNNReal ω) := fun ω =>
    hgenc.comp ((hUc ω).comp continuous_real_toNNReal)
  have hint : ∀ ω (x y : ℝ), IntervalIntegrable (fun r : ℝ => dynkinGen b e g (U r.toNNReal ω)) volume x y :=
    fun ω x y => (hpath ω).intervalIntegrable x y
  have hNc : ∀ ω, Continuous fun t => M (min t T) ω := by
    intro ω
    have h : Continuous fun t => M t ω :=
      ((hg.continuous.comp (hUc ω)).sub continuous_const).sub
        ((intervalIntegral.continuous_primitive (hint ω) 0).comp NNReal.continuous_coe)
    exact h.comp (continuous_id.min continuous_const)
  have hNb : ∀ t ω, |M (min t T) ω| ≤ C + C + (C * Mb + 1 / 2 * (C * ‖e‖ ^ 2)) * T := by
    intro t ω
    have h3 : |∫ r in (0 : ℝ)..((min t T : ℝ≥0) : ℝ), dynkinGen b e g (U r.toNNReal ω)| ≤
        (C * Mb + 1 / 2 * (C * ‖e‖ ^ 2)) * T := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (fun r _ => by rw [Real.norm_eq_abs]; exact hgen _)).trans ?_
      rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right t T) ((abs_nonneg _).trans (hgen 0))
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hC _) (hC _))) h3)
  have hNm : ∀ t, Measurable fun ω => M (min t T) ω := fun t =>
    ((hM.stronglyAdapted t).mono (𝓕.le t)).measurable
  have hsamp := driftSuper_sampling hM hNc hNb hσ hτ T hστ hτT hA
  -- integrability of the sampled processes
  have hgi : ∀ ρ : Ω → ℝ≥0, Measurable ρ → Integrable (fun ω => g (U (ρ ω) ω)) P := fun ρ hρ =>
    ItoLite.integrable_of_bound_abs (driftSuper_sample (X := fun t ω => g (U t ω))
      (fun ω => hg.continuous.comp (hUc ω)) (fun t => hg.continuous.measurable.comp (hUm t)) hρ).stronglyMeasurable
      fun ω => hC _
  have hNi : ∀ ρ : Ω → ℝ≥0, Measurable ρ → Integrable (fun ω => M (min (ρ ω) T) ω) P := fun ρ hρ =>
    ItoLite.integrable_of_bound_abs (driftSuper_sample (X := fun t ω => M (min t T) ω) hNc hNm hρ).stronglyMeasurable
      fun ω => hNb _ ω
  have hFσ : ∀ ω ∈ A, g (U (σ ω) ω) = F (U (σ ω) ω) := fun ω hω =>
    (hgF _ (hUK ω hω _ le_rfl (hστ ω))).eq_of_nhds
  have hFτ : ∀ ω ∈ A, g (U (τ ω) ω) = F (U (τ ω) ω) := fun ω hω =>
    (hgF _ (hUK ω hω _ (hστ ω) le_rfl)).eq_of_nhds
  -- on `A` the drift between the two times is at most `0`
  have hstep : ∀ ω ∈ A, g (U (τ ω) ω) - g (U (σ ω) ω) ≤ M (min (τ ω) T) ω - M (min (σ ω) T) ω := by
    intro ω hω
    have hle : ((σ ω : ℝ≥0) : ℝ) ≤ τ ω := by exact_mod_cast hστ ω
    have h0 : ∫ r in ((σ ω : ℝ≥0) : ℝ)..τ ω, dynkinGen b e g (U r.toNNReal ω) ≤ 0 := by
      have h := intervalIntegral.integral_mono_on hle (hint ω _ _)
        (intervalIntegrable_const (c := (0 : ℝ))) fun r hr => hgen0 _ (hUK ω hω r.toNNReal
          (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal r ((σ ω).coe_nonneg.trans hr.1)]; exact hr.1)
          (Real.toNNReal_le_iff_le_coe.2 hr.2))
      simpa using h
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint ω 0 (σ ω)) (hint ω (σ ω) (τ ω))
    rw [min_eq_left (hτT ω), min_eq_left ((hστ ω).trans (hτT ω))]
    simp only [hMdef]
    linarith
  have hfin : ∫ ω in A, (g (U (τ ω) ω) - g (U (σ ω) ω)) ∂P ≤ ∫ ω in A, (M (min (τ ω) T) ω - M (min (σ ω) T) ω) ∂P :=
    setIntegral_mono_on ((hgi τ hτm).sub (hgi σ hσm)).integrableOn ((hNi τ hτm).sub (hNi σ hσm)).integrableOn hA' hstep
  rw [integral_sub (hgi τ hτm).integrableOn (hgi σ hσm).integrableOn,
    integral_sub (hNi τ hτm).integrableOn (hNi σ hσm).integrableOn, hsamp, sub_self] at hfin
  refine ⟨(hgi σ hσm).integrableOn.congr_fun hFσ hA', (hgi τ hτm).integrableOn.congr_fun hFτ hA', ?_⟩
  rw [← setIntegral_congr_fun hA' hFσ, ← setIntegral_congr_fun hA' hFτ]
  linarith

end MoT.N23
