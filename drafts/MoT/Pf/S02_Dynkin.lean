/-
Dynkin's formula with time for planar Brownian motion (Section 2).

`dynkin_time`: `v` of class C³ on a neighbourhood of the closed cylinder over a bounded open set.
`dynkin_time_exit`: `v` solves the backward heat equation in an open set, continuous up to the boundary, of
polynomial growth. `dynkin_time_killed`: in addition `v = 0` on the boundary.
Also: all moments of the running maximum (`integrable_sup_pow`).

The library has Dynkin's formula for functions of space. For a compactly supported `w (s, z)` the function
`g r = ∫_A w (r, B_r)` is differentiable with `g' r = ∫_A (∂_s + ½Δ) w (r, B_r)`: the derivative in the first
variable is taken under the integral, the one in the second variable comes from the space formula.
-/
import InteractingSLE.Foundations.Brownian.Harmonic
import MathFin.Probability.Discrete.DoobLpMaximalInequality
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.ConditionalExpectation

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InnerProductSpace InteractingSLE
open scoped NNReal ENNReal Real Laplacian Manifold

namespace MoT.Pf.S02_Dynkin

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- `(∂_s + ½Δ) v`. -/
def heatOp (v : ℝ × ℂ → ℝ) (q : ℝ × ℂ) : ℝ :=
  deriv (fun r => v (r, q.2)) q.1 + (1 / 2) * Δ (fun w => v (q.1, w)) q.2

/-! ## The two parts of the heat operator for compactly supported `w` -/

/-- `∂_s w`. -/
def dS (w : ℝ × ℂ → ℝ) (q : ℝ × ℂ) : ℝ := fderiv ℝ w q (1, 0)

/-- `½Δ_z w`. -/
def dZ (w : ℝ × ℂ → ℝ) (q : ℝ × ℂ) : ℝ :=
  (1 / 2) * (iteratedFDeriv ℝ 2 w q (fun _ => (0, 1)) + iteratedFDeriv ℝ 2 w q (fun _ => (0, Complex.I)))

lemma hasDerivAt_slice {w : ℝ × ℂ → ℝ} (hw : ContDiff ℝ 3 w) (s : ℝ) (z : ℂ) :
    HasDerivAt (fun r => w (r, z)) (dS w (s, z)) s :=
  ((hw.differentiable (by norm_num)) (s, z)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s z))

lemma contDiff_slice {w : ℝ × ℂ → ℝ} (hw : ContDiff ℝ 3 w) (s : ℝ) : ContDiff ℝ 3 (fun z => w (s, z)) :=
  hw.comp (contDiff_const.prodMk contDiff_id)

lemma iteratedFDeriv_slice {w : ℝ × ℂ → ℝ} (hw : ContDiff ℝ 3 w) (s : ℝ) (z a : ℂ) :
    iteratedFDeriv ℝ 2 (fun y => w (s, y)) z (fun _ => a) = iteratedFDeriv ℝ 2 w (s, z) (fun _ => (0, a)) := by
  have h1 : (fun y => w (s, y)) = (fun q => w ((s, 0) + q)) ∘ ContinuousLinearMap.inr ℝ ℝ ℂ := by
    funext y
    simp
  have hg : ContDiff ℝ 3 (fun q => w ((s, 0) + q)) := hw.comp (contDiff_const.add contDiff_id)
  rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right _ hg z (by norm_num),
    iteratedFDeriv_comp_add_left]
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply]

lemma planarGen_slice {w : ℝ × ℂ → ℝ} (hw : ContDiff ℝ 3 w) (s : ℝ) (z : ℂ) :
    planarGen (fun y => w (s, y)) z = dZ w (s, z) := by
  have h1 : (![1, 1] : Fin 2 → ℂ) = fun _ => 1 := by
    funext i; fin_cases i <;> rfl
  have h2 : (![Complex.I, Complex.I] : Fin 2 → ℂ) = fun _ => Complex.I := by
    funext i; fin_cases i <;> rfl
  unfold planarGen dZ
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [h1, h2, iteratedFDeriv_slice hw]

lemma heatOp_eq {w : ℝ × ℂ → ℝ} (hw : ContDiff ℝ 3 w) (q : ℝ × ℂ) : heatOp w q = dS w q + dZ w q := by
  unfold heatOp
  rw [(hasDerivAt_slice hw q.1 q.2).deriv, ← planarGen_slice hw]
  rfl

lemma continuous_dS {w : ℝ × ℂ → ℝ} (hw : ContDiff ℝ 3 w) : Continuous (dS w) :=
  (hw.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma continuous_dZ {w : ℝ × ℂ → ℝ} (hw : ContDiff ℝ 3 w) : Continuous (dZ w) := by
  have h : Continuous (iteratedFDeriv ℝ 2 w) := hw.continuous_iteratedFDeriv (by norm_num)
  exact continuous_const.mul (((continuous_eval_const _).comp h).add ((continuous_eval_const _).comp h))

lemma compact_dS {w : ℝ × ℂ → ℝ} (hc : HasCompactSupport w) : HasCompactSupport (dS w) :=
  hc.fderiv_apply ℝ _

lemma compact_dZ {w : ℝ × ℂ → ℝ} (hc : HasCompactSupport w) : HasCompactSupport (dZ w) := by
  have h := hc.iteratedFDeriv (𝕜 := ℝ) 2
  exact HasCompactSupport.intro h (fun q hq => by
    simp [dZ, image_eq_zero_of_notMem_tsupport hq])

lemma exists_bound {w : ℝ × ℂ → ℝ} (hw : Continuous w) (hc : HasCompactSupport w) :
    ∃ C, 0 ≤ C ∧ ∀ q, |w q| ≤ C := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hw
  exact ⟨C, (norm_nonneg _).trans (hC 0), fun q => by simpa using hC q⟩

/-! ## The martingale -/

section martingale

variable {B : ℝ≥0 → Ω → ℂ} {w : ℝ × ℂ → ℝ}

/-- `(r, ω) ↦ h (r, B_r ω)` for a time-dependent continuous `h`: measurable in `ω` for the past. -/
lemma measurable_past (hB : IsPlanarBrownian 𝓕 B P) {h : ℝ × ℂ → ℝ} (hh : Continuous h) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω => ∫ r in (0 : ℝ)..(t : ℝ), h (r, B r.toNNReal ω) := by
  have hcont : ∀ ω, Continuous fun r : ℝ => h (r, B (min r.toNNReal t) ω) := fun ω =>
    hh.comp (continuous_id.prodMk
      ((hB.continuous ω).comp (continuous_real_toNNReal.min continuous_const)))
  have hsm : ∀ r : ℝ, StronglyMeasurable[𝓕 t] fun ω => h (r, B (min r.toNNReal t) ω) := fun r =>
    (hh.measurable.comp (measurable_const.prodMk
      ((hB.measurable _).mono (𝓕.mono (min_le_right _ _)) le_rfl))).stronglyMeasurable
  have heq : (fun ω => ∫ r in (0 : ℝ)..(t : ℝ), h (r, B r.toNNReal ω))
      = fun ω => ∫ r in Ioc (0 : ℝ) t, h (r, B (min r.toNNReal t) ω) := by
    funext ω
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
    simp only [min_eq_left this]
  rw [heq]
  let : MeasurableSpace Ω := 𝓕 t
  have hu : StronglyMeasurable (Function.uncurry fun (r : ℝ) (ω : Ω) => h (r, B (min r.toNNReal t) ω)) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hcont hsm
  exact (StronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc (0 : ℝ) t)) hu).measurable

lemma continuous_comp_path (hB : IsPlanarBrownian 𝓕 B P) {h : ℝ × ℂ → ℝ} (hh : Continuous h) (ω : Ω) :
    Continuous fun r : ℝ => h (r, B r.toNNReal ω) :=
  hh.comp (continuous_id.prodMk ((hB.continuous ω).comp continuous_real_toNNReal))

/-- `∫_A h (a, B_b)` is jointly continuous in `(a, b)` for bounded continuous `h`. -/
lemma continuous_two (hB : IsPlanarBrownian 𝓕 B P) {h : ℝ × ℂ → ℝ} (hh : Continuous h) {C : ℝ}
    (hC : ∀ q, |h q| ≤ C) (A : Set Ω) :
    Continuous fun p : ℝ × ℝ => ∫ ω in A, h (p.1, B p.2.toNNReal ω) ∂P := by
  have := hB.isProbabilityMeasure
  refine continuous_of_dominated (bound := fun _ => C) (fun p => ?_) (fun p => ?_) (integrable_const _) ?_
  · exact (hh.measurable.comp (measurable_const.prodMk (hB.measurable' _))).aestronglyMeasurable
  · exact Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC _
  · exact Eventually.of_forall fun ω => hh.comp (continuous_fst.prodMk
      ((hB.continuous ω).comp (continuous_real_toNNReal.comp continuous_snd)))

lemma integrable_two (hB : IsPlanarBrownian 𝓕 B P) {h : ℝ × ℂ → ℝ} (hh : Continuous h) {C : ℝ}
    (hC : ∀ q, |h q| ≤ C) (a : ℝ) (b : ℝ≥0) : Integrable (fun ω => h (a, B b ω)) P := by
  have := hB.isProbabilityMeasure
  exact Integrable.of_bound (hh.measurable.comp (measurable_const.prodMk (hB.measurable' _))).aestronglyMeasurable C
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC _)

/-- Exchange of `∫_A` and the time integral. -/
lemma swap_time (hB : IsPlanarBrownian 𝓕 B P) {h : ℝ → Ω → ℝ} {C : ℝ} (hC : ∀ r ω, |h r ω| ≤ C)
    (hm : StronglyMeasurable (Function.uncurry h)) (a b : ℝ) (A : Set Ω) :
    ∫ r in a..b, (∫ ω in A, h r ω ∂P) = ∫ ω in A, (∫ r in a..b, h r ω) ∂P := by
  have := hB.isProbabilityMeasure
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) := by unfold uIoc; infer_instance
  refine intervalIntegral_integral_swap ?_
  refine Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]; exact hC _ _

lemma stronglyMeasurable_two (hB : IsPlanarBrownian 𝓕 B P) {h : ℝ × ℂ → ℝ} (hh : Continuous h)
    {a : ℝ → ℝ} {b : ℝ → ℝ≥0} (ha : Continuous a) (hb : Continuous b) :
    StronglyMeasurable (Function.uncurry fun (r : ℝ) (ω : Ω) => h (a r, B (b r) ω)) := by
  refine stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (fun ω => ?_) (fun r => ?_)
  · exact hh.comp (ha.prodMk ((hB.continuous ω).comp hb))
  · exact (hh.measurable.comp (measurable_const.prodMk (hB.measurable' _))).stronglyMeasurable

/-- The space formula: for fixed `c` and `A` in the past of `a`,
`∫_A (w (c, B_b) - w (c, B_a)) = ∫_a^b ∫_A ½Δw (c, B_r)`. -/
lemma space_increment (hB : IsPlanarBrownian 𝓕 B P) (hw : ContDiff ℝ 3 w) (hc : HasCompactSupport w)
    (c : ℝ) {s a b : ℝ} (hs : 0 ≤ s) (ha : s ≤ a) (hb : s ≤ b) {A : Set Ω} (hA : MeasurableSet[𝓕 s.toNNReal] A) :
    (∫ ω in A, w (c, B b.toNNReal ω) ∂P) - ∫ ω in A, w (c, B a.toNNReal ω) ∂P
      = ∫ r in a..b, (∫ ω in A, dZ w (c, B r.toNNReal ω) ∂P) := by
  have := hB.isProbabilityMeasure
  set F : ℂ → ℝ := fun y => w (c, y) with hFdef
  have hF : ContDiff ℝ 3 F := contDiff_slice hw c
  have hFc : HasCompactSupport F := by
    refine HasCompactSupport.intro (hc.isCompact.image continuous_snd) fun y hy => ?_
    refine image_eq_zero_of_notMem_tsupport (f := w) fun h => hy ?_
    exact ⟨(c, y), h, rfl⟩
  obtain ⟨C, Bd, hC, -⟩ := exists_bounds_of_hasCompactSupport hF hFc
  have hFsm := hF.continuous.measurable
  obtain ⟨Cw, -, hCw⟩ := exists_bound hw.continuous hc
  obtain ⟨CZ, -, hCZ⟩ := exists_bound (continuous_dZ hw) (compact_dZ hc)
  have hF0 : Integrable (fun ω => F (B 0 ω)) P := integrable_two hB hw.continuous hCw c 0
  have hM := hB.martingale_dynkin hF hC hF0
  have hgen : ∀ y, planarGen F y = dZ w (c, y) := fun y => planarGen_slice hw c y
  simp only [hgen] at hM
  set I : ℝ → Ω → ℝ := fun t ω => ∫ r in (0 : ℝ)..t, dZ w (c, B r.toNNReal ω) with hIdef
  have hcont : ∀ ω, Continuous fun r : ℝ => dZ w (c, B r.toNNReal ω) := fun ω =>
    (continuous_dZ hw).comp (continuous_const.prodMk ((hB.continuous ω).comp continuous_real_toNNReal))
  have hIint : ∀ t : ℝ≥0, Integrable (I t) P := fun t =>
    Integrable.of_bound ((measurable_past hB ((continuous_dZ hw).comp
        (continuous_const.prodMk continuous_snd) : Continuous fun q : ℝ × ℂ => dZ w (c, q.2)) t).mono
      (𝓕.le t) le_rfl).aestronglyMeasurable (CZ * t) (Eventually.of_forall fun ω => by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ)) (C := CZ)
          (f := fun r => dZ w (c, B r.toNNReal ω)) (fun r _ => by rw [Real.norm_eq_abs]; exact hCZ _)
        rwa [sub_zero, abs_of_nonneg t.coe_nonneg] at this)
  have hwint : ∀ t : ℝ≥0, Integrable (fun ω => w (c, B t ω)) P := integrable_two hB hw.continuous hCw c
  have hkey : ∀ t : ℝ, s ≤ t → (∫ ω in A, w (c, B t.toNNReal ω) ∂P) - ∫ ω in A, I t ω ∂P
      = (∫ ω in A, w (c, B s.toNNReal ω) ∂P) - ∫ ω in A, I s ω ∂P := by
    intro t ht
    have h := hM.setIntegral_eq (Real.toNNReal_le_toNNReal ht) hA
    have ht0 : 0 ≤ t := hs.trans ht
    simp only [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ ht0] at h
    have e : ∀ u : ℝ, 0 ≤ u → ∫ ω in A, (F (B u.toNNReal ω) - I u ω) ∂P
        = (∫ ω in A, w (c, B u.toNNReal ω) ∂P) - ∫ ω in A, I u ω ∂P := fun u hu => by
      refine integral_sub (hwint _).integrableOn ?_
      have := (hIint u.toNNReal).integrableOn (s := A)
      rwa [Real.coe_toNNReal _ hu] at this
    rw [e s hs, e t ht0] at h
    exact h.symm
  have hIInt : ∀ u : ℝ, 0 ≤ u → IntegrableOn (I u) A P := fun u hu => by
    have := (hIint u.toNNReal).integrableOn (s := A)
    rwa [Real.coe_toNNReal _ hu] at this
  have ha0 := hs.trans ha
  have hb0 := hs.trans hb
  have hsub : (∫ ω in A, I b ω ∂P) - ∫ ω in A, I a ω ∂P
      = ∫ ω in A, (∫ r in a..b, dZ w (c, B r.toNNReal ω)) ∂P := by
    rw [← integral_sub (hIInt b hb0) (hIInt a ha0)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    exact intervalIntegral.integral_interval_sub_left ((hcont ω).intervalIntegrable _ _)
      ((hcont ω).intervalIntegrable _ _)
  have hsw : ∫ r in a..b, (∫ ω in A, dZ w (c, B r.toNNReal ω) ∂P)
      = ∫ ω in A, (∫ r in a..b, dZ w (c, B r.toNNReal ω)) ∂P :=
    swap_time hB (fun r ω => hCZ _)
      (stronglyMeasurable_two hB (continuous_dZ hw) continuous_const continuous_real_toNNReal) a b A
  rw [hsw, ← hsub]
  linarith [hkey a ha, hkey b hb]

/-- The time derivative under the integral. -/
lemma time_increment (hB : IsPlanarBrownian 𝓕 B P) (hw : ContDiff ℝ 3 w) (hc : HasCompactSupport w)
    (c : ℝ≥0) (a b : ℝ) (A : Set Ω) :
    (∫ ω in A, w (b, B c ω) ∂P) - ∫ ω in A, w (a, B c ω) ∂P
      = ∫ r in a..b, (∫ ω in A, dS w (r, B c ω) ∂P) := by
  have := hB.isProbabilityMeasure
  obtain ⟨Cw, -, hCw⟩ := exists_bound hw.continuous hc
  obtain ⟨CS, -, hCS⟩ := exists_bound (continuous_dS hw) (compact_dS hc)
  have hsw : ∫ r in a..b, (∫ ω in A, dS w (r, B c ω) ∂P)
      = ∫ ω in A, (∫ r in a..b, dS w (r, B c ω)) ∂P :=
    swap_time hB (fun r ω => hCS _)
      (stronglyMeasurable_two hB (continuous_dS hw) continuous_id continuous_const) a b A
  rw [hsw, ← integral_sub (integrable_two hB hw.continuous hCw b c).integrableOn
    (integrable_two hB hw.continuous hCw a c).integrableOn]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hasDerivAt_slice hw r (B c ω)) ?_).symm
  exact ((continuous_dS hw).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _

lemma norm_integral_sub_mul {f : ℝ → ℝ} (hf : Continuous f) {a b L ε : ℝ}
    (h : ∀ u ∈ uIoc a b, |f u - L| ≤ ε) : |(∫ u in a..b, f u) - (b - a) * L| ≤ ε * |b - a| := by
  have e : (∫ u in a..b, f u) - (b - a) * L = ∫ u in a..b, (f u - L) := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  rw [e, ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => by
    rw [Real.norm_eq_abs]; exact h u hu

lemma hasDerivAt_diag (hB : IsPlanarBrownian 𝓕 B P) (hw : ContDiff ℝ 3 w) (hc : HasCompactSupport w)
    {s r : ℝ} (hs : 0 ≤ s) (hr : s < r) {A : Set Ω} (hA : MeasurableSet[𝓕 s.toNNReal] A) :
    HasDerivAt (fun t => ∫ ω in A, w (t, B t.toNNReal ω) ∂P)
      ((∫ ω in A, dS w (r, B r.toNNReal ω) ∂P) + ∫ ω in A, dZ w (r, B r.toNNReal ω) ∂P) r := by
  obtain ⟨CS, -, hCS⟩ := exists_bound (continuous_dS hw) (compact_dS hc)
  obtain ⟨CZ, -, hCZ⟩ := exists_bound (continuous_dZ hw) (compact_dZ hc)
  set ψ1 : ℝ × ℝ → ℝ := fun p => ∫ ω in A, dS w (p.1, B p.2.toNNReal ω) ∂P with hψ1
  set ψ2 : ℝ × ℝ → ℝ := fun p => ∫ ω in A, dZ w (p.1, B p.2.toNNReal ω) ∂P with hψ2
  have c1 : Continuous ψ1 := continuous_two hB (continuous_dS hw) hCS A
  have c2 : Continuous ψ2 := continuous_two hB (continuous_dZ hw) hCZ A
  change HasDerivAt _ (ψ1 (r, r) + ψ2 (r, r)) r
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have h1 := Metric.continuousAt_iff.1 (c1.continuousAt (x := (r, r))) (ε / 2) (half_pos hε)
  have h2 := Metric.continuousAt_iff.1 (c2.continuousAt (x := (r, r))) (ε / 2) (half_pos hε)
  obtain ⟨δ1, hδ1, h1⟩ := h1
  obtain ⟨δ2, hδ2, h2⟩ := h2
  rw [Metric.eventually_nhds_iff]
  refine ⟨min (min δ1 δ2) (r - s), lt_min (lt_min hδ1 hδ2) (sub_pos.2 hr), fun t ht => ?_⟩
  rw [Real.dist_eq] at ht
  have ht1 : |t - r| < δ1 := ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht2 : |t - r| < δ2 := ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hst : s ≤ t := by
    have := (abs_lt.1 (ht.trans_le (min_le_right _ _))).1
    linarith
  have hmem : ∀ u ∈ uIoc r t, |u - r| ≤ |t - r| := fun u hu =>
    abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hu)
  have b1 : |(∫ u in r..t, ψ1 (u, t)) - (t - r) * ψ1 (r, r)| ≤ ε / 2 * |t - r| := by
    refine norm_integral_sub_mul (c1.comp (continuous_id.prodMk continuous_const)) fun u hu => ?_
    refine le_of_lt (h1 (x := (u, t)) ?_)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt ((hmem u hu).trans_lt ht1) ht1
  have b2 : |(∫ u in r..t, ψ2 (r, u)) - (t - r) * ψ2 (r, r)| ≤ ε / 2 * |t - r| := by
    refine norm_integral_sub_mul (c2.comp (continuous_const.prodMk continuous_id)) fun u hu => ?_
    refine le_of_lt (h2 (x := (r, u)) ?_)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
    exact max_lt hδ2 ((hmem u hu).trans_lt ht2)
  have e1 := time_increment hB hw hc t.toNNReal r t A
  have e2 := space_increment hB hw hc r hs hr.le hst hA
  have key : (∫ ω in A, w (t, B t.toNNReal ω) ∂P) - (∫ ω in A, w (r, B r.toNNReal ω) ∂P)
      = (∫ u in r..t, ψ1 (u, t)) + ∫ u in r..t, ψ2 (r, u) := by
    change _ = (∫ u in r..t, (∫ ω in A, dS w (u, B t.toNNReal ω) ∂P))
      + ∫ u in r..t, (∫ ω in A, dZ w (r, B u.toNNReal ω) ∂P)
    rw [← e1, ← e2]
    ring
  rw [key, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have : (∫ u in r..t, ψ1 (u, t)) + (∫ u in r..t, ψ2 (r, u)) - (t - r) * (ψ1 (r, r) + ψ2 (r, r))
      = ((∫ u in r..t, ψ1 (u, t)) - (t - r) * ψ1 (r, r))
        + ((∫ u in r..t, ψ2 (r, u)) - (t - r) * ψ2 (r, r)) := by ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- `w (t, B_t) - ∫₀ᵗ (∂_s + ½Δ) w (r, B_r) dr` is a martingale. -/
theorem martingale_time (hB : IsPlanarBrownian 𝓕 B P) (hw : ContDiff ℝ 3 w) (hc : HasCompactSupport w) :
    Martingale (fun (t : ℝ≥0) ω => w ((t : ℝ), B t ω)
      - ∫ r in (0 : ℝ)..(t : ℝ), heatOp w (r, B r.toNNReal ω)) 𝓕 P := by
  have := hB.isProbabilityMeasure
  obtain ⟨Cw, -, hCw⟩ := exists_bound hw.continuous hc
  obtain ⟨CS, hCS0, hCS⟩ := exists_bound (continuous_dS hw) (compact_dS hc)
  obtain ⟨CZ, hCZ0, hCZ⟩ := exists_bound (continuous_dZ hw) (compact_dZ hc)
  set h : ℝ × ℂ → ℝ := fun q => dS w q + dZ w q with hh
  have hhc : Continuous h := (continuous_dS hw).add (continuous_dZ hw)
  have hhb : ∀ q, |h q| ≤ CS + CZ := fun q => (abs_add_le _ _).trans (add_le_add (hCS q) (hCZ q))
  have hop : ∀ q, heatOp w q = h q := heatOp_eq hw
  simp only [hop]
  have hm : ∀ t : ℝ≥0, Measurable[𝓕 t] fun ω =>
      w ((t : ℝ), B t ω) - ∫ r in (0 : ℝ)..(t : ℝ), h (r, B r.toNNReal ω) := fun t =>
    (hw.continuous.measurable.comp (measurable_const.prodMk (hB.measurable t))).sub (measurable_past hB hhc t)
  have hIint : ∀ t : ℝ≥0, Integrable (fun ω => ∫ r in (0 : ℝ)..(t : ℝ), h (r, B r.toNNReal ω)) P := fun t =>
    Integrable.of_bound ((measurable_past hB hhc t).mono (𝓕.le t) le_rfl).aestronglyMeasurable ((CS + CZ) * t)
      (Eventually.of_forall fun ω => by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ)) (C := CS + CZ)
          (f := fun r => h (r, B r.toNNReal ω)) (fun r _ => by rw [Real.norm_eq_abs]; exact hhb _)
        rwa [sub_zero, abs_of_nonneg t.coe_nonneg] at this)
  have hwint : ∀ t : ℝ≥0, Integrable (fun ω => w ((t : ℝ), B t ω)) P := fun t =>
    integrable_two hB hw.continuous hCw _ t
  refine ⟨fun t => (hm t).stronglyMeasurable, fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) ((hwint t).sub (hIint t))
    (fun A _ _ => ((hwint s).sub (hIint s)).integrableOn) (fun A hA _ => ?_)
    (hm s).stronglyMeasurable.aestronglyMeasurable).symm
  have hs : (0 : ℝ) ≤ s := s.coe_nonneg
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  have hA' : MeasurableSet[𝓕 (s : ℝ).toNNReal] A := by rwa [Real.toNNReal_coe]
  set g : ℝ → ℝ := fun u => ∫ ω in A, w (u, B u.toNNReal ω) ∂P with hg
  set g' : ℝ → ℝ := fun u => (∫ ω in A, dS w (u, B u.toNNReal ω) ∂P)
    + ∫ ω in A, dZ w (u, B u.toNNReal ω) ∂P with hg'
  have diag : ∀ (k : ℝ × ℂ → ℝ), Continuous k → ∀ C, (∀ q, |k q| ≤ C) →
      Continuous fun u : ℝ => ∫ ω in A, k (u, B u.toNNReal ω) ∂P := fun k hk C hC =>
    (continuous_two hB hk hC A).comp (continuous_id.prodMk continuous_id)
  have cg : Continuous g := diag w hw.continuous Cw hCw
  have cg' : Continuous g' := (diag _ (continuous_dS hw) CS hCS).add (diag _ (continuous_dZ hw) CZ hCZ)
  have ftc : ∫ u in (s : ℝ)..(t : ℝ), g' u = g t - g s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst' cg.continuousOn
      (fun u hu => hasDerivAt_diag hB hw hc hs hu.1 hA') (cg'.intervalIntegrable _ _)
  have hcont : ∀ ω, Continuous fun r : ℝ => h (r, B r.toNNReal ω) := fun ω => continuous_comp_path hB hhc ω
  have hsw : ∫ u in (s : ℝ)..(t : ℝ), g' u
      = ∫ ω in A, (∫ r in (s : ℝ)..(t : ℝ), h (r, B r.toNNReal ω)) ∂P := by
    rw [← swap_time hB (h := fun r ω => h (r, B r.toNNReal ω)) (fun r ω => hhb _)
      (stronglyMeasurable_two hB hhc continuous_id continuous_real_toNNReal)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    change _ = ∫ ω in A, (dS w (u, B u.toNNReal ω) + dZ w (u, B u.toNNReal ω)) ∂P
    exact (integral_add (integrable_two hB (continuous_dS hw) hCS u _).integrableOn
      (integrable_two hB (continuous_dZ hw) hCZ u _).integrableOn).symm
  have hsub : (∫ ω in A, (∫ r in (0 : ℝ)..(t : ℝ), h (r, B r.toNNReal ω)) ∂P)
      - ∫ ω in A, (∫ r in (0 : ℝ)..(s : ℝ), h (r, B r.toNNReal ω)) ∂P
      = ∫ ω in A, (∫ r in (s : ℝ)..(t : ℝ), h (r, B r.toNNReal ω)) ∂P := by
    rw [← integral_sub (hIint t).integrableOn (hIint s).integrableOn]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    exact intervalIntegral.integral_interval_sub_left ((hcont ω).intervalIntegrable _ _)
      ((hcont ω).intervalIntegrable _ _)
  simp only [hg, Real.toNNReal_coe] at ftc
  simp only [Pi.sub_apply]
  rw [integral_sub (hwint s).integrableOn (hIint s).integrableOn,
    integral_sub (hwint t).integrableOn (hIint t).integrableOn]
  linarith

/-- Dynkin's formula for compactly supported `w` at a stopping time `σ ≤ T`. -/
lemma dynkin_compact (hB : IsPlanarBrownian 𝓕 B P) (hw : ContDiff ℝ 3 w) (hc : HasCompactSupport w)
    {x : ℂ} (hx : ∀ ω, B 0 ω = x) {σ : Ω → ℝ≥0∞} (hσ : IsStoppingTime 𝓕 σ) {T : ℝ≥0}
    (hle : ∀ ω, σ ω ≤ T) :
    ∫ ω, w (((σ ω).toNNReal : ℝ), B (σ ω).toNNReal ω) ∂P = w (0, x)
      + ∫ ω, (∫ r in (0 : ℝ)..((σ ω).toNNReal : ℝ), heatOp w (r, B r.toNNReal ω)) ∂P := by
  have := hB.isProbabilityMeasure
  obtain ⟨Cw, -, hCw⟩ := exists_bound hw.continuous hc
  obtain ⟨CS, hCS0, hCS⟩ := exists_bound (continuous_dS hw) (compact_dS hc)
  obtain ⟨CZ, hCZ0, hCZ⟩ := exists_bound (continuous_dZ hw) (compact_dZ hc)
  set h : ℝ × ℂ → ℝ := fun q => dS w q + dZ w q with hh
  have hhc : Continuous h := (continuous_dS hw).add (continuous_dZ hw)
  have hhb : ∀ q, |h q| ≤ CS + CZ := fun q => (abs_add_le _ _).trans (add_le_add (hCS q) (hCZ q))
  have hop : ∀ q, heatOp w q = h q := heatOp_eq hw
  have hM := martingale_time hB hw hc
  simp only [hop] at hM ⊢
  set I : ℝ≥0 → Ω → ℝ := fun t ω => ∫ r in (0 : ℝ)..(t : ℝ), h (r, B r.toNNReal ω) with hI
  have hIc : ∀ ω, Continuous fun t : ℝ≥0 => I t ω := fun ω =>
    (intervalIntegral.continuous_primitive
      (fun a b => (continuous_comp_path hB hhc ω).intervalIntegrable a b) 0).comp NNReal.continuous_coe
  have hwc : ∀ ω, Continuous fun t : ℝ≥0 => w ((t : ℝ), B t ω) := fun ω =>
    hw.continuous.comp (NNReal.continuous_coe.prodMk (hB.continuous ω))
  have hIb : ∀ (t : ℝ≥0) ω, |I t ω| ≤ (CS + CZ) * t := fun t ω => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ)) (C := CS + CZ)
      (f := fun r => h (r, B r.toNNReal ω)) (fun r _ => by rw [Real.norm_eq_abs]; exact hhb _)
    rwa [sub_zero, abs_of_nonneg t.coe_nonneg] at this
  have key := integral_untopA_eq_of_le hM (fun ω => (hwc ω).sub (hIc ω)) (T := T)
    (B := Cw + (CS + CZ) * T) (fun t ht ω => by
      refine (abs_sub _ _).trans (add_le_add (hCw _) ((hIb t ω).trans ?_))
      exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) (add_nonneg hCS0 hCZ0)) hσ hle
  set S : Ω → ℝ≥0 := fun ω => (σ ω).toNNReal with hS
  have hSm : Measurable S := by
    have : Measurable σ := by
      refine measurable_of_Iic fun a => ?_
      rcases eq_or_ne a ⊤ with rfl | ha
      · simp
      · have e : σ ⁻¹' Iic a = {ω | σ ω ≤ (a.toNNReal : ℝ≥0∞)} := by
          rw [ENNReal.coe_toNNReal ha]; rfl
        rw [e]
        exact 𝓕.le _ _ (hσ a.toNNReal)
    exact this.ennreal_toNNReal
  have hST : ∀ ω, S ω ≤ T := fun ω => by
    have := hle ω
    exact (ENNReal.toNNReal_le_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top this)
      ENNReal.coe_ne_top).2 this
  have hBS : Measurable fun ω => B (S ω) ω := hB.measurable_comp_time hSm
  have hwS : Integrable (fun ω => w ((S ω : ℝ), B (S ω) ω)) P :=
    Integrable.of_bound (hw.continuous.measurable.comp
      ((measurable_coe_nnreal_real.comp hSm).prodMk hBS)).aestronglyMeasurable Cw
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hCw _)
  have hIS : Integrable (fun ω => I (S ω) ω) P := by
    have hIm : ∀ t, StronglyMeasurable (I t) := fun t =>
      ((measurable_past hB hhc t).mono (𝓕.le t) le_rfl).stronglyMeasurable
    have hu : StronglyMeasurable (Function.uncurry I) :=
      stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hIc hIm
    refine Integrable.of_bound (hu.comp_measurable (hSm.prodMk measurable_id)).aestronglyMeasurable
      ((CS + CZ) * T) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact (hIb (S ω) ω).trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (hST ω)) (add_nonneg hCS0 hCZ0))
  have h0 : ∀ ω, w (((0 : ℝ≥0) : ℝ), B 0 ω)
      - (∫ r in (0 : ℝ)..((0 : ℝ≥0) : ℝ), h (r, B r.toNNReal ω)) = w (0, x) := fun ω => by
    simp [hx ω]
  simp only [h0, integral_const, probReal_univ, one_smul] at key
  change ∫ ω, (w ((S ω : ℝ), B (S ω) ω) - I (S ω) ω) ∂P = w (0, x) at key
  rw [integral_sub hwS hIS] at key
  change ∫ ω, w ((S ω : ℝ), B (S ω) ω) ∂P = w (0, x) + ∫ ω, I (S ω) ω ∂P
  linarith

end martingale

/-! ## The exit from a bounded open set -/

/-- Dynkin's formula with time, at the exit from a bounded open set, cut at `T`. -/
theorem dynkin_time {B : ℝ≥0 → Ω → ℂ} (hB : IsPlanarBrownian 𝓕 B P) {x : ℂ} (hx : ∀ ω, B 0 ω = x)
    {V U : Set ℂ} (hV : IsOpen V) (hVb : Bornology.IsBounded V) (hxV : x ∈ V) (hU : IsOpen U) (hVU : closure V ⊆ U)
    {T : ℝ≥0} {η : ℝ} (hη : 0 < η) {v : ℝ × ℂ → ℝ} (hv : ContDiffOn ℝ 3 v (Ioo (-η) (T + η) ×ˢ U)) :
    let S : Ω → ℝ≥0 := fun ω => (min (exitTime V (B · ω)) (T : ℝ≥0∞)).toNNReal
    ∫ ω, v ((S ω : ℝ), B (S ω) ω) ∂P = v (0, x) + ∫ ω, (∫ r in (0 : ℝ)..(S ω : ℝ), heatOp v (r, B r.toNNReal ω)) ∂P := by
  intro S
  set K : Set (ℝ × ℂ) := Icc 0 (T : ℝ) ×ˢ closure V with hK
  set O : Set (ℝ × ℂ) := Ioo (-η) (T + η) ×ˢ U with hO
  have hKc : IsCompact K := isCompact_Icc.prod hVb.isCompact_closure
  have hOo : IsOpen O := isOpen_Ioo.prod hU
  have hKO : K ⊆ O := prod_mono (Icc_subset_Ioo (neg_lt_zero.2 hη) (lt_add_of_pos_right _ hη)) hVU
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hKc hOo hKO
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℝ × ℂ)
    (n := 3) hKc.isClosed hKL
  have hχ : ContDiff ℝ 3 (χ : ℝ × ℂ → ℝ) := contMDiff_iff_contDiff.1 χ.contMDiff
  have hχc : HasCompactSupport (χ : ℝ × ℂ → ℝ) := HasCompactSupport.intro hL (fun q hq => hχ0 q hq)
  have hχs : tsupport (χ : ℝ × ℂ → ℝ) ⊆ O := by
    refine (closure_minimal (fun q hq => ?_) hL.isClosed).trans hLO
    by_contra h
    exact hq (hχ0 q h)
  set w : ℝ × ℂ → ℝ := fun q => χ q * v q with hwdef
  have hw : ContDiff ℝ 3 w := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q ∈ O
    · exact hχ.contDiffAt.mul (hv.contDiffAt (hOo.mem_nhds hq))
    · have h0 : (χ : ℝ × ℂ → ℝ) =ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hq (hχs h)
      have : w =ᶠ[𝓝 q] fun _ => 0 := h0.mono fun p hp => by simp [hwdef, hp]
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hwc : HasCompactSupport w := hχc.mul_right
  have hwv : ∀ q ∈ K, w =ᶠ[𝓝 q] v := fun q hq => by
    have : ∀ᶠ p in 𝓝 q, χ p = 1 := hχ1.filter_mono (nhds_le_nhdsSet hq)
    exact this.mono fun p hp => by simp [hwdef, hp]
  have hop : ∀ q ∈ K, heatOp w q = heatOp v q := fun q hq => by
    have h := hwv q hq
    have h1 : (fun r => w (r, q.2)) =ᶠ[𝓝 q.1] fun r => v (r, q.2) :=
      (show Tendsto (fun r : ℝ => (r, q.2)) (𝓝 q.1) (𝓝 q) from
        (continuous_id.prodMk continuous_const).tendsto _).eventually h
    have h2 : (fun z => w (q.1, z)) =ᶠ[𝓝 q.2] fun z => v (q.1, z) :=
      (show Tendsto (fun z : ℂ => (q.1, z)) (𝓝 q.2) (𝓝 q) from
        (continuous_const.prodMk continuous_id).tendsto _).eventually h
    unfold heatOp
    rw [h1.deriv_eq, (laplacian_congr_nhds h2).eq_of_nhds]
  have hτ : IsStoppingTime 𝓕 (fun ω => min (exitTime V (B · ω)) (T : ℝ≥0∞)) :=
    (isStoppingTime_exitTime hB.measurable hB.continuous hV).min_const T
  have hST : ∀ ω, S ω ≤ T := fun ω => toNNReal_min_le _ _
  have hmem : ∀ ω, ∀ r : ℝ, 0 ≤ r → r ≤ S ω → (r, B r.toNNReal ω) ∈ K := fun ω r hr0 hr => by
    refine ⟨⟨hr0, hr.trans (NNReal.coe_le_coe.2 (hST ω))⟩, ?_⟩
    refine mem_closure_of_le_exitTime hV (hB.continuous ω) (by rw [hx ω]; exact hxV) ?_
    have h1 : r.toNNReal ≤ S ω := Real.toNNReal_le_iff_le_coe.2 hr
    refine (ENNReal.coe_le_coe.2 h1).trans ?_
    exact (ENNReal.coe_toNNReal_le_self).trans (min_le_left _ _)
  have key := dynkin_compact hB hw hwc hx hτ (T := T) (fun ω => min_le_right _ _)
  change ∫ ω, w ((S ω : ℝ), B (S ω) ω) ∂P = w (0, x)
    + ∫ ω, (∫ r in (0 : ℝ)..(S ω : ℝ), heatOp w (r, B r.toNNReal ω)) ∂P at key
  have e1 : ∀ ω, w ((S ω : ℝ), B (S ω) ω) = v ((S ω : ℝ), B (S ω) ω) := fun ω => by
    have := hmem ω (S ω) (S ω).coe_nonneg le_rfl
    rw [Real.toNNReal_coe] at this
    exact (hwv _ this).eq_of_nhds
  have e2 : w (0, x) = v (0, x) :=
    (hwv _ ⟨⟨le_rfl, T.coe_nonneg⟩, subset_closure hxV⟩).eq_of_nhds
  have e3 : ∀ ω, (∫ r in (0 : ℝ)..(S ω : ℝ), heatOp w (r, B r.toNNReal ω))
      = ∫ r in (0 : ℝ)..(S ω : ℝ), heatOp v (r, B r.toNNReal ω) := fun ω => by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le (S ω).coe_nonneg] at hr
    exact hop _ (hmem ω r hr.1 hr.2)
  simpa only [e1, e2, e3] using key

/-! ## Moments of the running maximum -/

section moments

variable {B : ℝ≥0 → Ω → ℂ}

lemma integrable_norm_pow_increment (hB : IsPlanarBrownian 𝓕 B P) {x : ℂ} (hx : ∀ ω, B 0 ω = x) (t : ℝ≥0) (m : ℕ) :
    Integrable (fun ω => ‖B t ω - x‖ ^ m) P := by
  have h1 : Integrable (fun w : ℂ => ‖w‖ ^ m) (planarGaussian (t - 0)) := by
    refine Integrable.mono' (((PlanarBM.integrable_abs_re_pow_planarGaussian (t - 0) m).add
      (PlanarBM.integrable_abs_im_pow_planarGaussian (t - 0) m)).const_mul (2 ^ m))
      (continuous_norm.pow m).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    have h2 : ‖w‖ ≤ 2 * max |w.re| |w.im| := by
      refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
      rw [two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 m).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg zero_le_two _)
    change max |w.re| |w.im| ^ m ≤ |w.re| ^ m + |w.im| ^ m
    rcases max_cases |w.re| |w.im| with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
    · exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
  rw [← hB.map_sub 0 t bot_le] at h1
  have := (integrable_map_measure (continuous_norm.pow m).aestronglyMeasurable
    (hB.measurable_sub 0 t).aemeasurable).1 h1
  simpa [Function.comp_def, hx] using this

lemma integral_increment (hB : IsPlanarBrownian 𝓕 B P) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (B t ω - B s ω) ∂P = 0 := by
  have h : ∫ w, w ∂(planarGaussian (t - s)) = 0 := by
    have hi : Integrable (fun w : ℂ => w) (planarGaussian (t - s)) :=
      (integrable_norm_iff aestronglyMeasurable_id).1 (PlanarBM.integrable_norm_planarGaussian _)
    apply Complex.ext
    · have := Complex.reCLM.integral_comp_comm hi
      simp only [Complex.reCLM_apply] at this
      rw [← this, PlanarBM.integral_re_planarGaussian, Complex.zero_re]
    · have := Complex.imCLM.integral_comp_comm hi
      simp only [Complex.imCLM_apply] at this
      rw [← this, PlanarBM.integral_im_planarGaussian, Complex.zero_im]
  rw [← hB.map_sub s t hst] at h
  have e := integral_map (μ := P) (f := fun w : ℂ => w) (hB.measurable_sub s t).aemeasurable
    aestronglyMeasurable_id
  exact e.symm.trans h

lemma martingale_sub_start (hB : IsPlanarBrownian 𝓕 B P) {x : ℂ} (hx : ∀ ω, B 0 ω = x) :
    Martingale (fun t ω => B t ω - x) 𝓕 P := by
  have := hB.isProbabilityMeasure
  have hint : ∀ t, Integrable (fun ω => B t ω - x) P := fun t => by
    have := hB.integrable_norm_sub (bot_le : (0 : ℝ≥0) ≤ t)
    refine (integrable_norm_iff ((hB.measurable' t).sub_const x).aestronglyMeasurable).1 ?_
    have e : (fun ω => ‖B t ω - x‖) = fun ω => ‖B t ω - B 0 ω‖ := by
      funext ω; rw [hx ω]
    rw [e]; exact this
  have had : ∀ t, StronglyMeasurable[𝓕 t] fun ω => B t ω - x := fun t =>
    ((hB.measurable t).sub_const x).stronglyMeasurable
  refine ⟨had, fun s t hst => ?_⟩
  have hinc : Integrable (fun ω => B t ω - B s ω) P := by
    refine ((hint t).sub (hint s)).congr (Eventually.of_forall fun ω => ?_)
    simp
  have e : (fun ω => B t ω - x) = (fun ω => B t ω - B s ω) + fun ω => B s ω - x := by
    funext ω; simp
  have hle : MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance ≤ mΩ :=
    (hB.measurable_sub s t).comap_le
  have h1 : P[fun ω => B t ω - B s ω | 𝓕 s] =ᵐ[P] fun _ => ∫ ω, (B t ω - B s ω) ∂P :=
    condExp_indep_eq hle (𝓕.le s) (comap_measurable _).stronglyMeasurable (hB.indep s t hst)
  have h2 : P[fun ω => B s ω - x | 𝓕 s] = fun ω => B s ω - x :=
    condExp_of_stronglyMeasurable (𝓕.le s) (had s) (hint s)
  change P[fun ω => B t ω - x | 𝓕 s] =ᵐ[P] fun ω => B s ω - x
  rw [e]
  refine (condExp_add hinc (hint s) _).trans ?_
  filter_upwards [h1] with ω hω
  rw [Pi.add_apply, hω, h2, integral_increment hB hst, zero_add]

/-- All moments of the running maximum. -/
theorem integrable_sup_pow (hB : IsPlanarBrownian 𝓕 B P) {x : ℂ} (hx : ∀ ω, B 0 ω = x) (t : ℝ≥0) (n : ℕ) :
    Integrable (fun ω => (⨆ s : Iic t, ‖B s ω‖) ^ n) P := by
  have := hB.isProbabilityMeasure
  set m : ℕ := n + 2 with hm
  -- the dyadic times in `[0, t]`
  set g : ℕ → ℕ → ℝ≥0 := fun N k => t * ((min k (2 ^ N) : ℕ) : ℝ≥0) / 2 ^ N with hg
  have hgmono : ∀ N, Monotone (g N) := fun N a b hab => by
    simp only [hg]
    gcongr
  have hgt : ∀ N k, g N k ≤ t := fun N k => by
    simp only [hg]
    rw [div_le_iff₀ (by positivity)]
    gcongr
    exact_mod_cast min_le_right k (2 ^ N)
  have hgend : ∀ N, g N (2 ^ N) = t := fun N => by
    simp only [hg, min_self, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_div_cancel_right₀ t (by positivity)
  set Y : ℝ≥0 → Ω → ℝ := fun s ω => ‖B s ω - x‖ with hY
  set F : ℕ → Ω → ℝ := fun N ω =>
    (Finset.range (2 ^ N + 1)).sup' Finset.nonempty_range_add_one (fun k => Y (g N k) ω) with hF
  have hYm : ∀ s, Measurable (Y s) := fun s => ((hB.measurable' s).sub_const x).norm
  have hFm : ∀ N, Measurable (F N) := fun N => by
    have e : F N = (Finset.range (2 ^ N + 1)).sup' Finset.nonempty_range_add_one (fun k => Y (g N k)) := by
      funext ω
      rw [Finset.sup'_apply]
    rw [e]
    exact Finset.measurable_sup' _ fun k _ => hYm _
  have hF0 : ∀ N ω, 0 ≤ F N ω := fun N ω =>
    Finset.le_sup'_of_le _ (Finset.mem_range.2 (Nat.succ_pos _)) (norm_nonneg _)
  have hX := martingale_sub_start hB hx
  have hYi : ∀ s, Integrable (Y s) P := fun s => (hX.integrable s).norm
  have hmem : MemLp (Y t) (ENNReal.ofReal (m : ℝ)) P := by
    have hm0 : m ≠ 0 := by omega
    rw [ENNReal.ofReal_natCast]
    refine (integrable_norm_rpow_iff (hYm t).aestronglyMeasurable (Nat.cast_ne_zero.2 hm0)
      (ENNReal.natCast_ne_top m)).1 ?_
    have e : (fun ω => ‖Y t ω‖ ^ (m : ℝ≥0∞).toReal) = fun ω => ‖B t ω - x‖ ^ m := by
      funext ω
      rw [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg]
      exact norm_nonneg _
    rw [e]
    exact integrable_norm_pow_increment hB hx t m
  set C : ℝ≥0∞ := ENNReal.ofReal ((m : ℝ) / ((m : ℝ) - 1)) * eLpNorm (Y t) (ENNReal.ofReal (m : ℝ)) P with hC
  have hCtop : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmem.eLpNorm_ne_top
  have hbound : ∀ N, eLpNorm (F N) (ENNReal.ofReal (m : ℝ)) P ≤ C := by
    intro N
    set 𝒢 : Filtration ℕ mΩ :=
      { seq := fun k => 𝓕 (g N k)
        mono' := fun a b hab => 𝓕.mono (hgmono N hab)
        le' := fun k => 𝓕.le _ } with h𝒢
    have hsub : Submartingale (fun k ω => Y (g N k) ω) 𝒢 P := by
      refine ⟨fun k => ((hB.measurable (g N k)).stronglyMeasurable.sub stronglyMeasurable_const).norm,
        fun i j hij => ?_, fun k => hYi _⟩
      have h1 := hX.condExp_ae_eq (hgmono N hij)
      have h2 := norm_condExp_le (μ := P) (m := 𝓕 (g N i)) (fun ω => B (g N j) ω - x)
      filter_upwards [h1, h2] with ω h1 h2
      rw [h1] at h2
      exact h2
    have := maximal_ineq_Lp (μ := P) hsub (fun k ω => norm_nonneg _) (p := (m : ℝ))
      (by exact_mod_cast (show 1 < m by omega)) (2 ^ N)
    rw [hgend] at this
    exact this
  have hmono : ∀ ω, Monotone fun N => F N ω := fun ω => monotone_nat_of_le_succ fun N => by
    refine Finset.sup'_le _ _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hk' : k ≤ 2 ^ N := by omega
    have h2k : 2 * k ≤ 2 ^ (N + 1) := by rw [pow_succ]; omega
    have e : g (N + 1) (2 * k) = g N k := by
      simp only [hg, min_eq_left hk', min_eq_left h2k]
      rw [pow_succ]
      push_cast
      rw [mul_left_comm, mul_comm (2 ^ N : ℝ≥0) 2]
      exact mul_div_mul_left _ _ two_ne_zero
    rw [← e]
    exact Finset.le_sup' (fun k => Y (g (N + 1) k) ω) (Finset.mem_range.2 (Nat.lt_succ_of_le h2k))
  set G : Ω → ℝ≥0∞ := fun ω => ⨆ N, ENNReal.ofReal (F N ω) ^ m with hG
  have hGm : Measurable G := Measurable.iSup fun N => ((hFm N).ennreal_ofReal).pow_const m
  have hGint : ∫⁻ ω, G ω ∂P ≤ C ^ m := by
    rw [hG, lintegral_iSup (fun N => ((hFm N).ennreal_ofReal).pow_const m)
      (fun a b hab ω => by
        exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hmono ω hab)) m)]
    refine iSup_le fun N => ?_
    have h := hbound N
    have hm0 : (ENNReal.ofReal (m : ℝ)) ≠ 0 := by
      rw [ENNReal.ofReal_natCast]; exact_mod_cast (show m ≠ 0 by omega)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hm0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Nat.cast_nonneg m)] at h
    have h' := ENNReal.rpow_le_rpow h (Nat.cast_nonneg (α := ℝ) m)
    rw [one_div, ENNReal.rpow_inv_rpow (by exact_mod_cast (show m ≠ 0 by omega)),
      ENNReal.rpow_natCast] at h'
    refine le_of_eq_of_le (lintegral_congr fun ω => ?_) h'
    rw [Real.enorm_of_nonneg (hF0 N ω), ENNReal.rpow_natCast]
  have hGfin : ∀ᵐ ω ∂P, G ω < ⊤ := ae_lt_top hGm (ne_top_of_le_ne_top (ENNReal.pow_ne_top hCtop) hGint)
  have hGtoReal : Integrable (fun ω => (G ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hGm.aemeasurable
      (ne_top_of_le_ne_top (ENNReal.pow_ne_top hCtop) hGint)
  -- the supremum over `[0, t]` is bounded by the supremum over the dyadic times
  have hbdd : ∀ ω, BddAbove (range fun s : Iic t => ‖B s ω‖) := fun ω => by
    have := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).bddAbove_image
      ((hB.continuous ω).norm.continuousOn)
    refine this.mono ?_
    rintro _ ⟨s, rfl⟩
    exact ⟨s, ⟨bot_le, s.2⟩, rfl⟩
  have hsup : ∀ ω, G ω < ⊤ → ∀ s : ℝ≥0, s ≤ t → Y s ω ^ m ≤ (G ω).toReal := by
    intro ω hω s hs
    have hdy : ∀ N k : ℕ, k ≤ 2 ^ N → Y (g N k) ω ^ m ≤ (G ω).toReal := by
      intro N k hk
      have h1 : Y (g N k) ω ≤ F N ω :=
        Finset.le_sup' (fun k => Y (g N k) ω) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
      have h2 : ENNReal.ofReal (Y (g N k) ω ^ m) ≤ G ω := by
        rw [ENNReal.ofReal_pow (show 0 ≤ Y (g N k) ω from norm_nonneg _)]
        exact le_trans (pow_le_pow_left' (ENNReal.ofReal_le_ofReal h1) m)
          (le_iSup (fun N => ENNReal.ofReal (F N ω) ^ m) N)
      exact (ENNReal.ofReal_le_iff_le_toReal hω.ne).1 h2
    rcases eq_or_ne t 0 with ht | ht
    · have hs0 : s = 0 := le_antisymm (ht ▸ hs) bot_le
      have e : g 0 0 = s := by simp [hg, hs0]
      rw [← e]
      exact hdy 0 0 (Nat.zero_le _)
    have htpos : 0 < (t : ℝ) := by exact_mod_cast pos_iff_ne_zero.2 ht
    set k : ℕ → ℕ := fun N => ⌊(s : ℝ) / t * 2 ^ N⌋₊ with hk
    have hratio : (s : ℝ) / t ≤ 1 := (div_le_one htpos).2 (NNReal.coe_le_coe.2 hs)
    have hkle : ∀ N, k N ≤ 2 ^ N := fun N => by
      refine Nat.floor_le_of_le ?_
      push_cast
      exact mul_le_of_le_one_left (by positivity) hratio
    have hlim : Tendsto (fun N => g N (k N)) atTop (𝓝 s) := by
      rw [← NNReal.tendsto_coe]
      have e : ∀ N, ((g N (k N) : ℝ≥0) : ℝ) = t * ((k N : ℝ) / 2 ^ N) := fun N => by
        simp only [hg, min_eq_left (hkle N)]
        push_cast
        ring
      simp only [e]
      have h1 : Tendsto (fun N => (k N : ℝ) / 2 ^ N) atTop (𝓝 ((s : ℝ) / t)) :=
        (tendsto_nat_floor_mul_div_atTop (div_nonneg s.coe_nonneg t.coe_nonneg)).comp
          (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
      have := h1.const_mul (t : ℝ)
      rwa [mul_div_cancel₀ _ htpos.ne'] at this
    have hYc : Continuous fun s : ℝ≥0 => Y s ω ^ m := (((hB.continuous ω).sub continuous_const).norm).pow m
    exact le_of_tendsto' ((hYc.tendsto s).comp hlim) fun N => hdy N (k N) (hkle N)
  have hmeas : AEStronglyMeasurable (fun ω => (⨆ s : Iic t, ‖B s ω‖) ^ n) P := by
    refine (Measurable.pow_const ?_ n).aestronglyMeasurable
    have : Nonempty (Iic t) := ⟨⟨0, show (0 : ℝ≥0) ≤ t from bot_le⟩⟩
    have e : (fun ω => ⨆ s : Iic t, ‖B s ω‖)
        = fun ω => ⨆ k : ℕ, ‖B (TopologicalSpace.denseSeq (Iic t) k) ω‖ := by
      funext ω
      have hc : Continuous fun s : Iic t => ‖B s ω‖ := ((hB.continuous ω).comp continuous_subtype_val).norm
      have hb' : BddAbove (range fun k => ‖B (TopologicalSpace.denseSeq (Iic t) k) ω‖) :=
        (hbdd ω).mono (by rintro _ ⟨k, rfl⟩; exact ⟨_, rfl⟩)
      refine le_antisymm (ciSup_le fun s => ?_) (ciSup_le fun k => le_ciSup (hbdd ω) _)
      refine (TopologicalSpace.denseRange_denseSeq (Iic t)).induction_on s
        (isClosed_le hc continuous_const) fun k => le_ciSup hb' k
    rw [e]
    exact Measurable.iSup fun k => (hB.measurable' _).norm
  have hdom : Integrable (fun ω => 2 ^ n * ((1 + ‖x‖ ^ n) + (1 + ‖x‖ ^ n) * ((G ω).toReal + 1))) P :=
    ((integrable_const (1 + ‖x‖ ^ n)).add
      ((hGtoReal.add (integrable_const 1)).const_mul (1 + ‖x‖ ^ n))).const_mul (2 ^ n)
  refine Integrable.mono' hdom hmeas ?_
  filter_upwards [hGfin] with ω hω
  have : Nonempty (Iic t) := ⟨⟨0, show (0 : ℝ≥0) ≤ t from bot_le⟩⟩
  have hS0 : 0 ≤ ⨆ s : Iic t, ‖B s ω‖ := Real.iSup_nonneg fun _ => norm_nonneg _
  set R : ℝ := (G ω).toReal with hR
  have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
  have hroot : ∀ s : Iic t, ‖B s ω‖ ≤ (R + 1) ^ ((m : ℝ)⁻¹) + ‖x‖ := fun s => by
    have h1 : Y s ω ≤ (R + 1) ^ ((m : ℝ)⁻¹) := by
      have h2 := hsup ω hω s s.2
      have h3 : (Y s ω ^ m) ^ ((m : ℝ)⁻¹) ≤ (R + 1) ^ ((m : ℝ)⁻¹) :=
        Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) (by linarith) (by positivity)
      rwa [Real.pow_rpow_inv_natCast (show 0 ≤ Y s ω from norm_nonneg _) (by omega)] at h3
    have h4 : ‖B s ω‖ ≤ Y s ω + ‖x‖ := norm_le_norm_sub_add _ _
    linarith
  have hsupR : (⨆ s : Iic t, ‖B s ω‖) ≤ (R + 1) ^ ((m : ℝ)⁻¹) + ‖x‖ := ciSup_le hroot
  set a : ℝ := (R + 1) ^ ((m : ℝ)⁻¹) with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow (by linarith) (by positivity)
  have ha0 : 0 ≤ a := zero_le_one.trans ha1
  have han : a ^ n ≤ R + 1 := by
    have h1 : a ^ n ≤ a ^ m := pow_le_pow_right₀ ha1 (by omega)
    refine h1.trans (le_of_eq ?_)
    exact Real.rpow_inv_natCast_pow (by linarith) (by omega)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hS0 _)]
  refine (pow_le_pow_left₀ hS0 hsupR n).trans ((add_pow_le ha0 (norm_nonneg x) n).trans ?_)
  have h2n : (2 : ℝ) ^ (n - 1) ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)
  have hxn : 0 ≤ ‖x‖ ^ n := pow_nonneg (norm_nonneg _) _
  refine mul_le_mul h2n ?_ (add_nonneg (pow_nonneg ha0 _) hxn) (by positivity)
  have : 0 ≤ ‖x‖ ^ n * (R + 1) := mul_nonneg hxn (by linarith)
  nlinarith

end moments

/-! ## The heat equation in an open set -/

lemma heatOp_shift (v : ℝ × ℂ → ℝ) (ε s : ℝ) (z : ℂ) :
    heatOp (fun q => v (q.1 + ε, q.2)) (s, z) = heatOp v (s + ε, z) := by
  unfold heatOp
  rw [show deriv (fun r => v (r + ε, z)) s = deriv (fun r => v (r, z)) (s + ε) from
    deriv_comp_add_const (fun r => v (r, z)) ε s]

/-- If `v` solves the backward heat equation in `D`, its mean at the exit time, cut at `T`, is `v (0, x)`. -/
theorem dynkin_time_exit {B : ℝ≥0 → Ω → ℂ} (hB : IsPlanarBrownian 𝓕 B P) {x : ℂ} (hx : ∀ ω, B 0 ω = x)
    {D : Set ℂ} (hD : IsOpen D) (hxD : x ∈ D) (T : ℝ≥0) {v : ℝ × ℂ → ℝ} {M : ℝ} {n : ℕ}
    (hcont : ContinuousOn v (Icc 0 (T : ℝ) ×ˢ closure D))
    (hgrow : ∀ s ∈ Icc 0 (T : ℝ), ∀ z ∈ closure D, |v (s, z)| ≤ M * (1 + ‖z‖) ^ n)
    (hsmooth : ContDiffOn ℝ 3 v (Ioo 0 (T : ℝ) ×ˢ D))
    (hheat : ∀ s ∈ Ioo 0 (T : ℝ), ∀ z ∈ D, heatOp v (s, z) = 0) :
    let S : Ω → ℝ≥0 := fun ω => (min (exitTime D (B · ω)) (T : ℝ≥0∞)).toNNReal
    Integrable (fun ω => v ((S ω : ℝ), B (S ω) ω)) P ∧ ∫ ω, v ((S ω : ℝ), B (S ω) ω) ∂P = v (0, x) := by
  intro S
  have := hB.isProbabilityMeasure
  rcases eq_or_ne T 0 with hT | hT
  · have hS : ∀ ω, S ω = 0 := fun ω => le_antisymm (hT ▸ toNNReal_min_le _ _) bot_le
    have e : (fun ω => v ((S ω : ℝ), B (S ω) ω)) = fun _ => v (0, x) := by
      funext ω; rw [hS ω, hx ω]; rfl
    rw [e]
    exact ⟨integrable_const _, by simp⟩
  have hTpos : 0 < (T : ℝ) := by exact_mod_cast pos_iff_ne_zero.2 hT
  -- exhaustion of `D`
  set V : ℕ → Set ℂ := fun k => Metric.ball 0 (k + 1) ∩ {z | ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ < Metric.infEDist z Dᶜ}
    with hV
  have hVo : ∀ k, IsOpen (V k) := fun k =>
    Metric.isOpen_ball.inter (isOpen_lt continuous_const Metric.continuous_infEDist)
  have hVb : ∀ k, Bornology.IsBounded (V k) := fun k => Metric.isBounded_ball.subset inter_subset_left
  have hVD : ∀ k, closure (V k) ⊆ D := by
    intro k z hz
    have h1 : closure (V k) ⊆ {z | ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ Metric.infEDist z Dᶜ} :=
      closure_minimal (fun y (hy : y ∈ V k) => le_of_lt (show ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ < Metric.infEDist y Dᶜ from hy.2))
        (isClosed_le continuous_const Metric.continuous_infEDist)
    by_contra hzD
    have h2 : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ Metric.infEDist z Dᶜ := h1 hz
    rw [Metric.infEDist_zero_of_mem (show z ∈ Dᶜ from hzD), nonpos_iff_eq_zero, ENNReal.inv_eq_zero] at h2
    exact ENNReal.natCast_ne_top _ h2
  have hVsub : ∀ k, V k ⊆ D := fun k => subset_closure.trans (hVD k)
  have hexh : ∀ K : Set ℂ, IsCompact K → K ⊆ D → ∀ᶠ k in atTop, K ⊆ V k := by
    intro K hK hKD
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact Eventually.of_forall fun _ => empty_subset _
    obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne
      (Metric.continuous_infEDist (s := Dᶜ)).continuousOn
    have hpos : Metric.infEDist y Dᶜ ≠ 0 := fun h => by
      have := (Metric.mem_iff_infEDist_zero_of_closed hD.isClosed_compl).2 h
      exact this (hKD hy)
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
    obtain ⟨N1, hN1⟩ := ENNReal.exists_inv_nat_lt hpos
    obtain ⟨N2, hN2⟩ := exists_nat_ge R
    refine eventually_atTop.2 ⟨max N1 N2, fun k hk z hz => ⟨?_, ?_⟩⟩
    · refine Metric.ball_subset_ball ?_ (hR hz)
      have : (N2 : ℝ) ≤ k := by exact_mod_cast (le_max_right _ _).trans hk
      linarith
    · refine lt_of_lt_of_le (lt_of_le_of_lt ?_ hN1) (hmin hz)
      exact ENNReal.inv_le_inv.2 (by exact_mod_cast ((le_max_left _ _).trans hk).trans (Nat.le_succ k))
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 (hexh {x} isCompact_singleton (singleton_subset_iff.2 hxD))
  set W : ℕ → Set ℂ := fun j => V (j + k0) with hW
  have hxW : ∀ j, x ∈ W j := fun j => hk0 _ (Nat.le_add_left _ _) (mem_singleton x)
  set ε : ℕ → ℝ := fun j => (T : ℝ) / (j + 3) with hε
  have hε0 : ∀ j, 0 < ε j := fun j => div_pos hTpos (by positivity)
  have h2ε : ∀ j, 2 * ε j ≤ T := fun j => by
    have h3 : (2 : ℝ) / (j + 3) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      linarith
    have : 2 * ε j = 2 / (j + 3) * T := by simp only [hε]; ring
    rw [this]
    exact mul_le_of_le_one_left hTpos.le h3
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    refine Tendsto.div_atTop tendsto_const_nhds ?_
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  set T' : ℕ → ℝ≥0 := fun j => (T - 2 * ε j : ℝ).toNNReal with hT'
  have hT'c : ∀ j, (T' j : ℝ) = T - 2 * ε j := fun j =>
    Real.coe_toNNReal _ (by linarith [h2ε j])
  set Sj : ℕ → Ω → ℝ≥0 := fun j ω => (min (exitTime (W j) (B · ω)) (T' j : ℝ≥0∞)).toNNReal with hSj
  set q : ℕ → Ω → ℝ × ℂ := fun j ω => ((Sj j ω : ℝ) + ε j, B (Sj j ω) ω) with hq
  have hSjT : ∀ j ω, (Sj j ω : ℝ) ≤ T - 2 * ε j := fun j ω => by
    rw [← hT'c j]
    exact NNReal.coe_le_coe.2 (toNNReal_min_le _ _)
  have hBW : ∀ j ω, ∀ r : ℝ≥0, r ≤ Sj j ω → B r ω ∈ closure (W j) := fun j ω r hr => by
    refine mem_closure_of_le_exitTime (hVo _) (hB.continuous ω) (by rw [hx ω]; exact hxW j) ?_
    exact (ENNReal.coe_le_coe.2 hr).trans ((ENNReal.coe_toNNReal_le_self).trans (min_le_left _ _))
  have hqmem : ∀ j ω, q j ω ∈ Icc 0 (T : ℝ) ×ˢ closure D := fun j ω => by
    refine ⟨⟨add_nonneg (Sj j ω).coe_nonneg (hε0 j).le, ?_⟩,
      subset_closure (hVD _ (hBW j ω _ le_rfl))⟩
    have := hSjT j ω
    have := hε0 j
    change (Sj j ω : ℝ) + ε j ≤ T
    linarith
  have hmean : ∀ j, ∫ ω, v (q j ω) ∂P = v (ε j, x) := by
    intro j
    have hsm : ContDiffOn ℝ 3 (fun p : ℝ × ℂ => v (p.1 + ε j, p.2)) (Ioo (-ε j) (T' j + ε j) ×ˢ D) := by
      refine hsmooth.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn ?_
      rintro ⟨s, z⟩ ⟨hs, hz⟩
      refine ⟨⟨?_, ?_⟩, hz⟩
      · change 0 < s + ε j
        linarith [hs.1]
      · have := hs.2
        rw [hT'c] at this
        change s + ε j < T
        linarith
    have key := dynkin_time hB hx (hVo (j + k0)) (hVb _) (hxW j) hD (hVD _) (T := T' j) (hε0 j) hsm
    simp only at key
    have h0 : ∀ ω, (∫ r in (0 : ℝ)..(Sj j ω : ℝ),
        heatOp (fun p : ℝ × ℂ => v (p.1 + ε j, p.2)) (r, B r.toNNReal ω)) = 0 := fun ω => by
      refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun r hr => ?_).trans
        intervalIntegral.integral_zero
      rw [uIcc_of_le (Sj j ω).coe_nonneg] at hr
      rw [heatOp_shift]
      refine hheat _ ⟨?_, ?_⟩ _ (hVD _ (hBW j ω _ (Real.toNNReal_le_iff_le_coe.2 hr.2)))
      · have := hr.1
        have := hε0 j
        linarith
      · have := hr.2.trans (hSjT j ω)
        have := hε0 j
        linarith
    change ∫ ω, v (q j ω) ∂P = v (0 + ε j, x)
      + ∫ ω, (∫ r in (0 : ℝ)..(Sj j ω : ℝ),
          heatOp (fun p : ℝ × ℂ => v (p.1 + ε j, p.2)) (r, B r.toNNReal ω)) ∂P at key
    simpa only [h0, integral_zero, add_zero, zero_add] using key
  -- the limit
  have hSlim : ∀ ω, Tendsto (fun j => Sj j ω) atTop (𝓝 (S ω)) := by
    intro ω
    have hex : Tendsto (fun j => exitTime (W j) (B · ω)) atTop (𝓝 (exitTime D (B · ω))) := by
      refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun j =>
        lt_of_le_of_lt (exitTime_mono (hVsub _)) ha⟩
      obtain ⟨b, hab, hb⟩ := exists_between ha
      have hbt : b ≠ ⊤ := ne_top_of_lt hb
      set t : ℝ≥0 := b.toNNReal with ht
      have htb : (t : ℝ≥0∞) = b := ENNReal.coe_toNNReal hbt
      have hKD : (fun r => B r ω) '' Icc 0 t ⊆ D := by
        rintro _ ⟨r, hr, rfl⟩
        refine mem_of_lt_exitTime (γ := (B · ω)) (lt_of_le_of_lt ?_ hb)
        rw [← htb]
        exact ENNReal.coe_le_coe.2 hr.2
      have := hexh _ (isCompact_Icc.image (hB.continuous ω)) hKD
      filter_upwards [(tendsto_add_atTop_nat k0).eventually this] with j hj
      refine hab.trans_le (htb ▸ ?_)
      by_contra hlt
      rw [not_le] at hlt
      have hne : exitTime (W j) (B · ω) ≠ ⊤ := ne_top_of_lt hlt
      have hout := exitPoint_not_mem (D := W j) (hVo _) (hB.continuous ω) hne
      refine hout (hj ⟨_, ⟨bot_le, ?_⟩, rfl⟩)
      have := (ENNReal.toNNReal_le_toNNReal hne ENNReal.coe_ne_top).2 hlt.le
      simpa using this
    have hTlim : Tendsto (fun j => (T' j : ℝ≥0∞)) atTop (𝓝 (T : ℝ≥0∞)) := by
      refine ENNReal.tendsto_coe.2 (NNReal.tendsto_coe.1 ?_)
      simp only [hT'c]
      simpa using (hεlim.const_mul 2).const_sub (T : ℝ)
    have hfin : min (exitTime D (B · ω)) (T : ℝ≥0∞) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
    exact (ENNReal.tendsto_toNNReal hfin).comp (hex.min hTlim)
  have hmemS : ∀ ω, ((S ω : ℝ), B (S ω) ω) ∈ Icc 0 (T : ℝ) ×ˢ closure D := fun ω => by
    refine ⟨⟨(S ω).coe_nonneg, NNReal.coe_le_coe.2 (toNNReal_min_le _ _)⟩, ?_⟩
    refine mem_closure_of_le_exitTime hD (hB.continuous ω) (by rw [hx ω]; exact hxD) ?_
    exact (ENNReal.coe_toNNReal_le_self).trans (min_le_left _ _)
  have hqlim : ∀ ω, Tendsto (fun j => v (q j ω)) atTop (𝓝 (v ((S ω : ℝ), B (S ω) ω))) := by
    intro ω
    refine (hcont _ (hmemS ω)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨?_, Eventually.of_forall fun j => hqmem j ω⟩)
    refine Tendsto.prodMk_nhds ?_ (((hB.continuous ω).tendsto _).comp (hSlim ω))
    simpa using (NNReal.tendsto_coe.2 (hSlim ω)).add hεlim
  have hqm : ∀ j, Measurable fun ω => v (q j ω) := by
    intro j
    have hτ : IsStoppingTime 𝓕 (fun ω => min (exitTime (W j) (B · ω)) (T' j : ℝ≥0∞)) :=
      (isStoppingTime_exitTime hB.measurable hB.continuous (hVo _)).min_const (T' j)
    have hSm : Measurable (Sj j) := by
      refine Measurable.ennreal_toNNReal ?_
      exact (measurable_exitTime (fun t => hB.measurable' t) hB.continuous (hVo _)).min measurable_const
    have hqmm : Measurable (q j) :=
      ((measurable_coe_nnreal_real.comp hSm).add_const _).prodMk (hB.measurable_comp_time hSm)
    have h1 : Measurable fun ω => (Icc 0 (T : ℝ) ×ˢ closure D).domRestrict v ⟨q j ω, hqmem j ω⟩ :=
      hcont.domRestrict.measurable.comp (hqmm.subtype_mk)
    exact h1
  have hsupi : ∀ ω, BddAbove (range fun s : Iic T => ‖B s ω‖) := fun ω => by
    have := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).bddAbove_image
      ((hB.continuous ω).norm.continuousOn)
    refine this.mono ?_
    rintro _ ⟨s, rfl⟩
    exact ⟨s, ⟨bot_le, s.2⟩, rfl⟩
  set bound : Ω → ℝ := fun ω => |M| * (2 ^ (n - 1) * (1 + (⨆ s : Iic T, ‖B s ω‖) ^ n)) with hbound
  have hbi : Integrable bound P :=
    (((integrable_const 1).add (integrable_sup_pow hB hx T n)).const_mul _).const_mul _
  have hdom : ∀ j ω, ‖v (q j ω)‖ ≤ bound ω := by
    intro j ω
    have hle : Sj j ω ≤ T := by
      refine NNReal.coe_le_coe.1 ((hSjT j ω).trans ?_)
      linarith [hε0 j]
    have h1 : ‖B (Sj j ω) ω‖ ≤ ⨆ s : Iic T, ‖B s ω‖ := le_ciSup (hsupi ω) ⟨Sj j ω, hle⟩
    have h2 := hgrow _ (hqmem j ω).1 _ (hqmem j ω).2
    rw [Real.norm_eq_abs]
    refine h2.trans ((mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity)).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg M)
    have h3 : (1 + ‖B (Sj j ω) ω‖) ^ n ≤ (1 + ⨆ s : Iic T, ‖B s ω‖) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith) n
    refine h3.trans ?_
    have := add_pow_le zero_le_one ((norm_nonneg _).trans h1) n
    rwa [one_pow] at this
  have hvm : AEStronglyMeasurable (fun ω => v ((S ω : ℝ), B (S ω) ω)) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hqm j).aestronglyMeasurable)
      (Eventually.of_forall hqlim)
  have hbdS : ∀ ω, ‖v ((S ω : ℝ), B (S ω) ω)‖ ≤ bound ω := fun ω =>
    le_of_tendsto' (hqlim ω).norm fun j => hdom j ω
  refine ⟨Integrable.mono' hbi hvm (Eventually.of_forall hbdS), ?_⟩
  have h1 : Tendsto (fun j => ∫ ω, v (q j ω) ∂P) atTop (𝓝 (∫ ω, v ((S ω : ℝ), B (S ω) ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence bound (fun j => (hqm j).aestronglyMeasurable) hbi
      (fun j => Eventually.of_forall (hdom j)) (Eventually.of_forall hqlim)
  have h2 : Tendsto (fun j => v (ε j, x)) atTop (𝓝 (v (0, x))) := by
    have h0 : ((0 : ℝ), x) ∈ Icc 0 (T : ℝ) ×ˢ closure D := ⟨⟨le_rfl, T.coe_nonneg⟩, subset_closure hxD⟩
    refine (hcont _ h0).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hεlim.prodMk_nhds tendsto_const_nhds, Eventually.of_forall fun j => ?_⟩)
    refine ⟨⟨(hε0 j).le, ?_⟩, subset_closure hxD⟩
    change ε j ≤ T
    linarith [h2ε j, hε0 j]
  simp only [hmean] at h1
  exact tendsto_nhds_unique h1 h2

/-- If `v` also vanishes on `∂D`, only the paths still inside at time `T` count. -/
theorem dynkin_time_killed {B : ℝ≥0 → Ω → ℂ} (hB : IsPlanarBrownian 𝓕 B P) {x : ℂ} (hx : ∀ ω, B 0 ω = x)
    {D : Set ℂ} (hD : IsOpen D) (hxD : x ∈ D) (T : ℝ≥0) {v : ℝ × ℂ → ℝ} {M : ℝ} {n : ℕ}
    (hcont : ContinuousOn v (Icc 0 (T : ℝ) ×ˢ closure D))
    (hgrow : ∀ s ∈ Icc 0 (T : ℝ), ∀ z ∈ closure D, |v (s, z)| ≤ M * (1 + ‖z‖) ^ n)
    (hsmooth : ContDiffOn ℝ 3 v (Ioo 0 (T : ℝ) ×ˢ D))
    (hheat : ∀ s ∈ Ioo 0 (T : ℝ), ∀ z ∈ D, heatOp v (s, z) = 0)
    (hzero : ∀ s ∈ Icc 0 (T : ℝ), ∀ z ∈ frontier D, v (s, z) = 0) :
    ∫ ω in {ω | (T : ℝ≥0∞) < exitTime D (B · ω)}, v ((T : ℝ), B T ω) ∂P = v (0, x) := by
  have key := (dynkin_time_exit hB hx hD hxD T hcont hgrow hsmooth hheat).2
  have hA : MeasurableSet {ω | (T : ℝ≥0∞) < exitTime D (B · ω)} :=
    measurableSet_lt measurable_const (measurable_exitTime (fun t => hB.measurable' t) hB.continuous hD)
  rw [← key, ← integral_indicator hA]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  by_cases h : (T : ℝ≥0∞) < exitTime D (B · ω)
  · rw [indicator_of_mem (show ω ∈ {ω | (T : ℝ≥0∞) < exitTime D (B · ω)} from h)]
    have e : (min (exitTime D (B · ω)) (T : ℝ≥0∞)).toNNReal = T := by
      rw [min_eq_right h.le, ENNReal.toNNReal_coe]
    simp only [e]
  · rw [indicator_of_notMem (show ω ∉ {ω | (T : ℝ≥0∞) < exitTime D (B · ω)} from h)]
    rw [not_lt] at h
    have hne : exitTime D (B · ω) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h
    have e : (min (exitTime D (B · ω)) (T : ℝ≥0∞)).toNNReal = (exitTime D (B · ω)).toNNReal := by
      rw [min_eq_left h]
    have hfr := exitPoint_mem_frontier (D := D) (γ := (B · ω)) hD (hB.continuous ω)
      (by rw [hx ω]; exact hxD) hne
    have hle : (exitTime D (B · ω)).toNNReal ≤ T := by
      have := (ENNReal.toNNReal_le_toNNReal hne ENNReal.coe_ne_top).2 h
      simpa using this
    simp only [e]
    exact (hzero _ ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 hle⟩ _ hfr).symm

end MoT.Pf.S02_Dynkin
