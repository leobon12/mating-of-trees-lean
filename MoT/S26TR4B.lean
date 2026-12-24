import MoT.Sk26Exp

/-!
# 26.Tr4, part B: the charts depend continuously on the root, up to `∞` (prefix S26TR4)

The map `w ↦ a rootAt x w + t`, with the value `∞` at the root, is jointly continuous in `(a, t, x, w)` with values in the sphere. So test
functions composed with it converge uniformly on the closed disk. The value at the root itself does not matter: the approximating measures
have asymptotically no mass there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace MoT.S26TR4

open MoT.Pf.S24_N10 (chart)
open MoT.Sk26 (rootAt)

/-- The chart with parameters `p = (a, t, x)`, with the value `∞` at the root `x`. -/
def ext (p : ℝ × ℝ × ℂ) (w : ℂ) : OnePoint ℂ :=
  open Classical in if w = p.2.2 then OnePoint.infty else ((chart p.1 p.2.1 (rootAt p.2.2 w) : ℂ) : OnePoint ℂ)

theorem ext_of_ne {p : ℝ × ℝ × ℂ} {w : ℂ} (h : w ≠ p.2.2) : ext p w = ((chart p.1 p.2.1 (rootAt p.2.2 w) : ℂ) : OnePoint ℂ) := by
  unfold ext; simp [h]

theorem continuousAt_ext {p : ℝ × ℝ × ℂ} {w : ℂ} (ha : 0 < p.1) (hx : p.2.2 ≠ 0) :
    ContinuousAt (fun q : (ℝ × ℝ × ℂ) × ℂ => ext q.1 q.2) (p, w) := by
  by_cases hw : w = p.2.2
  · -- at the root the numerator stays away from zero and the denominator tends to zero
    subst hw
    have hv : ext p p.2.2 = OnePoint.infty := by unfold ext; simp
    unfold ContinuousAt
    simp only [hv]
    refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.2 fun K hK => ?_
    obtain ⟨R, hR⟩ := hK.2.isBounded.exists_norm_le
    let N : (ℝ × ℝ × ℂ) × ℂ → ℂ := fun q => q.1.1 * (Complex.I * (q.1.2.2 + q.2)) + q.1.2.1 * (q.1.2.2 - q.2)
    have hN : Continuous N := by fun_prop
    have hN0 : N (p, p.2.2) ≠ 0 := by
      have h2 : N (p, p.2.2) = 2 * p.1 * Complex.I * p.2.2 := by simp only [N]; ring
      rw [h2]
      have : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
      simp [this, hx, Complex.I_ne_zero]
    have hlt : ∀ᶠ q in 𝓝 (p, p.2.2), R * ‖q.1.2.2 - q.2‖ < ‖N q‖ := by
      refine ContinuousAt.eventually_lt (by fun_prop) hN.norm.continuousAt ?_
      simpa using hN0
    filter_upwards [hlt] with q hq
    by_cases hq2 : q.2 = q.1.2.2
    · right; show ext q.1 q.2 = _; unfold ext; simp [hq2]
    · left
      refine ⟨chart q.1.1 q.1.2.1 (rootAt q.1.2.2 q.2), fun hmem => ?_, (ext_of_ne hq2).symm⟩
      have hd : q.1.2.2 - q.2 ≠ 0 := sub_ne_zero.2 (Ne.symm hq2)
      have e : chart q.1.1 q.1.2.1 (rootAt q.1.2.2 q.2) = N q / (q.1.2.2 - q.2) := by
        simp only [N, chart, rootAt]; field_simp
      have h1 := hR _ hmem
      rw [e, norm_div, div_le_iff₀ (norm_pos_iff.2 hd)] at h1
      exact h1.not_gt hq
  · have hd : p.2.2 - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
    have hne : ∀ᶠ q : (ℝ × ℝ × ℂ) × ℂ in 𝓝 (p, w), q.2 ≠ q.1.2.2 :=
      (isOpen_ne_fun (f := fun q : (ℝ × ℝ × ℂ) × ℂ => q.2) (g := fun q => q.1.2.2) (by fun_prop) (by fun_prop)).mem_nhds hw
    have hc : ContinuousAt (fun q : (ℝ × ℝ × ℂ) × ℂ => ((chart q.1.1 q.1.2.1 (rootAt q.1.2.2 q.2) : ℂ) : OnePoint ℂ)) (p, w) := by
      refine OnePoint.continuous_coe.continuousAt.comp ?_
      unfold chart rootAt
      refine ContinuousAt.add (ContinuousAt.mul (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop) hd)) (by fun_prop)
    exact hc.congr (hne.mono fun q hq => (ext_of_ne hq).symm)

theorem continuous_ext {p : ℝ × ℝ × ℂ} (ha : 0 < p.1) (hx : p.2.2 ≠ 0) : Continuous (ext p) :=
  continuous_iff_continuousAt.2 fun w =>
    (continuousAt_ext (w := w) ha hx).comp (f := fun w : ℂ => (p, w)) (by fun_prop)

variable {ν : Measure ℂ} {νn : ℕ → Measure ℂ}

/-- Integrals of the extended charts converge. -/
theorem tendsto_ext (hfin : ∀ n, IsFiniteMeasure (νn n)) (hcar : ∀ n, νn n (closedBall 0 1)ᶜ = 0)
    (h : ∀ g : C(ℂ, ℝ), Tendsto (fun n => ∫ z, g z ∂νn n) atTop (𝓝 (∫ z, g z ∂ν))) {p : ℝ × ℝ × ℂ} {pn : ℕ → ℝ × ℝ × ℂ}
    (hp : Tendsto pn atTop (𝓝 p)) (ha : 0 < p.1) (hx : p.2.2 ≠ 0) (f : C(OnePoint ℂ, ℝ)) :
    Tendsto (fun n => ∫ w, f (ext (pn n) w) ∂νn n) atTop (𝓝 (∫ w, f (ext p w) ∂ν)) := by
  have hlim := h ⟨fun w => f (ext p w), f.continuous.comp (continuous_ext ha hx)⟩
  change Tendsto (fun n => ∫ w, f (ext p w) ∂νn n) atTop _ at hlim
  have hmass : Tendsto (fun n => (νn n).real univ) atTop (𝓝 (ν.real univ)) := by
    simpa using h (ContinuousMap.const _ 1)
  let U : Set (ℝ × ℝ × ℂ) := {q | 0 < q.1 ∧ q.2.2 ≠ 0}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_fst).inter (isOpen_ne_fun (by fun_prop) continuous_const)
  have hunif : TendstoUniformly (fun (q : ℝ × ℝ × ℂ) (w : closedBall (0 : ℂ) 1) => f (ext q w)) (fun w => f (ext p w)) (𝓝 p) := by
    refine ContinuousOn.tendstoUniformly (U := U) (hU.mem_nhds ⟨ha, hx⟩) fun q hq => ContinuousAt.continuousWithinAt ?_
    refine f.continuous.continuousAt.comp ?_
    exact (continuousAt_ext (w := (q.2 : ℂ)) hq.1.1 hq.1.2).comp
      (f := fun q : (ℝ × ℝ × ℂ) × closedBall (0 : ℂ) 1 => (q.1, (q.2 : ℂ))) (by fun_prop)
  have hdiff : Tendsto (fun n => ∫ w, f (ext (pn n) w) ∂νn n - ∫ w, f (ext p w) ∂νn n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set M := ν.real univ + 1 with hM
    have hMpos : 0 < M := by positivity
    have e1 := hp.eventually (Metric.tendstoUniformly_iff.1 hunif (ε / (2 * M)) (by positivity))
    have e2 := hmass.eventually (eventually_lt_nhds (show ν.real univ < M by linarith))
    have e3 := hp.eventually (hU.mem_nhds ⟨ha, hx⟩)
    filter_upwards [e1, e2, e3] with n h1 h2 h3
    have := hfin n
    have hi : ∀ q : ℝ × ℝ × ℂ, q ∈ U → Integrable (fun w => f (ext q w)) (νn n) := fun q hq =>
      Integrable.of_bound (f.continuous.comp (continuous_ext hq.1 hq.2)).aestronglyMeasurable ‖f‖
        (ae_of_all _ fun w => f.norm_coe_le_norm _)
    rw [dist_zero_right, ← integral_sub (hi _ h3) (hi _ ⟨ha, hx⟩)]
    have hb : ∀ᵐ w ∂νn n, ‖f (ext (pn n) w) - f (ext p w)‖ ≤ ε / (2 * M) := by
      have hm : ∀ᵐ w ∂νn n, w ∈ closedBall (0 : ℂ) 1 := hcar n
      filter_upwards [hm] with w hw
      have := h1 ⟨w, hw⟩
      rw [dist_comm, dist_eq_norm] at this
      exact this.le
    refine (norm_integral_le_of_norm_le_const hb).trans_lt ?_
    calc ε / (2 * M) * (νn n).real univ ≤ ε / (2 * M) * M := by gcongr
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  simpa using hdiff.add hlim

/-- The approximating measures have asymptotically no mass at the moving root. -/
theorem tendsto_root [IsFiniteMeasure ν] (hfin : ∀ n, IsFiniteMeasure (νn n))
    (h : ∀ g : C(ℂ, ℝ), Tendsto (fun n => ∫ z, g z ∂νn n) atTop (𝓝 (∫ z, g z ∂ν))) {x : ℂ} {xn : ℕ → ℂ}
    (hx : Tendsto xn atTop (𝓝 x)) (h0 : ν {x} = 0) : Tendsto (fun n => (νn n).real {xn n}) atTop (𝓝 0) := by
  let g : ℕ → C(ℂ, ℝ) := fun k => ⟨fun z => max 0 (1 - k * dist z x), by fun_prop⟩
  have g0 : ∀ k z, 0 ≤ g k z := fun k z => le_max_left _ _
  have g1 : ∀ k z, ‖g k z‖ ≤ 1 := fun k z => by
    rw [Real.norm_of_nonneg (g0 k z)]
    refine max_le zero_le_one ?_
    have : 0 ≤ (k : ℝ) * dist z x := by positivity
    linarith
  have hg : Tendsto (fun k => ∫ z, g k z ∂ν) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := ν) (F := fun k z => g k z) (f := fun _ => (0 : ℝ)) (fun _ => 1)
      (fun k => (g k).continuous.aestronglyMeasurable) (integrable_const _) (fun k => ae_of_all _ (g1 k)) ?_
    · simpa using this
    · have hne : ∀ᵐ z ∂ν, z ≠ x := measure_eq_zero_iff_ae_notMem.1 h0
      filter_upwards [hne] with z hz
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / dist z x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop K] with k hk
      have hd : 0 < dist z x := dist_pos.2 hz
      have : 1 < (k : ℝ) * dist z x := by
        rw [div_lt_iff₀ hd] at hK
        exact hK.trans_le (by gcongr)
      exact (max_eq_left (by linarith)).symm
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := (hg.eventually (eventually_lt_nhds (show (0 : ℝ) < ε / 2 by positivity))).exists
  have e1 := (h (g k)).eventually (eventually_lt_nhds hk)
  have e2 : ∀ᶠ n in atTop, 1 / 2 < g k (xn n) := by
    refine (((g k).continuous.tendsto x).comp hx).eventually (eventually_gt_nhds ?_)
    show (1 : ℝ) / 2 < max 0 (1 - k * dist x x)
    norm_num
  filter_upwards [e1, e2] with n h1 h2
  have := hfin n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hi : Integrable (g k) (νn n) := Integrable.of_bound (g k).continuous.aestronglyMeasurable 1 (ae_of_all _ (g1 k))
  have h3 : (νn n).real {xn n} * g k (xn n) ≤ ∫ z, g k z ∂νn n := by
    have := setIntegral_le_integral (s := {xn n}) hi (ae_of_all _ (g0 k))
    rwa [integral_singleton, smul_eq_mul] at this
  nlinarith [measureReal_nonneg (μ := νn n) (s := {xn n})]

/-- **The charts themselves**, with their value at the root whatever it is. -/
theorem tendsto_chart [IsFiniteMeasure ν] (hfin : ∀ n, IsFiniteMeasure (νn n)) (hcar : ∀ n, νn n (closedBall 0 1)ᶜ = 0)
    (h : ∀ g : C(ℂ, ℝ), Tendsto (fun n => ∫ z, g z ∂νn n) atTop (𝓝 (∫ z, g z ∂ν))) {p : ℝ × ℝ × ℂ} {pn : ℕ → ℝ × ℝ × ℂ}
    (hp : Tendsto pn atTop (𝓝 p)) (ha : 0 < p.1) (hx : p.2.2 ≠ 0) (h0 : ν {p.2.2} = 0) (f : C(OnePoint ℂ, ℝ)) :
    Tendsto (fun n => ∫ w, f (chart (pn n).1 (pn n).2.1 (rootAt (pn n).2.2 w) : ℂ) ∂νn n) atTop
      (𝓝 (∫ w, f (chart p.1 p.2.1 (rootAt p.2.2 w) : ℂ) ∂ν)) := by
  have hmeas : ∀ q : ℝ × ℝ × ℂ, Measurable fun w => f (chart q.1 q.2.1 (rootAt q.2.2 w) : ℂ) := fun q =>
    (f.continuous.comp OnePoint.continuous_coe).measurable.comp (by unfold chart rootAt; fun_prop)
  have hlast : ∫ w, f (chart p.1 p.2.1 (rootAt p.2.2 w) : ℂ) ∂ν = ∫ w, f (ext p w) ∂ν := by
    have hne : ∀ᵐ z ∂ν, z ≠ p.2.2 := measure_eq_zero_iff_ae_notMem.1 h0
    exact integral_congr_ae (hne.mono fun w hw => by simp only [ext_of_ne hw])
  rw [hlast]
  have hr := tendsto_root hfin h ((continuous_snd.comp continuous_snd).tendsto p |>.comp hp) h0
  have hdiff : Tendsto (fun n => ∫ w, f (chart (pn n).1 (pn n).2.1 (rootAt (pn n).2.2 w) : ℂ) ∂νn n - ∫ w, f (ext (pn n) w) ∂νn n)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hr.const_mul (2 * ‖f‖))
    have e3 := hp.eventually (((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_ne_fun (f := fun q : ℝ × ℝ × ℂ => q.2.2) (by fun_prop) continuous_const)).mem_nhds
        (show p ∈ {q : ℝ × ℝ × ℂ | 0 < q.1} ∩ {q | q.2.2 ≠ 0} from ⟨ha, hx⟩))
    filter_upwards [e3] with n hn
    have := hfin n
    have hi : Integrable (fun w => f (ext (pn n) w)) (νn n) :=
      Integrable.of_bound (f.continuous.comp (continuous_ext hn.1 hn.2)).aestronglyMeasurable ‖f‖
        (ae_of_all _ fun w => f.norm_coe_le_norm _)
    rw [← integral_sub (Integrable.of_bound (hmeas _).aestronglyMeasurable ‖f‖ (ae_of_all _ fun w => f.norm_coe_le_norm _)) hi]
    have hms : MeasurableSet {(pn n).2.2} := measurableSet_singleton _
    refine (norm_integral_le_of_norm_le (g := indicator {(pn n).2.2} fun _ => 2 * ‖f‖) ((integrable_const _).indicator hms)
      (ae_of_all _ fun w => ?_)).trans_eq ?_
    · by_cases hw : w = (pn n).2.2
      · rw [indicator_of_mem (show w ∈ {(pn n).2.2} from hw)]
        refine (norm_sub_le _ _).trans ?_
        linarith [f.norm_coe_le_norm ((chart (pn n).1 (pn n).2.1 (rootAt (pn n).2.2 w) : ℂ) : OnePoint ℂ),
          f.norm_coe_le_norm (ext (pn n) w)]
      · rw [indicator_of_notMem (show w ∉ {(pn n).2.2} from hw), ext_of_ne hw, sub_self, norm_zero]
    · rw [integral_indicator_const _ hms, smul_eq_mul, mul_comm]
  simpa using hdiff.add (tendsto_ext hfin hcar h hp ha hx f)

end MoT.S26TR4
