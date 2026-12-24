import IGBlueprint.Lib.N14_1FinTrcTrfRst
import IGBlueprint.Lib.N14_2Slit
import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N77_3FinSecond
import IGBlueprint.Lib.N79_1FstGen
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N80_4FinChn
import IGBlueprint.Lib.N9_3_OneLaunch
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.S03F1H
import MoT.S03F3K

/-!
# 24.N14 (a), part E: smooth averages near a semicircle

`exists_avg`: a pin `σ` which sits on `{|z| = r}` is the limit of smooth averages which live in thin rings about this semicircle and which converge also
on every function continuous there. `mean_harm`: so the average over a semicircle of an even harmonic function is its value at the centre.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24BRB

open MoT.S03F1 MoT.S03F3
open LQGMetric (bumpTest)
open QuantumZipper (foldH measurable_foldH)
open LQGMetric.CircleAvg (bumpTest_nonneg integral_bumpTest' bumpTest_eq_zero_of_le)

variable {σ : Measure ℂ} {r : ℝ}

/-- The ring of width `ε` about the circle of radius `r`. -/
def ring (r ε : ℝ) : Set ℂ := {z | |‖z‖ - r| ≤ ε}

theorem ring_closed (r ε : ℝ) : IsClosed (ring r ε) := isClosed_le (continuous_norm.sub continuous_const).abs continuous_const

theorem ring_compact (r ε : ℝ) : IsCompact (ring r ε) :=
  (isCompact_closedBall (0 : ℂ) (r + ε)).of_isClosed_subset (ring_closed r ε) fun z hz => by
    have h : |‖z‖ - r| ≤ ε := hz
    rw [mem_closedBall_zero_iff]; linarith [(abs_le.1 h).2]

/-- The vertical shift which moves the averages into the half-plane. -/
def vsh (n : ℕ) : ℂ := ((2 * (2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * Complex.I

theorem norm_vsh (n : ℕ) : ‖vsh n‖ = 2 * (2 : ℝ)⁻¹ ^ n := by
  unfold vsh
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem scale_zero : Tendsto (fun n : ℕ => 3 * (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).const_mul 3

theorem moll_ring (hn : ∀ᵐ w ∂σ, ‖w‖ = r) {n : ℕ} {z : ℂ} (hz : moll σ n (vsh n) z ≠ 0) : z ∈ ring r (3 * (2 : ℝ)⁻¹ ^ n) := by
  by_contra h
  refine hz (moll_off ?_)
  filter_upwards [hn] with w hw
  by_contra h1
  refine h (?_ : |‖z‖ - r| ≤ _)
  rw [← hw]
  refine (abs_norm_sub_norm_le z w).trans ?_
  have h2 : ‖z - w‖ ≤ ‖z - vsh n - w‖ + ‖vsh n‖ := by
    calc ‖z - w‖ = ‖(z - vsh n - w) + vsh n‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  rw [norm_vsh] at h2
  linarith [not_le.1 h1]

/-- The averages converge on functions which are continuous near the circle. -/
theorem moll_conv [IsProbabilityMeasure σ] (hn : ∀ᵐ w ∂σ, ‖w‖ = r) {ε : ℝ} (hε : 0 < ε) {f : ℂ → ℝ} (hf : ContinuousOn f (ring r ε)) :
    Tendsto (fun n => ∫ z, f z * moll σ n (vsh n) z) atTop (𝓝 (∫ w, f w ∂σ)) := by
  set g : ℂ → ℝ := (ring r ε).indicator f with hg
  have mA : MeasurableSet (ring r ε) := (ring_closed r ε).measurableSet
  have mg : Measurable g := by
    have := hf.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const mA
    rwa [show (ring r ε).piecewise f (fun _ => (0 : ℝ)) = g from Set.piecewise_eq_indicator] at this
  obtain ⟨M, hM⟩ := (ring_compact r ε).exists_bound_of_continuousOn hf
  have hgM : ∀ z, ‖g z‖ ≤ |M| := fun z => by
    by_cases h : z ∈ ring r ε
    · rw [hg, indicator_of_mem h]; exact (hM z h).trans (le_abs_self M)
    · rw [hg, indicator_of_notMem h, norm_zero]; exact abs_nonneg M
  have hu := (ring_compact r ε).uniformContinuousOn_of_continuous hf
  have e2 : ∫ w, f w ∂σ = ∫ w, g w ∂σ := integral_congr_ae (hn.mono fun w hw => by
    have : w ∈ ring r ε := by show |‖w‖ - r| ≤ ε; rw [hw, sub_self, abs_zero]; exact hε.le
    rw [hg, indicator_of_mem this])
  rw [e2, Metric.tendsto_atTop]
  intro d hd
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 hu (d / 2) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (scale_zero.eventually (gt_mem_nhds (lt_min hδ hε)))
  refine ⟨N, fun n hn' => ?_⟩
  have hs := hN n hn'
  have hs1 := hs.trans_le (min_le_left _ _)
  have hs2 := hs.trans_le (min_le_right _ _)
  have hηi : Integrable (eta n) := integrable_test (bumpTest n 0)
  have mη : Measurable (eta n) := (continuous_eta n).measurable
  have e1 : ∫ z, f z * moll σ n (vsh n) z = ∫ z, ∫ w, g z * eta n (z - vsh n - w) ∂σ := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show f z * moll σ n (vsh n) z = ∫ w, g z * eta n (z - vsh n - w) ∂σ
    rw [integral_const_mul]
    by_cases h : moll σ n (vsh n) z = 0
    · have h' : ∫ w, eta n (z - vsh n - w) ∂σ = 0 := h
      rw [h, h', mul_zero, mul_zero]
    · have h1 : z ∈ ring r ε := le_trans (moll_ring hn h) hs2.le
      rw [hg, indicator_of_mem h1]; rfl
  have mm : Measurable fun p : ℂ × ℂ => g p.1 * eta n (p.1 - vsh n - p.2) :=
    (mg.comp measurable_fst).mul (mη.comp ((measurable_fst.sub_const _).sub measurable_snd))
  have i0 : ∀ w, Integrable fun t => eta n (t - vsh n - w) := fun w => by
    simp only [sub_sub]; exact hηi.comp_sub_right (vsh n + w)
  have e0 : ∀ w, ∫ t, eta n (t - vsh n - w) = 1 := fun w => by
    simp only [sub_sub]
    rw [integral_sub_right_eq_self (fun z => eta n z) (vsh n + w), integral_bumpTest']
  have i1 : Integrable (fun p : ℂ × ℂ => g p.1 * eta n (p.1 - vsh n - p.2)) (volume.prod σ) := by
    have i2 : Integrable (fun p : ℂ × ℂ => eta n (p.1 - vsh n - p.2)) (volume.prod σ) := by
      have hm : Measurable fun p : ℂ × ℂ => eta n (p.1 - vsh n - p.2) := mη.comp ((measurable_fst.sub_const _).sub measurable_snd)
      rw [integrable_prod_iff' hm.aestronglyMeasurable]
      refine ⟨Eventually.of_forall i0, ?_⟩
      simp only [Real.norm_of_nonneg (bumpTest_nonneg n 0 _), e0]
      exact integrable_const _
    exact i2.bdd_mul (mg.comp measurable_fst).aestronglyMeasurable (Eventually.of_forall fun p => hgM p.1)
  have ig : Integrable g σ := Integrable.of_bound mg.aestronglyMeasurable |M| (Eventually.of_forall hgM)
  rw [e1, integral_integral_swap (f := fun z w => g z * eta n (z - vsh n - w)) i1, Real.dist_eq,
    ← integral_sub i1.integral_prod_right ig, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := d / 2) ?_).trans_lt (by simp only [measureReal_def, measure_univ, ENNReal.toReal_one]; linarith)
  filter_upwards [hn] with w hw
  have i3 : Integrable fun t => g t * eta n (t - vsh n - w) :=
    (i0 w).bdd_mul mg.aestronglyMeasurable (Eventually.of_forall hgM)
  have e3 : (∫ t, g t * eta n (t - vsh n - w)) - g w = ∫ t, (g t - g w) * eta n (t - vsh n - w) := by
    simp only [sub_mul]
    rw [integral_sub i3 ((i0 w).const_mul _), integral_const_mul, e0, mul_one]
  rw [e3]
  have hwA : w ∈ ring r ε := by show |‖w‖ - r| ≤ ε; rw [hw, sub_self, abs_zero]; exact hε.le
  refine (norm_integral_le_of_norm_le ((i0 w).const_mul (d / 2)) (Eventually.of_forall fun t => ?_)).trans
    (by rw [integral_const_mul, e0, mul_one])
  by_cases ht : (2 : ℝ)⁻¹ ^ n ≤ ‖t - vsh n - w‖
  · rw [eta_off ht]; simp
  · have h1 : ‖t - w‖ < 3 * (2 : ℝ)⁻¹ ^ n := by
      calc ‖t - w‖ = ‖(t - vsh n - w) + vsh n‖ := by congr 1; ring
        _ ≤ ‖t - vsh n - w‖ + ‖vsh n‖ := norm_add_le _ _
        _ < _ := by rw [norm_vsh]; linarith [not_le.1 ht]
    have htA : t ∈ ring r ε := by
      show |‖t‖ - r| ≤ ε
      rw [← hw]; exact (abs_norm_sub_norm_le t w).trans (h1.le.trans hs2.le)
    rw [norm_mul, Real.norm_of_nonneg (bumpTest_nonneg n 0 _), hg, indicator_of_mem htA, indicator_of_mem hwA]
    refine mul_le_mul_of_nonneg_right ?_ (bumpTest_nonneg n 0 _)
    rw [← dist_eq_norm]; exact (hu t htA w hwA ((dist_eq_norm _ _).trans_lt (h1.trans hs1))).le

/-- **Smooth averages in thin rings.** -/
theorem exists_avg (hσ : IsPin hWin σ) (hn : ∀ᵐ w ∂σ, ‖w‖ = r) : ∃ ρ : ℕ → HTest, Averages kerH σ ρ ∧
    (∀ n, tsupport (ρ n) ⊆ ring r (3 * (2 : ℝ)⁻¹ ^ n)) ∧
    ∀ (ε : ℝ) (f : ℂ → ℝ), 0 < ε → ContinuousOn f (ring r ε) → Tendsto (fun n => ∫ z, f z * ρ n z) atTop (𝓝 (∫ w, f w ∂σ)) := by
  have := hσ.prob
  have hs : ∀ n : ℕ, 0 < (2 : ℝ)⁻¹ ^ n := fun n => by positivity
  have hsupp : ∀ n z, moll σ n (vsh n) z ≠ 0 → z ∈ {z : ℂ | (2 : ℝ)⁻¹ ^ n ≤ z.im} ∩ ring r (3 * (2 : ℝ)⁻¹ ^ n) := by
    refine fun n z hz => ⟨?_, moll_ring hn hz⟩
    by_contra h
    refine hz (moll_off ?_)
    filter_upwards [hσ.mem] with w hw
    have hw' : 0 ≤ w.im := by
      have hcl : IsClosed {w : ℂ | 0 ≤ w.im} := isClosed_le continuous_const Complex.continuous_im
      exact closure_minimal (s := points hWin) (fun x (hx : (0 : ℝ) < Complex.im x) => hx.le) hcl hw
    have hz' : z.im < (2 : ℝ)⁻¹ ^ n := not_le.1 h
    have h1 := (neg_le_abs _).trans (Complex.abs_im_le_norm (z - vsh n - w))
    unfold vsh at h1 ⊢
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re] at h1
    linarith
  have hcl : ∀ n : ℕ, IsClosed {z : ℂ | (2 : ℝ)⁻¹ ^ n ≤ z.im} := fun n => isClosed_le continuous_const Complex.continuous_im
  have hts : ∀ n, tsupport (moll σ n (vsh n)) ⊆ {z : ℂ | (2 : ℝ)⁻¹ ^ n ≤ z.im} ∩ ring r (3 * (2 : ℝ)⁻¹ ^ n) := fun n =>
    closure_minimal (fun z hz => hsupp n z hz) ((hcl n).inter (ring_closed _ _))
  let ρ : ℕ → HTest := fun n => ⟨moll σ n (vsh n), contDiff_moll n (vsh n),
    HasCompactSupport.of_support_subset_isCompact ((ring_compact r (3 * (2 : ℝ)⁻¹ ^ n)).inter_left (hcl n)) fun z hz => hsupp n z hz,
    (hts n).trans (inter_subset_left.trans fun z hz => (hs n).trans_le hz)⟩
  have hl := moll_lim (hn.mono fun w hw => hw.le) hσ.cont (v := vsh) fun n => (norm_vsh n).le
  refine ⟨ρ, ⟨fun n z => moll_nonneg _ _ _, fun n => mass_moll n (vsh n), ⟨r + 3, fun n z hz => ?_⟩, fun R => ?_⟩,
    fun n => (hts n).trans inter_subset_right, fun ε f hε hf => moll_conv hn hε hf⟩
  · by_contra h
    have h1 : |‖z‖ - r| ≤ 3 * (2 : ℝ)⁻¹ ^ n := (hsupp n z h).2
    linarith [(abs_le.1 h1).2, scale_le n]
  · have e : ∀ n, potT kerH (ρ n) = fun z => potT kerC (ρ n) z + potT kerC (ρ n) (star z) := by
      intro n; funext z
      unfold potT
      rw [← integral_add (integrable_one z (ρ n)) (integrable_one _ (ρ n))]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [kerH_eq, kerC_star]; ring
    have e' : pot kerH σ = fun z => pot kerC σ z + pot kerC σ (star z) := funext (pot_kerH hσ.int)
    have h1 := hl R
    have h2 : TendstoUniformlyOn (fun n z => potT kerC (moll σ n (vsh n)) (star z)) (fun z => pot kerC σ (star z)) atTop (closedBall 0 R) :=
      (h1.comp star).mono fun z hz => by simpa using hz
    simp only [e, e']
    exact h1.add h2

/-- **The mean value** of an even harmonic function over a semicircle about `0`. -/
theorem mean_harm {g : ℂ → ℝ} (hg : InnerProductSpace.HarmonicOnNhd g (ball 0 1)) (he : ∀ z, g (star z) = g z) {x : ℝ} (hx : x < 0) :
    ∫ w, g w ∂semiAt x = g 0 := by
  have hr : 0 < Real.exp x := Real.exp_pos x
  have hr1 : Real.exp x < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 hx
  have hb : closedBall (0 : ℂ) (Real.exp x) ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hc : ContinuousOn g (closedBall 0 (Real.exp x)) := fun z hz => (hg z (hb hz)).1.continuousAt.continuousWithinAt
  set k : ℂ → ℝ := (closedBall (0 : ℂ) (Real.exp x)).indicator g with hk
  have mk : Measurable k := by
    have := hc.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const isClosed_closedBall.measurableSet
    rwa [show (closedBall (0 : ℂ) (Real.exp x)).piecewise g (fun _ => (0 : ℝ)) = k from Set.piecewise_eq_indicator] at this
  have hks : ∀ z, k (star z) = k z := fun z => by
    by_cases h : z ∈ closedBall (0 : ℂ) (Real.exp x)
    · have h' : star z ∈ closedBall (0 : ℂ) (Real.exp x) := by rw [mem_closedBall_zero_iff] at h ⊢; rwa [norm_star]
      rw [hk, indicator_of_mem h, indicator_of_mem h', he]
    · have h' : star z ∉ closedBall (0 : ℂ) (Real.exp x) := by rw [mem_closedBall_zero_iff] at h ⊢; rwa [norm_star]
      rw [hk, indicator_of_notMem h, indicator_of_notMem h']
  have hkf : ∀ w, k (foldH w) = k w := fun w => by rcases foldH_cases w with h | h <;> rw [h]; exact hks w
  have e1 : ∫ w, g w ∂semiAt x = ∫ w, k w ∂semiAt x := integral_congr_ae ((norm_semiAt x).mono fun w hw => by
    have : w ∈ closedBall (0 : ℂ) (Real.exp x) := by rw [mem_closedBall_zero_iff, hw]
    rw [hk, indicator_of_mem this])
  have e2 : ∫ w, k w ∂semiAt x = ∫ w, k w ∂QuantumZipper.circleUnif 0 (Real.exp x) := by
    unfold semiAt QuantumZipper.foldedCircle
    rw [integral_map measurable_foldH.aemeasurable mk.aestronglyMeasurable]
    simp only [hkf]
  rw [e1, e2, QuantumZipper.CoordReg.integral_circleUnif_eq_circleAverage mk]
  have e3 : Real.circleAverage k 0 (Real.exp x) = Real.circleAverage g 0 (Real.exp x) :=
    Real.circleAverage_congr_sphere fun z hz => by
      rw [hk, indicator_of_mem]
      rw [abs_of_pos hr] at hz
      exact sphere_subset_closedBall hz
  rw [e3]
  refine InnerProductSpace.HarmonicOnNhd.circleAverage_eq ?_
  rw [abs_of_pos hr]
  exact hg.mono hb

end MoT.S24BRB
