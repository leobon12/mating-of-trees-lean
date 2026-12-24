import MoT.Pf.S17_N17Wa
import MoT.Pf.S17_N17Wf
import MoT.Pf.S17_N17Wg
import MoT.Anc_3_text
import IGBlueprint.Lib.N25_2FieldBasics
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Node 17.N17.W: a shift of the cone field by a test function

The law of the field of a cone of positive weight, shifted by test functions whose supports avoid `0` and the unit circle, tends
in total variation to the law of the field when the shift tends to `0`, and it is absolutely continuous to the law of the field
when the circle averages of the test function are nonpositive inside the unit circle. The test function splits into its circle
average, which shifts the radial process (a Wiener measure outside the unit circle, the norm of a three-dimensional Brownian
motion with drift inside), and its lateral part, which shifts the lateral Gaussian field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical Convolution

namespace MoT.Pf.S17_N17W

/-! ### The circle average of a test function -/

/-- The average of `f` over the circle through `z` with centre `0`. -/
def Gav (f : ℂ → ℝ) (z : ℂ) : ℝ := (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, f (z * Complex.exp (θ * Complex.I))

theorem cont_circ (z : ℂ) : Continuous fun θ : ℝ => z * Complex.exp (θ * Complex.I) :=
  continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))

theorem Gav_rot (f : ℂ → ℝ) (z : ℂ) : Gav f z = Gav f (‖z‖ : ℂ) := by
  unfold Gav
  congr 1
  set F : ℝ → ℝ := fun θ => f ((‖z‖ : ℂ) * Complex.exp (θ * Complex.I)) with hF
  have per : Function.Periodic F (2 * π) := by
    intro θ
    simp only [hF]
    congr 2
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    push_cast
    rw [Complex.exp_two_pi_mul_I, mul_one]
  have e : (fun θ : ℝ => f (z * Complex.exp (θ * Complex.I))) = fun θ => F (Complex.arg z + θ) := by
    funext θ
    simp only [hF]
    congr 1
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc, Complex.norm_mul_exp_arg_mul_I]
  rw [e, intervalIntegral.integral_comp_add_left, add_zero]
  have := per.intervalIntegral_add_eq (Complex.arg z) 0
  rwa [zero_add] at this

theorem Gav_circle (f : ℂ → ℝ) (r : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, f (circleMap 0 r θ) = 2 * π * Gav f (r : ℂ) := by
  unfold Gav circleMap
  rw [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  simp

theorem smooth_Gav {f : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gav f) := by
  have hpi := Real.pi_pos
  let χ : ContDiffBump (0 : ℝ) := ⟨2 * π + 1, 2 * π + 2, by positivity, by linarith⟩
  set F : ℂ → ℝ → ℝ := fun z y => χ y * f (z * Complex.exp (-(y : ℂ) * Complex.I)) with hF
  set ind : ℝ → ℝ := (Ioc 0 (2 * π)).indicator fun _ => (1 : ℝ) with hind
  have hloc : LocallyIntegrable ind volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator measurableSet_Ioc
  have hFs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry F) := by
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℂ × ℝ => χ q.2 := χ.contDiff.comp contDiff_snd
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℂ × ℝ => q.1 * Complex.exp (-(q.2 : ℂ) * Complex.I) :=
      contDiff_fst.mul (((Complex.ofRealCLM.contDiff.comp contDiff_snd).neg.mul contDiff_const).cexp)
    exact h1.mul (hf.comp h2)
  have H := contDiffOn_convolution_right_with_param (𝕜 := ℝ) (μ := volume) (f := ind) (g := F) (s := univ)
    (k := tsupport χ) (n := ⊤) (ContinuousLinearMap.mul ℝ ℝ) isOpen_univ χ.hasCompactSupport
    (fun p x _ hx => by simp only [hF, image_eq_zero_of_notMem_tsupport hx, zero_mul]) hloc hFs.contDiffOn
  rw [univ_prod_univ, contDiffOn_univ] at H
  have e : Gav f = fun z => (2 * π)⁻¹ * (ind ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] F z) 0 := by
    funext z
    unfold Gav
    congr 1
    rw [convolution_def, intervalIntegral.integral_of_le (by positivity), ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Ioc 0 (2 * π)
    · have h1 : χ (-t) = 1 := by
        refine χ.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, dist_zero_right, norm_neg, Real.norm_of_nonneg ht.1.le]
        show t ≤ 2 * π + 1
        linarith [ht.2]
      simp [hind, hF, ht, h1]
    · simp [hind, ht]
  rw [e]
  exact contDiff_const.mul (H.comp (contDiff_id.prodMk contDiff_const))

/-! ### Test functions which vanish near `0`, near the unit circle and near `∞` -/

/-- `f` is smooth and lives where `a ≤ |log |z|| ≤ M`. -/
structure Good (a M : ℝ) (f : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f
  supp : ∀ z, f z ≠ 0 → z ≠ 0 ∧ a ≤ |Real.log ‖z‖| ∧ |Real.log ‖z‖| ≤ M

variable {a M : ℝ} {f : ℂ → ℝ}

theorem Good.compact (H : Good a M f) : HasCompactSupport f := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (Real.exp M)) fun z hz => ?_
  by_contra h
  obtain ⟨h0, -, h2⟩ := H.supp z h
  refine hz (mem_closedBall_zero_iff.2 ?_)
  have h3 : Real.log ‖z‖ ≤ M := (le_abs_self _).trans h2
  exact (Real.log_le_iff_le_exp (norm_pos_iff.2 h0)).1 h3

/-- `f` as a test function on the plane. -/
def Good.test (H : Good a M f) : PlaneTest := ⟨f, H.smooth, H.compact, subset_univ _⟩

theorem Good.av (H : Good a M f) : Good a M (Gav f) := by
  refine ⟨smooth_Gav H.smooth, fun z hz => ?_⟩
  have : ∃ θ : ℝ, f (z * Complex.exp (θ * Complex.I)) ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (by unfold Gav; simp [h])
  obtain ⟨θ, hθ⟩ := this
  obtain ⟨h0, h1, h2⟩ := H.supp _ hθ
  have en : ‖z * Complex.exp (θ * Complex.I)‖ = ‖z‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [en] at h1 h2
  exact ⟨left_ne_zero_of_mul h0, h1, h2⟩

/-- The lateral part. -/
def lat (f : ℂ → ℝ) (z : ℂ) : ℝ := f z - Gav f z

theorem Good.lat (H : Good a M f) : Good a M (lat f) := by
  refine ⟨H.smooth.sub H.av.smooth, fun z hz => ?_⟩
  by_cases h : f z = 0
  · refine H.av.supp z fun h' => hz ?_
    unfold MoT.Pf.S17_N17W.lat
    rw [h, h', sub_zero]
  · exact H.supp z h

theorem circ_lat (H : Good a M f) (r : ℝ) (hr : 0 < r) : ∫ θ in (0 : ℝ)..2 * π, lat f (circleMap 0 r θ) = 0 := by
  have c : Continuous fun θ => circleMap 0 r θ := continuous_circleMap 0 r
  have e : ∀ θ, Gav f (circleMap 0 r θ) = Gav f (r : ℂ) := by
    intro θ
    rw [Gav_rot, norm_circleMap_zero, abs_of_pos hr]
  have i1 : IntervalIntegrable (fun θ => f (circleMap 0 r θ)) volume 0 (2 * π) :=
    (show Continuous fun θ => f (circleMap 0 r θ) from H.smooth.continuous.comp c).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => Gav f (circleMap 0 r θ)) volume 0 (2 * π) :=
    (show Continuous fun θ => Gav f (circleMap 0 r θ) from H.av.smooth.continuous.comp c).intervalIntegrable _ _
  unfold lat
  rw [intervalIntegral.integral_sub i1 i2, Gav_circle]
  simp only [e, intervalIntegral.integral_const, sub_zero, smul_eq_mul, sub_self]

/-! ### The radial part as a function of `log |z|`, cut into its two halves -/

/-- The circle average at radius `exp x`. -/
def gg (f : ℂ → ℝ) (x : ℝ) : ℝ := Gav f (Real.exp x : ℂ)

/-- The part of `gg` outside the unit circle. -/
def gpl (f : ℂ → ℝ) (x : ℝ) : ℝ := if 0 ≤ x then gg f x else 0

/-- The part of `gg` inside the unit circle, as a bump of the radial process. -/
def hne (f : ℂ → ℝ) (t : ℝ) : ℝ := if 0 ≤ t then -gg f (-t) else 0

theorem smooth_gg (H : Good a M f) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gg f) :=
  H.av.smooth.comp (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp)

theorem gg_supp (H : Good a M f) (x : ℝ) (h : gg f x ≠ 0) : a ≤ |x| ∧ |x| ≤ M := by
  obtain ⟨-, h1, h2⟩ := H.av.supp _ h
  rw [Complex.norm_of_nonneg (Real.exp_pos x).le, Real.log_exp] at h1 h2
  exact ⟨h1, h2⟩

theorem gg_low (H : Good a M f) {x : ℝ} (hx : |x| < a) : gg f x = 0 := by
  by_contra h
  exact absurd (gg_supp H x h).1 (not_le.2 hx)

theorem gg_high (H : Good a M f) {x : ℝ} (hx : M < |x|) : gg f x = 0 := by
  by_contra h
  exact absurd (gg_supp H x h).2 (not_le.2 hx)

theorem trunc_smooth {n : WithTop ℕ∞} {g : ℝ → ℝ} (hg : ContDiff ℝ n g) (ha : 0 < a) (h0 : ∀ x, |x| < a → g x = 0) :
    ContDiff ℝ n fun x => if 0 ≤ x then g x else 0 := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases lt_trichotomy x 0 with h | rfl | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [if_neg (not_le.2 hy)]
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) ha] with y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    rw [h0 y hy, ite_self]
  · refine hg.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [if_pos (le_of_lt hy)]

theorem smooth_gpl (H : Good a M f) (ha : 0 < a) : ContDiff ℝ 2 (gpl f) :=
  (trunc_smooth (smooth_gg H) ha fun _ hx => gg_low H hx).of_le (WithTop.coe_le_coe.2 le_top)

theorem gpl_zero (H : Good a M f) (ha : 0 < a) : gpl f 0 = 0 := by
  unfold gpl
  rw [if_pos le_rfl, gg_low H (by rwa [abs_zero])]

theorem gpl_flat (H : Good a M f) (hM : 0 < M) (t : ℝ) (ht : M + 1 ≤ t) : deriv (gpl f) t = 0 := by
  have : gpl f =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds (show M < t by linarith)] with s hs
    have hs' : M < s := hs
    unfold gpl
    rw [gg_high H (hs'.trans_le (le_abs_self _)), ite_self]
  rw [this.deriv_eq, deriv_const]

theorem bump_hne (H : Good a M f) (ha : 0 < a) (hM : 0 < M) :
    Bump (a / 2).toNNReal (M.toNNReal + 1) (hne f) := by
  have e1 : (((a / 2).toNNReal : ℝ≥0) : ℝ) = a / 2 := Real.coe_toNNReal _ (by positivity)
  have e2 : ((M.toNNReal + 1 : ℝ≥0) : ℝ) = M + 1 := by
    rw [NNReal.coe_add, Real.coe_toNNReal _ hM.le, NNReal.coe_one]
  refine ⟨?_, fun t ht => ?_, fun t ht => ?_⟩
  · have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun t => -gg f (-t) := ((smooth_gg H).comp contDiff_neg).neg
    refine (trunc_smooth hs ha fun x hx => ?_).of_le (WithTop.coe_le_coe.2 le_top)
    rw [gg_low H (by rwa [abs_neg]), neg_zero]
  · rw [e1] at ht
    unfold hne
    split
    case isTrue h => rw [gg_low H (by rw [abs_neg, abs_of_nonneg h]; linarith), neg_zero]
    case isFalse h => rfl
  · rw [e1, e2] at ht
    have h : 0 ≤ t := by linarith
    unfold hne
    rw [if_pos h, gg_high H (by rw [abs_neg, abs_of_nonneg h]; linarith), neg_zero]

/-! ### Total variation: the Wiener part -/

theorem wiener_tv (n : ℕ) (h : Fin n → ℝ → ℝ) (hsm : ∀ i, ContDiff ℝ 2 (h i)) (h0 : ∀ i, h i 0 = 0) (M : ℝ)
    (hM : 0 < M) (hflat : ∀ i t, M ≤ t → deriv (h i) t = 0)
    (p : (Fin n → ℝ) → HalfPath) (hp : ∀ u (t : ℝ≥0), p u t = ∑ i, u i * h i t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 (0 : Fin n → ℝ), ∀ S : Set HalfPath, MeasurableSet S →
      |(wiener.map (fun b => b + p u)).real S - wiener.real S| ≤ ε := by
  set hs : (Fin n → ℝ) → ℝ → ℝ := fun u t => ∑ i, u i * h i t with hhs
  have Hs : ∀ u, ContDiff ℝ 2 (hs u) := fun u => ContDiff.sum fun i _ => contDiff_const.mul (hsm i)
  have hd1 : ∀ i, Differentiable ℝ (h i) := fun i => (hsm i).differentiable (by norm_num)
  have hd2 : ∀ i, ContDiff ℝ 1 (deriv (h i)) := fun i =>
    ((contDiff_succ_iff_deriv (n := 1)).1 (by simpa [one_add_one_eq_two] using hsm i)).2.2
  have de : ∀ u, deriv (hs u) = fun s => ∑ i, u i * deriv (h i) s := by
    intro u
    funext x
    show deriv (fun t => ∑ i, u i * h i t) x = _
    rw [deriv_fun_sum fun i _ => (hd1 i x).const_mul _]
    exact Finset.sum_congr rfl fun i _ => deriv_const_mul _ (hd1 i x)
  have dd : ∀ u s, deriv (deriv (hs u)) s = ∑ i, u i * deriv (deriv (h i)) s := by
    intro u s
    rw [de u, deriv_fun_sum fun i _ => ((hd2 i).differentiable one_ne_zero s).const_mul _]
    exact Finset.sum_congr rfl fun i _ => deriv_const_mul _ ((hd2 i).differentiable one_ne_zero s)
  have hen : Continuous fun u => energy (hs u) M := by
    have e : (fun u => energy (hs u) M) = fun u => ∫ s in (0 : ℝ)..M,
        -(∑ i, u i * deriv (deriv (h i)) s) * ∑ i, u i * h i s := by
      funext u
      unfold energy
      simp only [dd]
      rfl
    rw [e]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    show Continuous fun q : (Fin n → ℝ) × ℝ =>
      -(∑ i, q.1 i * deriv (deriv (h i)) q.2) * ∑ i, q.1 i * h i q.2
    refine (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul
      (((hd2 i).continuous_deriv le_rfl).comp continuous_snd)).neg.mul
      (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul
        ((hsm i).continuous.comp continuous_snd))
  set δ : (Fin n → ℝ) → ℝ := fun u => Real.sqrt (Real.exp (energy (hs u) M) - 1) with hδ
  have hδ0 : Tendsto δ (𝓝 0) (𝓝 0) := by
    have hc : Continuous δ := ((Real.continuous_exp.comp hen).sub continuous_const).sqrt
    have h00 : δ 0 = 0 := by
      have : energy (hs 0) M = 0 := by
        unfold energy
        have : hs 0 = fun _ => 0 := by funext s; simp [hhs]
        rw [this]
        simp
      simp only [hδ, this, Real.exp_zero, sub_self, Real.sqrt_zero]
    exact h00 ▸ hc.tendsto 0
  filter_upwards [hδ0.eventually (ge_mem_nhds hε)] with u hu S hS
  have hpu : p u = gPath (hs u) (Hs u).continuous := by
    ext t
    exact hp u t
  rw [hpu]
  have hf : ∀ t, M ≤ t → deriv (hs u) t = 0 := by
    intro t ht
    rw [de u]
    exact Finset.sum_eq_zero fun i _ => by rw [hflat i t ht, mul_zero]
  exact (wiener_shift (hs u) M (Hs u) (by simp [hhs, h0]) hM hf S hS).2.trans hu

/-! ### Total variation and products -/

theorem tv_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (α α' : Measure X) (β β' : Measure Y)
    [IsProbabilityMeasure α] [IsProbabilityMeasure α'] [IsProbabilityMeasure β] [IsProbabilityMeasure β']
    (δ1 δ2 : ℝ) (h1 : ∀ S, MeasurableSet S → |α'.real S - α.real S| ≤ δ1)
    (h2 : ∀ S, MeasurableSet S → |β'.real S - β.real S| ≤ δ2) (S : Set (X × Y)) (hS : MeasurableSet S) :
    |(α'.prod β').real S - (α.prod β).real S| ≤ δ1 + δ2 := by
  have left : ∀ (m : Measure X) [IsProbabilityMeasure m] (n : Measure Y) [IsProbabilityMeasure n],
      (m.prod n).real S = ∫ y, m.real ((fun x => (x, y)) ⁻¹' S) ∂n ∧
        Integrable (fun y => m.real ((fun x => (x, y)) ⁻¹' S)) n := by
    intro m _ n _
    have mm : Measurable fun y => m ((fun x => (x, y)) ⁻¹' S) := measurable_measure_prodMk_right hS
    refine ⟨?_, ?_⟩
    · rw [measureReal_def, Measure.prod_apply_symm hS,
        ← integral_toReal mm.aemeasurable (Eventually.of_forall fun y => measure_lt_top _ _)]
      rfl
    · refine Integrable.of_bound mm.ennreal_toReal.aestronglyMeasurable 1 (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  have right : ∀ (m : Measure X) [IsProbabilityMeasure m] (n : Measure Y) [IsProbabilityMeasure n],
      (m.prod n).real S = ∫ x, n.real (Prod.mk x ⁻¹' S) ∂m ∧ Integrable (fun x => n.real (Prod.mk x ⁻¹' S)) m := by
    intro m _ n _
    have mm : Measurable fun x => n (Prod.mk x ⁻¹' S) := measurable_measure_prodMk_left hS
    refine ⟨?_, ?_⟩
    · rw [measureReal_def, Measure.prod_apply hS,
        ← integral_toReal mm.aemeasurable (Eventually.of_forall fun y => measure_lt_top _ _)]
      rfl
    · refine Integrable.of_bound mm.ennreal_toReal.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  have e1 : |(α'.prod β').real S - (α.prod β').real S| ≤ δ1 := by
    obtain ⟨a1, i1⟩ := left α' β'
    obtain ⟨a2, i2⟩ := left α β'
    rw [a1, a2, ← integral_sub i1 i2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := δ1) (Eventually.of_forall fun y => ?_)).trans_eq ?_
    · exact h1 _ (measurable_prodMk_right hS)
    · rw [probReal_univ, mul_one]
  have e2 : |(α.prod β').real S - (α.prod β).real S| ≤ δ2 := by
    obtain ⟨a1, i1⟩ := right α β'
    obtain ⟨a2, i2⟩ := right α β
    rw [a1, a2, ← integral_sub i1 i2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := δ2) (Eventually.of_forall fun x => ?_)).trans_eq ?_
    · exact h2 _ (measurable_prodMk_left hS)
    · rw [probReal_univ, mul_one]
  exact (abs_sub_le _ ((α.prod β').real S) _).trans (add_le_add e1 e2)

/-! ### Total variation: the lateral field -/

/-- The lateral Gaussian field of the cone. -/
abbrev G : Measure PlaneField := gaussField ⊤ MoT.latC

theorem d2_sum (n : ℕ) (u : Fin n → ℝ) (F : Fin n → ℂ → ℝ)
    (hF : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F i)) (v z : ℂ) :
    d2 (fun w => ∑ i, u i * F i w) v z = ∑ i, u i * d2 (F i) v z := by
  have le2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have d1 : ∀ i, Differentiable ℝ (F i) := fun i => ((hF i).of_le le2).differentiable (by norm_num)
  have e : (fun w => fderiv ℝ (fun w => ∑ i, u i * F i w) w v) = fun w => ∑ i, u i * fderiv ℝ (F i) w v := by
    funext w
    rw [fderiv_fun_sum fun i _ => (d1 i w).const_mul _]
    rw [ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [fderiv_const_mul (d1 i w)]; rfl
  have d3 : ∀ i, Differentiable ℝ fun w => fderiv ℝ (F i) w v := by
    intro i
    have : ContDiff ℝ 1 (fderiv ℝ (F i)) := ((hF i).of_le le2).fderiv_right (by norm_num)
    exact (this.differentiable one_ne_zero).clm_apply (differentiable_const v)
  unfold d2
  rw [e, fderiv_fun_sum fun i _ => (d3 i z).const_mul _, ContinuousLinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [fderiv_const_mul (d3 i z)]; rfl

theorem negLap_good (H : Good a M f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (negLap f) ∧ HasCompactSupport (negLap f) := by
  have key : ∀ v : ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (d2 f v) ∧ HasCompactSupport (d2 f v) := by
    intro v
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun w => fderiv ℝ f w v :=
      (H.smooth.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by exact le_rfl)).clm_apply contDiff_const
    refine ⟨?_, ?_⟩
    · exact (h1.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by exact le_rfl)).clm_apply contDiff_const
    · exact (H.compact.fderiv_apply ℝ v).fderiv_apply ℝ v
  refine ⟨?_, ?_⟩
  · exact ((key 1).1.add (key Complex.I).1).neg.div_const _
  · exact ((key 1).2.add (key Complex.I).2).neg.comp_left (g := fun x : ℝ => x / (2 * π)) (by simp)

theorem asTest_eq (φ : PlaneTest) (g : ℂ → ℝ) (h : ∀ z, φ z = g z) : asTest ⊤ g = φ := by
  have hex : ∃ ψ : PlaneTest, ∀ z, ψ z = g z := ⟨φ, h⟩
  have hs := Classical.epsilon_spec hex
  exact DFunLike.ext _ _ fun z => (hs z).trans (h z).symm

theorem lat_tv (n : ℕ) (F : Fin n → ℂ → ℝ) (H : ∀ i, Good a M (F i)) (hc : ∀ i r, 0 < r →
      ∫ θ in (0 : ℝ)..2 * π, F i (circleMap 0 r θ) = 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 (0 : Fin n → ℝ), ∀ S : Set PlaneField, MeasurableSet S →
      |(G.map (fun h => h + regular ⊤ (fun z => ∑ i, u i * F i z))).real S - G.real S| ≤ ε := by
  set φ : Fin n → PlaneTest := fun i => (H i).test with hφ
  set ψ : Fin n → PlaneTest := fun i =>
    ⟨negLap (F i), (negLap_good (H i)).1, (negLap_good (H i)).2, subset_univ _⟩ with hψ
  set Fu : (Fin n → ℝ) → ℂ → ℝ := fun u z => ∑ i, u i * F i z with hFu
  have Hu : ∀ u, Good a M (Fu u) := by
    intro u
    refine ⟨ContDiff.sum fun i _ => contDiff_const.mul (H i).smooth, fun z hz => ?_⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact (H i).supp z (right_ne_zero_of_mul hi)
  have hcu : ∀ u r, 0 < r → ∫ θ in (0 : ℝ)..2 * π, Fu u (circleMap 0 r θ) = 0 := by
    intro u r hr
    simp only [hFu]
    rw [intervalIntegral.integral_finsetSum fun i _ => (show Continuous fun θ => u i * F i (circleMap 0 r θ) from
      continuous_const.mul ((H i).smooth.continuous.comp (continuous_circleMap 0 r))).intervalIntegrable _ _]
    exact Finset.sum_eq_zero fun i _ => by rw [intervalIntegral.integral_const_mul, hc i r hr, mul_zero]
  have lapu : ∀ u z, negLap (Fu u) z = ∑ i, u i * negLap (F i) z := by
    intro u z
    unfold negLap
    rw [hFu]
    simp only [d2_sum n u F (fun i => (H i).smooth)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have dt : ∀ u, dirTest (Hu u).test = ∑ i, u i • ψ i := by
    intro u
    unfold dirTest
    refine asTest_eq _ _ fun z => ?_
    show (∑ i, u i • ψ i) z = negLap (Fu u) z
    rw [lapu]
    have : ∀ s : Finset (Fin n), (∑ i ∈ s, u i • ψ i) z = ∑ i ∈ s, u i * negLap (F i) z := by
      intro s
      induction s using Finset.induction with
      | empty => rfl
      | insert k s hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk, ← ih]
        rfl
    exact this _
  set E : (Fin n → ℝ) → ℝ := fun u => ∫ z, Fu u z * negLap (Fu u) z with hE
  have Ec : Continuous E := by
    have e : E = fun u => ∑ i, ∑ j, u i * u j * ∫ z, F i z * negLap (F j) z := by
      funext u
      have int : ∀ i j, Integrable fun z => F i z * negLap (F j) z := fun i j =>
        ((H i).smooth.continuous.mul (negLap_good (H j)).1.continuous).integrable_of_hasCompactSupport
          (H i).compact.mul_right
      have p : (fun z => Fu u z * negLap (Fu u) z) = fun z => ∑ i, ∑ j, u i * u j * (F i z * negLap (F j) z) := by
        funext z
        rw [lapu, hFu]
        simp only [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp only [hE]
      rw [p, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (int i j).const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => (int i j).const_mul _]
      exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    rw [e]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_apply i).mul (continuous_apply j)).mul continuous_const
  set D : (Fin n → ℝ) → PlaneField → ℝ := fun u h => Real.exp (∑ i, u i * h (ψ i) - E u / 2) with hD
  have mD : ∀ u, Measurable (D u) := fun u => Real.measurable_exp.comp
    ((Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
      (LQGMetric.measurable_distOn_apply (ψ i))).sub measurable_const)
  have shiftD : ∀ u, G.map (fun h => h + regular ⊤ (Fu u)) = G.withDensity fun h => ENNReal.ofReal (D u h) := by
    intro u
    have := MoT.Anc.anc_3_text_shift.2.2.1 (Hu u).test (hcu u)
    refine this.trans ?_
    unfold weight
    congr 1
    funext h
    show ENNReal.ofReal (Real.exp (h (dirTest (Hu u).test) - E u / 2)) = ENNReal.ofReal (D u h)
    rw [dt, map_sum]
    simp only [map_smul, smul_eq_mul, hD]
  have prob : ∀ u, IsProbabilityMeasure (G.map (fun h => h + regular ⊤ (Fu u))) := fun u =>
    (Measure.isProbabilityMeasure_map_iff (IGBlueprint.Lib.N25_2.measurable_add_fld _).aemeasurable).2 inferInstance
  have D0 : ∀ u h, 0 ≤ D u h := fun u h => (Real.exp_pos _).le
  have l1 : ∀ u, ∫⁻ h, ENNReal.ofReal (D u h) ∂G = 1 := by
    intro u
    have := (prob u).measure_univ
    rwa [shiftD, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have Di : ∀ u, Integrable (D u) G := fun u =>
    (lintegral_ofReal_ne_top_iff_integrable (mD u).aestronglyMeasurable (Eventually.of_forall (D0 u))).1
      (by rw [l1]; exact ENNReal.one_ne_top)
  have D1 : ∀ u, ∫ h, D u h ∂G = 1 := by
    intro u
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (D0 u)) (mD u).aestronglyMeasurable, l1,
      ENNReal.toReal_one]
  have lim : Tendsto (fun u => ∫ h, max (1 - D u h) 0 ∂G) (𝓝 0) (𝓝 (∫ _ : PlaneField, (0 : ℝ) ∂G)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (Eventually.of_forall fun u =>
      ((measurable_const.sub (mD u)).max measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun u => Eventually.of_forall fun h => ?_) (integrable_const _)
      (Eventually.of_forall fun h => ?_)
    · rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [D0 u h]) zero_le_one
    · have c : Continuous fun u => max (1 - D u h) 0 := by
        refine (continuous_const.sub (Real.continuous_exp.comp ?_)).max continuous_const
        exact (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const).sub (Ec.div_const _)
      have z : max (1 - D 0 h) 0 = 0 := by
        have E0 : E 0 = 0 := by simp [hE, hFu]
        simp [hD, E0]
      have t0 := c.tendsto 0
      rwa [z] at t0
  rw [integral_zero] at lim
  filter_upwards [lim.eventually (ge_mem_nhds (half_pos hε))] with u hu S hS
  have i1 : Integrable (fun h => D u h - 1) G := (Di u).sub (integrable_const 1)
  have e1 : (G.map (fun h => h + regular ⊤ (Fu u))).real S - G.real S = ∫ h in S, (D u h - 1) ∂G := by
    rw [shiftD, measureReal_def, withDensity_apply _ hS, integral_sub (Di u).integrableOn (integrable_const 1),
      setIntegral_const, smul_eq_mul, mul_one, integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall (D0 u)) (mD u).aestronglyMeasurable]
  have i2 : Integrable (fun h => max (1 - D u h) 0) G := ((integrable_const 1).sub (Di u)).pos_part
  have e2 : ∫ h, |D u h - 1| ∂G = 2 * ∫ h, max (1 - D u h) 0 ∂G := by
    have p : (fun h => |D u h - 1|) = fun h => (D u h - 1) + 2 * max (1 - D u h) 0 := by
      funext h
      rcases le_total (D u h) 1 with c | c
      · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
    rw [p, integral_add i1 (i2.const_mul 2), integral_sub (Di u) (integrable_const 1), D1, integral_const_mul]
    simp
  show |(G.map (fun h => h + regular ⊤ (Fu u))).real S - G.real S| ≤ ε
  rw [e1]
  refine abs_integral_le_integral_abs.trans ?_
  refine (setIntegral_le_integral i1.abs (Eventually.of_forall fun _ => abs_nonneg _)).trans ?_
  rw [e2]
  linarith

/-! ### The cone field as a measurable function of the two radial paths and the lateral field -/

/-- The radial path, from a path outside and a path inside the unit circle. -/
def X (d : ℝ) (w ρ : HalfPath) (x : ℝ) : ℝ := if 0 ≤ x then w x.toNNReal + d * x else -ρ (-x).toNNReal

abbrev Om := HalfPath × HalfPath × PlaneField

/-- The radial paths for which the radial function is a locally integrable function. -/
def Sgood (γ d : ℝ) : Set (HalfPath × HalfPath) :=
  {p | p.1 0 = 0 ∧ p.2 0 = 0 ∧ ∫⁻ z in Metric.closedBall (0 : ℂ) 1, ENNReal.ofReal |gR γ (X d p.1 p.2) z| < ⊤}

def Phi (γ d : ℝ) (x : Om) : PlaneField :=
  x.2.2 + if (x.1, x.2.1) ∈ Sgood γ d then regular ⊤ (gR γ (X d x.1 x.2.1)) else 0

theorem meas_X (d : ℝ) : Measurable fun q : (HalfPath × HalfPath) × ℝ => X d q.1.1 q.1.2 q.2 := by
  have ev : Measurable fun q : HalfPath × ℝ≥0 => q.1 q.2 := continuous_eval.measurable
  unfold X
  refine Measurable.ite (measurableSet_le measurable_const measurable_snd) ?_ ?_
  · exact (ev.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_real_toNNReal.comp measurable_snd))).add (measurable_const.mul measurable_snd)
  · exact (ev.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_real_toNNReal.comp measurable_snd.neg))).neg

theorem meas_gX (γ d : ℝ) : Measurable fun q : (HalfPath × HalfPath) × ℂ => gR γ (X d q.1.1 q.1.2) q.2 := by
  have hl : Measurable fun q : (HalfPath × HalfPath) × ℂ => Real.log ‖q.2‖ :=
    Real.measurable_log.comp measurable_snd.norm
  exact ((meas_X d).comp (measurable_fst.prodMk hl)).sub (measurable_const.mul hl)

theorem meas_Sgood (γ d : ℝ) : MeasurableSet (Sgood γ d) := by
  have h0 : Measurable fun w : HalfPath => w 0 := (continuous_eval_const (0 : ℝ≥0)).measurable
  refine (measurableSet_eq_fun (h0.comp measurable_fst) measurable_const).inter
    ((measurableSet_eq_fun (h0.comp measurable_snd) measurable_const).inter ?_)
  exact measurableSet_lt ((meas_gX γ d).norm.ennreal_ofReal.lintegral_prod_right') measurable_const

theorem cont_X (d : ℝ) (w ρ : HalfPath) (hw : w 0 = 0) (hρ : ρ 0 = 0) : Continuous (X d w ρ) := by
  unfold X
  refine continuous_if_le continuous_const continuous_id
    ((w.continuous.comp continuous_real_toNNReal).add (continuous_const.mul continuous_id)).continuousOn
    ((ρ.continuous.comp (continuous_real_toNNReal.comp continuous_neg)).neg).continuousOn ?_
  rintro x rfl
  simp [hw, hρ]

theorem int_ball (γ d : ℝ) {p : HalfPath × HalfPath} (hp : p ∈ Sgood γ d) :
    IntegrableOn (gR γ (X d p.1 p.2)) (Metric.closedBall 0 1) := by
  refine ⟨((meas_gX γ d).comp measurable_prodMk_left).aestronglyMeasurable, ?_⟩
  simpa only [HasFiniteIntegral, ← ofReal_norm, Real.norm_eq_abs] using hp.2.2

theorem loc_gX (γ d : ℝ) {p : HalfPath × HalfPath} (hp : p ∈ Sgood γ d) :
    LocallyIntegrable (gR γ (X d p.1 p.2)) :=
  locInt (contOn_gR γ (cont_X d _ _ hp.1 hp.2.1)) (int_ball γ d hp)

theorem meas_Phi (γ d : ℝ) : Measurable (Phi γ d) := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have m1 : Measurable fun x : Om => (x.1, x.2.1) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have e : (fun x : Om => Phi γ d x φ) = fun x => x.2.2 φ +
      if (x.1, x.2.1) ∈ Sgood γ d then ∫ z, gR γ (X d x.1 x.2.1) z * φ z else 0 := by
    funext x
    unfold Phi
    split
    case isTrue h =>
      show x.2.2 φ + regular ⊤ (gR γ (X d x.1 x.2.1)) φ = _
      rw [IGBlueprint.Lib.N25_2.regular_apply ((loc_gX γ d h).locallyIntegrableOn _)]
    case isFalse h => rw [add_zero, add_zero]
  rw [e]
  refine ((LQGMetric.measurable_distOn_apply φ).comp (measurable_snd.comp measurable_snd)).add
    (Measurable.ite (m1 (meas_Sgood γ d)) ?_ measurable_const)
  have mi : Measurable fun q : (HalfPath × HalfPath) × ℂ => gR γ (X d q.1.1 q.1.2) q.2 * φ q.2 :=
    (meas_gX γ d).mul (φ.continuous.measurable.comp measurable_snd)
  have := (mi.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℂ))).measurable
  exact this.comp m1

theorem regular_add' {g1 g2 : ℂ → ℝ} (h1 : LocallyIntegrable g1) (h2 : LocallyIntegrable g2) :
    regular (⊤ : Window) (fun z => g1 z + g2 z) = regular ⊤ g1 + regular ⊤ g2 := by
  refine DFunLike.ext _ _ fun φ => ?_
  show _ = regular (⊤ : Window) g1 φ + regular ⊤ g2 φ
  have h12 : LocallyIntegrable (fun z => g1 z + g2 z) := h1.add h2
  rw [IGBlueprint.Lib.N25_2.regular_apply (h12.locallyIntegrableOn _),
    IGBlueprint.Lib.N25_2.regular_apply (h1.locallyIntegrableOn _),
    IGBlueprint.Lib.N25_2.regular_apply (h2.locallyIntegrableOn _)]
  have i : ∀ g : ℂ → ℝ, LocallyIntegrable g → Integrable fun z => g z * φ z := by
    intro g hg
    have := hg.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
    simpa [smul_eq_mul, mul_comm] using this
  rw [← integral_add (i g1 h1) (i g2 h2)]
  exact integral_congr_ae (Eventually.of_forall fun z => by ring)

/-- The law of the path of the radial process inside the unit circle. -/
abbrev Pr (d : ℝ) : Measure HalfPath := W3.map (Rd d)

instance (d : ℝ) : IsProbabilityMeasure (Pr d) :=
  (Measure.isProbabilityMeasure_map_iff (meas_Rd d).aemeasurable).2 inferInstance

/-- The law of the two radial paths and the lateral field. -/
abbrev nu (d : ℝ) : Measure Om := wiener.prod ((Pr d).prod G)

theorem firstHit_eq (d : ℝ) (b : TwoSided) : firstHit 1 d b = X d b.1 (Rd d b.2.1) := by
  funext x
  unfold firstHit X
  split
  case isTrue h => rw [Real.sqrt_one, one_mul]
  case isFalse h =>
    congr 1
    show condPos 1 d b.2.1 (-x).toNNReal = MoT.Pf.S01_E2.nrm (tv3 b.2.1 (-x).toNNReal + drft d (-x).toNNReal)
    unfold MoT.Pf.S01_E2.nrm condPos
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [tv3, drft]

theorem ae_good (γ d : ℝ) : ∀ᵐ b ∂twoSided, (b.1, Rd d b.2.1) ∈ Sgood γ d := by
  have h2 : ∀ᵐ b ∂twoSided, ∀ i, b.2.1 i 0 = 0 :=
    ae_all_iff.2 fun i => (mp_neg i).quasiMeasurePreserving.ae wiener_zero
  filter_upwards [mp_fst.quasiMeasurePreserving.ae wiener_zero, h2, ae_int γ d] with b b1 b2 bi
  refine ⟨b1, ?_, ?_⟩
  · have e : tv3 b.2.1 0 + drft d 0 = 0 := by
      funext i
      simp [tv3, drft, b2]
    show MoT.Pf.S01_E2.nrm (tv3 b.2.1 0 + drft d 0) = 0
    rw [e]
    simp [MoT.Pf.S01_E2.nrm]
  · have := bi.2
    simp only [R, firstHit_eq, HasFiniteIntegral, ← ofReal_norm, Real.norm_eq_abs] at this
    exact this

theorem cone_eq (γ W : ℝ) : coneField γ W = (nu (coneDrift γ W)).map (Phi γ (coneDrift γ W)) := by
  set d := coneDrift γ W with hd
  set pr : TwoSided × PlaneField → Om := fun p => (p.1.1, Rd d p.1.2.1, p.2) with hpr
  have mp : MeasurePreserving pr (fieldSample ⊤ MoT.latC) (nu d) := by
    have h1 : MeasurePreserving (fun q : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) => Rd d q.1)
        (W3.prod W3) (Pr d) := by
      have h0 : MeasurePreserving (Rd d) W3 (Pr d) := ⟨meas_Rd d, rfl⟩
      exact h0.comp measurePreserving_fst
    have h2 := (MeasurePreserving.id wiener).prod (h1.prod (MeasurePreserving.id G))
    have h3 := measurePreserving_prodAssoc wiener (W3.prod W3) G
    exact h2.comp h3
  have key : ∀ᵐ b ∂twoSided, (b.1, Rd d b.2.1) ∈ Sgood γ d ∧ firstHit 1 d b = X d b.1 (Rd d b.2.1) :=
    (ae_good γ d).mono fun b hb => ⟨hb, firstHit_eq d b⟩
  have ae : (fun p : TwoSided × PlaneField => radField γ (firstHit 1 d p.1) p.2)
      =ᵐ[fieldSample ⊤ MoT.latC] fun p => Phi γ d (pr p) := by
    have : ∀ᵐ p ∂fieldSample ⊤ MoT.latC, (p.1.1, Rd d p.1.2.1) ∈ Sgood γ d ∧
        firstHit 1 d p.1 = X d p.1.1 (Rd d p.1.2.1) :=
      (show MeasurePreserving (fun p : TwoSided × PlaneField => p.1) (fieldSample ⊤ MoT.latC) twoSided from
        measurePreserving_fst).quasiMeasurePreserving.ae key
    filter_upwards [this] with p hp
    show radField γ (firstHit 1 d p.1) p.2 = p.2 + if (p.1.1, Rd d p.1.2.1) ∈ Sgood γ d then
      regular ⊤ (gR γ (X d p.1.1 (Rd d p.1.2.1))) else 0
    rw [if_pos hp.1, hp.2]
    rfl
  show (fieldSample ⊤ MoT.latC).map (fun p => radField γ (firstHit 1 d p.1) p.2) = _
  rw [Measure.map_congr ae, ← mp.map_eq, Measure.map_map (meas_Phi γ d) mp.measurable]
  rfl

/-! ### The shift -/

/-- The shift of the two radial paths and of the lateral field. -/
def Tsh (g h : HalfPath) (k : PlaneField) (x : Om) : Om := (x.1 + g, x.2.1 + h, x.2.2 + k)

theorem meas_Tsh (g h : HalfPath) (k : PlaneField) : Measurable (Tsh g h k) :=
  ((measurable_add_const g).comp measurable_fst).prodMk
    (((measurable_add_const h).comp (measurable_fst.comp measurable_snd)).prodMk
      ((IGBlueprint.Lib.N25_2.measurable_add_fld k).comp (measurable_snd.comp measurable_snd)))

theorem map_Tsh (d : ℝ) (g h : HalfPath) (k : PlaneField) :
    (nu d).map (Tsh g h k) = (wiener.map fun b => b + g).prod
      (((Pr d).map fun b => b + h).prod (G.map fun y => y + k)) := by
  have mk := IGBlueprint.Lib.N25_2.measurable_add_fld (W := (⊤ : Window)) k
  have h1 := Measure.map_prod_map (Pr d) G (measurable_add_const h) mk
  have h2 := Measure.map_prod_map wiener ((Pr d).prod G) (measurable_add_const g)
    ((measurable_add_const h).prodMap mk)
  rw [h1, h2]
  rfl

theorem Phi_Tsh (γ d : ℝ) (H : Good a M f) (ha : 0 < a) (g h : HalfPath)
    (hg : ∀ t : ℝ≥0, g t = gpl f t) (hh : ∀ t : ℝ≥0, h t = hne f t) (x : Om) (hx : (x.1, x.2.1) ∈ Sgood γ d) :
    Phi γ d (Tsh g h (regular ⊤ (lat f)) x) = Phi γ d x + regular ⊤ f := by
  have g0 : gg f 0 = 0 := gg_low H (by rwa [abs_zero])
  have eX : ∀ s, X d (x.1 + g) (x.2.1 + h) s = X d x.1 x.2.1 s + gg f s := by
    intro s
    unfold X
    split
    case isTrue c =>
      rw [ContinuousMap.add_apply, hg, Real.coe_toNNReal s c, gpl, if_pos c]
      ring
    case isFalse c =>
      have c' : 0 ≤ -s := by linarith [not_le.1 c]
      rw [ContinuousMap.add_apply, hh, Real.coe_toNNReal _ c', hne, if_pos c', neg_neg]
      ring
  have fr : ∀ z : ℂ, gg f (Real.log ‖z‖) = Gav f z := by
    intro z
    by_cases c : z = 0
    · have f0 : f 0 = 0 := by
        by_contra c'
        exact (H.supp 0 c').1 rfl
      rw [c, norm_zero, Real.log_zero, g0]
      simp [Gav, f0]
    · unfold gg
      rw [Real.exp_log (norm_pos_iff.2 c), ← Gav_rot]
  have eg : gR γ (X d (x.1 + g) (x.2.1 + h)) = fun z => gR γ (X d x.1 x.2.1) z + Gav f z := by
    funext z
    unfold gR
    rw [eX, fr]
    ring
  have lav : LocallyIntegrable (Gav f) := H.av.smooth.continuous.locallyIntegrable
  have llat : LocallyIntegrable (lat f) := H.lat.smooth.continuous.locallyIntegrable
  have l0 := loc_gX γ d hx
  have hx' : (x.1 + g, x.2.1 + h) ∈ Sgood γ d := by
    refine ⟨?_, ?_, ?_⟩
    · show x.1 0 + g 0 = 0
      rw [hx.1, hg, NNReal.coe_zero, gpl_zero H ha, add_zero]
    · show x.2.1 0 + h 0 = 0
      rw [hx.2.1, hh, NNReal.coe_zero, hne, if_pos le_rfl, neg_zero, g0, neg_zero, add_zero]
    · have i : IntegrableOn (gR γ (X d (x.1 + g) (x.2.1 + h))) (Metric.closedBall 0 1) := by
        rw [eg]
        exact (int_ball γ d hx).add (lav.integrableOn_isCompact (isCompact_closedBall _ _))
      have := i.2
      simpa only [HasFiniteIntegral, ← ofReal_norm, Real.norm_eq_abs] using this
  have ef : f = fun z => lat f z + Gav f z := by
    funext z
    simp only [lat, sub_add_cancel]
  show (x.2.2 + regular ⊤ (lat f)) + (if (x.1 + g, x.2.1 + h) ∈ Sgood γ d then
      regular ⊤ (gR γ (X d (x.1 + g) (x.2.1 + h))) else 0) =
    (x.2.2 + if (x.1, x.2.1) ∈ Sgood γ d then regular ⊤ (gR γ (X d x.1 x.2.1)) else 0) + regular ⊤ f
  have rf : regular (⊤ : Window) f = regular ⊤ (lat f) + regular ⊤ (Gav f) := by
    conv_lhs => rw [ef]
    exact regular_add' llat lav
  rw [if_pos hx', if_pos hx, eg, regular_add' l0 lav, rf]
  abel

theorem shift_law (γ W : ℝ) (H : Good a M f) (ha : 0 < a) (g h : HalfPath)
    (hg : ∀ t : ℝ≥0, g t = gpl f t) (hh : ∀ t : ℝ≥0, h t = hne f t) :
    (coneField γ W).map (fun y => y + regular ⊤ f) =
      ((nu (coneDrift γ W)).map (Tsh g h (regular ⊤ (lat f)))).map (Phi γ (coneDrift γ W)) := by
  set d := coneDrift γ W with hd
  have good : ∀ᵐ x ∂nu d, (x.1, x.2.1) ∈ Sgood γ d := by
    have mB : MeasurableSet {x : Om | (x.1, x.2.1) ∈ Sgood γ d} :=
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) (meas_Sgood γ d)
    have w0 : ∀ᵐ b ∂twoSided, (b.1, Rd d b.2.1) ∈ Sgood γ d := ae_good γ d
    have mpair : MeasurePreserving (fun b : TwoSided => (b.1, Rd d b.2.1)) twoSided (wiener.prod (Pr d)) := by
      have h0 : MeasurePreserving (Rd d) W3 (Pr d) := ⟨meas_Rd d, rfl⟩
      exact (MeasurePreserving.id wiener).prod (h0.comp (measurePreserving_fst (ν := W3)))
    have w1 : ∀ᵐ q ∂wiener.prod (Pr d), q ∈ Sgood γ d := by
      rw [← mpair.map_eq]
      exact (ae_map_iff mpair.measurable.aemeasurable (meas_Sgood γ d)).2 w0
    have mq : MeasurePreserving (fun x : Om => (x.1, x.2.1)) (nu d) (wiener.prod (Pr d)) :=
      (MeasurePreserving.id wiener).prod (measurePreserving_fst (ν := G))
    exact mq.quasiMeasurePreserving.ae w1
  rw [cone_eq γ W, ← hd, Measure.map_map (IGBlueprint.Lib.N25_2.measurable_add_fld _) (meas_Phi γ d),
    Measure.map_map (meas_Phi γ d) (meas_Tsh _ _ _)]
  refine Measure.map_congr ?_
  filter_upwards [good] with x hx
  exact (Phi_Tsh γ d H ha g h hg hh x hx).symm

/-! ### The two statements -/

theorem exists_good (n : ℕ) (F : Fin n → PlaneTest)
    (hF : ∀ i, tsupport (F i) ⊆ {z : ℂ | z ≠ 0 ∧ ‖z‖ ≠ 1}) :
    ∃ a M : ℝ, 0 < a ∧ 0 < M ∧ ∀ i, Good a M (F i) := by
  set K : Set ℂ := ⋃ i, tsupport (F i) with hK
  have Kc : IsCompact K := isCompact_iUnion fun i => (F i).hasCompactSupport
  have KU : ∀ z ∈ K, z ≠ 0 ∧ ‖z‖ ≠ 1 := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact hF i hi
  have inK : ∀ i z, F i z ≠ 0 → z ∈ K := fun i z h => mem_iUnion.2 ⟨i, subset_tsupport _ h⟩
  have c : ContinuousOn (fun z : ℂ => |Real.log ‖z‖|) K :=
    (continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 (KU z hz).1).abs
  rcases K.eq_empty_or_nonempty with e | ne
  · refine ⟨1, 1, one_pos, one_pos, fun i => ⟨(F i).contDiff, fun z hz => ?_⟩⟩
    exact absurd (inK i z hz) (by rw [e]; exact notMem_empty z)
  obtain ⟨z0, z0K, hmin⟩ := Kc.exists_isMinOn ne c
  obtain ⟨z1, z1K, hmax⟩ := Kc.exists_isMaxOn ne c
  have pos : 0 < |Real.log ‖z0‖| := by
    obtain ⟨h0, h1⟩ := KU z0 z0K
    refine abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one (norm_pos_iff.2 h0) h1)
  refine ⟨_, |Real.log ‖z1‖| + 1, pos, by positivity, fun i => ⟨(F i).contDiff, fun z hz => ?_⟩⟩
  have zK := inK i z hz
  have le1 : |Real.log ‖z‖| ≤ |Real.log ‖z1‖| := isMaxOn_iff.1 hmax z zK
  exact ⟨(KU z zK).1, isMinOn_iff.1 hmin z zK, le1.trans (le_add_of_nonneg_right zero_le_one)⟩

theorem ac_shift (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (f : PlaneTest)
    (hf : tsupport f ⊆ {z : ℂ | z ≠ 0 ∧ ‖z‖ ≠ 1})
    (hsign : ∀ r ∈ Ioo (0 : ℝ) 1, ∫ θ in (0 : ℝ)..2 * π, f (circleMap 0 r θ) ≤ 0) :
    (coneField γ W).map (fun h => h + regular ⊤ f) ≪ coneField γ W := by
  obtain ⟨a, M, ha, hM, H0⟩ := exists_good 1 (fun _ => f) (fun _ => hf)
  have H : Good a M f := H0 0
  set d := coneDrift γ W with hd
  have B := bump_hne H ha hM
  have s2 := smooth_gpl H ha
  set g : HalfPath := gPath (gpl f) s2.continuous with hg
  set h : HalfPath := gPath (hne f) B.smooth.continuous with hh
  rw [shift_law γ W H ha g h (fun _ => rfl) (fun _ => rfl), cone_eq γ W, ← hd]
  refine Measure.AbsolutelyContinuous.map ?_ (meas_Phi γ d)
  rw [map_Tsh]
  have a1 : (wiener.map fun b => b + g) ≪ wiener := by
    refine Measure.AbsolutelyContinuous.mk fun S hS hz => ?_
    have h1 := (wiener_shift (gpl f) (M + 1) s2 (gpl_zero H ha) (by positivity) (gpl_flat H hM) S hS).1
    have hz' : wiener.real S = 0 := by rw [measureReal_def, hz, ENNReal.toReal_zero]
    rw [hz', mul_zero] at h1
    have h2 : (wiener.map fun b => b + g).real S = 0 := pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm h1 (sq_nonneg _))
    have : IsProbabilityMeasure (wiener.map fun b => b + g) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_add_const _).aemeasurable).2 inferInstance
    exact (measureReal_eq_zero_iff).1 h2
  have a2 : ((Pr d).map fun b => b + h) ≪ Pr d := by
    have h0 : ∀ t, 0 ≤ hne f t := by
      intro t
      unfold hne
      split
      case isFalse c => exact le_rfl
      case isTrue c =>
        rcases c.eq_or_lt with rfl | c'
        · rw [neg_zero, gg_low H (by rwa [abs_zero]), neg_zero]
        have r1 : Real.exp (-t) ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩
        have h1 := hsign _ r1
        rw [Gav_circle] at h1
        have : gg f (-t) ≤ 0 := nonpos_of_mul_nonpos_right h1 Real.two_pi_pos
        linarith
    have ha' : (a / 2).toNNReal ≠ 0 := by
      rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
    exact R_ac d _ _ ha' (hne f) B h0
  have a3 : (G.map fun y => y + regular ⊤ (lat f)) ≪ G := by
    have := MoT.Anc.anc_3_text_shift.2.2.1 H.lat.test (circ_lat H)
    have e : (G.map fun y => y + regular ⊤ (lat f)) =
        weight G fun y => Real.exp (y (dirTest H.lat.test) - (∫ z, lat f z * negLap (lat f) z) / 2) := this
    rw [e]
    exact withDensity_absolutelyContinuous _ _
  exact a1.prod (a2.prod a3)

theorem tv_shift (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (n : ℕ) (f : Fin n → PlaneTest)
    (hf : ∀ i, tsupport (f i) ⊆ {z : ℂ | z ≠ 0 ∧ ‖z‖ ≠ 1}) :
    Tendsto (fun u : Fin n → ℝ => IGBlueprint.tv
        ((coneField γ W).map fun h => h + regular ⊤ (fun z => ∑ i, u i * f i z)) (coneField γ W))
      (𝓝 0) (𝓝 0) := by
  obtain ⟨a, M, ha, hM, H⟩ := exists_good n f hf
  set d := coneDrift γ W with hd
  have B := fun i => bump_hne (H i) ha hM
  have s2 := fun i => smooth_gpl (H i) ha
  set g : (Fin n → ℝ) → HalfPath := fun u => ∑ i, u i • gPath (gpl (f i)) (s2 i).continuous with hg
  set h : (Fin n → ℝ) → HalfPath := fun u => ∑ i, u i • gPath (hne (f i)) (B i).smooth.continuous with hh
  have gv : ∀ u (t : ℝ≥0), g u t = ∑ i, u i * gpl (f i) t := by
    intro u t
    simp only [hg, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    rfl
  have hv : ∀ u (t : ℝ≥0), h u t = ∑ i, u i * hne (f i) t := by
    intro u t
    simp only [hh, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    rfl
  -- the combined test function
  set fu : (Fin n → ℝ) → ℂ → ℝ := fun u z => ∑ i, u i * f i z with hfu
  have Hu : ∀ u, Good a M (fu u) := by
    intro u
    refine ⟨ContDiff.sum fun i _ => contDiff_const.mul (H i).smooth, fun z hz => ?_⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact (H i).supp z (right_ne_zero_of_mul hi)
  have av : ∀ u z, Gav (fu u) z = ∑ i, u i * Gav (f i) z := by
    intro u z
    unfold Gav
    simp only [hfu]
    rw [intervalIntegral.integral_finsetSum fun i _ => (show Continuous fun θ : ℝ =>
      u i * f i (z * Complex.exp (θ * Complex.I)) from
      continuous_const.mul ((H i).smooth.continuous.comp (cont_circ z))).intervalIntegrable _ _, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [intervalIntegral.integral_const_mul]; ring
  have ggu : ∀ u x, gg (fu u) x = ∑ i, u i * gg (f i) x := fun u x => av u _
  have gu : ∀ u (t : ℝ≥0), g u t = gpl (fu u) t := by
    intro u t
    rw [gv]
    simp only [gpl, if_pos t.coe_nonneg, ggu]
  have hu : ∀ u (t : ℝ≥0), h u t = hne (fu u) t := by
    intro u t
    rw [hv]
    simp only [hne, if_pos t.coe_nonneg, ggu, mul_neg, Finset.sum_neg_distrib]
  have latu : ∀ u, lat (fu u) = fun z => ∑ i, u i * lat (f i) z := by
    intro u
    funext z
    unfold lat
    rw [av]
    simp only [hfu, mul_sub, Finset.sum_sub_distrib]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ε4 : 0 < ε / 4 := by positivity
  have ha' : (a / 2).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  have t1 := wiener_tv n (fun i => gpl (f i)) s2 (fun i => gpl_zero (H i) ha) (M + 1) (by positivity)
    (fun i => gpl_flat (H i) hM) g gv (ε / 4) ε4
  have t2 := R_tv d _ _ ha' n (fun i => hne (f i)) B h hv (ε / 4) ε4
  have t3 := lat_tv n (fun i => lat (f i)) (fun i => (H i).lat) (fun i => circ_lat (H i)) (ε / 4) ε4
  filter_upwards [t1, t2, t3] with u u1 u2 u3
  have eL := shift_law γ W (Hu u) ha (g u) (h u) (gu u) (hu u)
  set T : Om → Om := Tsh (g u) (h u) (regular ⊤ (lat (fu u))) with hT
  have key : ∀ A : Set PlaneField, MeasurableSet A →
      |((((nu d).map T).map (Phi γ d)) A).toReal - (((nu d).map (Phi γ d)) A).toReal| ≤ 3 * (ε / 4) := by
    intro A hA
    rw [Measure.map_apply (meas_Phi γ d) hA, Measure.map_apply (meas_Phi γ d) hA, hT, map_Tsh]
    have p1 : IsProbabilityMeasure (wiener.map fun b => b + g u) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_add_const _).aemeasurable).2 inferInstance
    have p2 : IsProbabilityMeasure ((Pr d).map fun b => b + h u) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_add_const _).aemeasurable).2 inferInstance
    have p3 : IsProbabilityMeasure (G.map fun y => y + regular ⊤ (lat (fu u))) :=
      (Measure.isProbabilityMeasure_map_iff
        (IGBlueprint.Lib.N25_2.measurable_add_fld _).aemeasurable).2 inferInstance
    have u3' : ∀ S : Set PlaneField, MeasurableSet S →
        |(G.map fun y => y + regular ⊤ (lat (fu u))).real S - G.real S| ≤ ε / 4 := by
      rw [latu]; exact u3
    have q := tv_prod (Pr d) ((Pr d).map fun b => b + h u) G (G.map fun y => y + regular ⊤ (lat (fu u)))
      _ _ u2 u3'
    have := tv_prod wiener (wiener.map fun b => b + g u) ((Pr d).prod G)
      (((Pr d).map fun b => b + h u).prod (G.map fun y => y + regular ⊤ (lat (fu u)))) _ _ u1 q
      (Phi γ d ⁻¹' A) ((meas_Phi γ d) hA)
    refine this.trans_eq ?_
    ring
  have le : IGBlueprint.tv ((coneField γ W).map fun y => y + regular ⊤ (fu u)) (coneField γ W) ≤ 3 * (ε / 4) := by
    rw [eL, cone_eq γ W, ← hd]
    refine csSup_le ⟨_, ∅, MeasurableSet.empty, rfl⟩ ?_
    rintro r ⟨A, hA, rfl⟩
    exact key A hA
  have ge : 0 ≤ IGBlueprint.tv ((coneField γ W).map fun y => y + regular ⊤ (fu u)) (coneField γ W) := by
    refine Real.sSup_nonneg ?_
    rintro r ⟨A, -, rfl⟩
    exact abs_nonneg _
  show dist (IGBlueprint.tv ((coneField γ W).map fun y => y + regular ⊤ (fu u)) (coneField γ W)) 0 < ε
  rw [Real.dist_0_eq_abs, abs_of_nonneg ge]
  linarith

end MoT.Pf.S17_N17W
