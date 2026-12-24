import MoT.Sk26Exp
import MoT.Pf.S24_L3Aux

/-!
# 26.Tr4, part A: the root chart, Borel dependence and invariance (prefix S26TR4)

`rootAt x` maps the open unit disk to `ℍ`, the root `x` to `∞`; an automorphism of the disk becomes `z ↦ a z + t` in these charts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal ComplexConjugate

namespace MoT.S26TR4

open MoT.Pf.S24_N10 (IsHalfArea chart medianChart medRe medIm)
open MoT.Pf.S24_L3 (mob mob_den)
open MoT.Sk26 (rootAt centredArea)

theorem measurable_rootAt₂ : Measurable fun p : ℂ × ℂ => rootAt p.1 p.2 := by
  unfold rootAt
  fun_prop

theorem measurable_rootAt (x : ℂ) : Measurable (rootAt x) := by
  unfold rootAt
  fun_prop

/-- Push-forward of a measurable family of finite measures by a jointly measurable family of maps. -/
theorem measurable_map_family {E : Type} [MeasurableSpace E] {μ : E → Measure ℂ} (hμ : Measurable μ) (hf : ∀ e, IsFiniteMeasure (μ e))
    {F : E → ℂ → ℂ} (hF : Measurable fun p : E × ℂ => F p.1 p.2) : Measurable fun e => (μ e).map (F e) := by
  have hF1 : ∀ e, Measurable (F e) := fun e => hF.comp measurable_prodMk_left
  have hu : Measurable fun e => μ e univ := (Measure.measurable_coe MeasurableSet.univ).comp hμ
  let κ : Kernel E ℂ := ⟨fun e => (μ e univ)⁻¹ • μ e, by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact hu.inv.mul ((Measure.measurable_coe hs).comp hμ)⟩
  have hκ : ∀ e, κ e = (μ e univ)⁻¹ • μ e := fun _ => rfl
  have : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, fun e => by
    rw [hκ, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_le_one _⟩
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have e1 : (fun e => (μ e).map (F e) s) = fun e => μ e univ * κ e (Prod.mk e ⁻¹' {p : E × ℂ | F p.1 p.2 ∈ s}) := by
    funext e
    have := hf e
    rw [Measure.map_apply (hF1 e) hs, hκ, Measure.smul_apply, smul_eq_mul, ← mul_assoc]
    by_cases h0 : μ e univ = 0
    · rw [Measure.measure_univ_eq_zero.1 h0]; simp
    · rw [ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]; rfl
  rw [e1]
  exact hu.mul (Kernel.measurable_kernel_prodMk_left (hF hs))

/-- **`N(μ,x)` is Borel in the data.** -/
theorem measurable_centred (E : Type) [MeasurableSpace E] (μ : E → Measure ℂ) (x : E → ℂ) (hμ : Measurable μ)
    (hf : ∀ e, IsFiniteMeasure (μ e)) (hx : Measurable x) : Measurable fun e => centredArea (μ e) (x e) := by
  have h1 : Measurable fun e => (μ e).map (rootAt (x e)) :=
    measurable_map_family hμ hf (measurable_rootAt₂.comp ((hx.comp measurable_fst).prodMk measurable_snd))
  have hre := Pf.S24_N10.measurable_chart.1.comp h1
  have him := Pf.S24_N10.measurable_chart.2.comp h1
  refine measurable_map_family h1 (fun e => have := hf e; Measure.isFiniteMeasure_map _ _) ?_
  unfold medianChart chart
  refine ((Complex.measurable_ofReal.comp (him.inv.comp measurable_fst)).mul measurable_snd).add
    (Complex.measurable_ofReal.comp ((hre.neg.div him).comp measurable_fst))

/-! ## Invariance -/

theorem rootAt_im {x : ℂ} (hx : ‖x‖ = 1) (w : ℂ) : (rootAt x w).im = (1 - ‖w‖ ^ 2) / Complex.normSq (x - w) := by
  have h : x.re * x.re + x.im * x.im = 1 := by rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hx, one_pow]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply w]
  unfold rootAt
  rw [Complex.div_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  rw [← sub_div]
  congr 1
  linear_combination h

theorem norm_lt_of_rootAt {x w : ℂ} (hx : ‖x‖ = 1) (h : rootAt x w ∈ QuantumZipper.H) : ‖w‖ < 1 := by
  have h' : 0 < (rootAt x w).im := h
  rw [rootAt_im hx] at h'
  have h2 : 0 < 1 - ‖w‖ ^ 2 := by
    by_contra hc
    exact (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (Complex.normSq_nonneg _)).not_gt h'
  nlinarith [norm_nonneg w]

/-- The area sits in the open disk. -/
theorem ae_ball {μ : Measure ℂ} {x : ℂ} (hx : ‖x‖ = 1) (h : IsHalfArea (μ.map (rootAt x))) : ∀ᵐ w ∂μ, ‖w‖ < 1 := by
  have h1 : ∀ᵐ z ∂μ.map (rootAt x), z ∈ QuantumZipper.H := h.2.1
  exact (ae_of_ae_map (measurable_rootAt x).aemeasurable h1).mono fun w hw => norm_lt_of_rootAt hx hw

theorem finite_of_half {μ : Measure ℂ} {x : ℂ} (h : IsHalfArea (μ.map (rootAt x))) : IsFiniteMeasure μ := by
  have := h.1
  refine ⟨?_⟩
  have h2 := measure_lt_top (μ.map (rootAt x)) univ
  rwa [Measure.map_apply (measurable_rootAt x) MeasurableSet.univ, preimage_univ] at h2

/-- An automorphism of the disk is `z ↦ A z + T` in the charts with the roots at `∞`. -/
theorem rootAt_mob {x a c w : ℂ} (hx : ‖x‖ = 1) (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) (hw : ‖w‖ < 1) :
    rootAt (mob a c x) (mob a c w)
      = chart (Complex.normSq (x - a) / (1 - Complex.normSq a)) (-2 * (conj a * x).im / (1 - Complex.normSq a)) (rootAt x w) := by
  have hxw : x - w ≠ 0 := sub_ne_zero.2 fun h => by rw [h] at hx; exact hw.ne hx
  have d1 := mob_den ha hx.le
  have d2 := mob_den ha hw.le
  have d1' : 1 - x * conj a ≠ 0 := by rwa [mul_comm]
  have d2' : 1 - w * conj a ≠ 0 := by rwa [mul_comm]
  have hc0 : c ≠ 0 := norm_pos_iff.1 (hc ▸ one_pos)
  have hxx : x * conj x = 1 := by rw [Complex.mul_conj', hx]; norm_num
  have hn : (1 : ℝ) - Complex.normSq a ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
  have hn' : (1 : ℂ) - a * conj a ≠ 0 := by
    rw [Complex.mul_conj]; exact_mod_cast hn
  have hT : (((conj a * x).im : ℝ) : ℂ) = (conj a * x - a * conj x) / (2 * Complex.I) := by
    rw [Complex.im_eq_sub_conj]; simp [mul_comm]
  have hden : mob a c x - mob a c w = c * (1 - a * conj a) * (x - w) / ((1 - conj a * x) * (1 - conj a * w)) := by
    unfold mob
    field_simp
    ring
  have hnum : mob a c x + mob a c w
      = c * ((1 + a * conj a) * (x + w) - 2 * a - 2 * conj a * x * w) / ((1 - conj a * x) * (1 - conj a * w)) := by
    unfold mob
    field_simp
    ring
  have hL : rootAt (mob a c x) (mob a c w)
      = Complex.I * ((1 + a * conj a) * (x + w) - 2 * a - 2 * conj a * x * w) / ((1 - a * conj a) * (x - w)) := by
    unfold rootAt
    rw [hden, hnum]
    field_simp
  rw [hL]
  unfold chart rootAt
  push_cast
  rw [hT, ← Complex.mul_conj, ← Complex.mul_conj, map_sub]
  have hI := Complex.I_sq
  have hI0 := Complex.I_ne_zero
  field_simp
  rw [hI]
  linear_combination (x + w - 2 * a) * hxx

end MoT.S26TR4
