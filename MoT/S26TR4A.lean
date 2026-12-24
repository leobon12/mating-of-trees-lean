import MoT.Sk26Exp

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
open MoT.Sk26 (rootAt centredArea)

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

end MoT.S26TR4
