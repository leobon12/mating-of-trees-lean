import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Probability.Independence.Integration

/-!
# Exponential moments of the square norm of a Gaussian vector

If `Y` is a centered Gaussian vector in finite dimension with `Var ⟪a, Y⟫ ≤ ‖a‖²` for every `a`, then
`E exp (t ‖Y‖²) ≤ exp (2 t E ‖Y‖²)` for `0 ≤ t ≤ 1/4`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Real Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace MoT.Pf.S23_P5a

/-- One real Gaussian variable of variance at most one. -/
lemma lintegral_exp_sq_gaussianReal {v : ℝ≥0} (hv : (v : ℝ) ≤ 1) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 4) :
    ∫⁻ x, ENNReal.ofReal (exp (t * x ^ 2)) ∂gaussianReal 0 v ≤ ENNReal.ofReal (exp (2 * t * v)) := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 fun h => hv0 (by exact_mod_cast h.symm)
  set y : ℝ := 2 * t * v with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 / 2 := by
    have : t * (v : ℝ) ≤ 1 / 4 * 1 := mul_le_mul ht hv v.2 (by norm_num)
    rw [hy]; linarith
  have h1y : 0 < 1 - y := by linarith
  set b : ℝ := (1 - y) / (2 * v) with hb
  have hb0 : 0 < b := div_pos h1y (by positivity)
  have key : ∀ x : ℝ, gaussianPDF 0 v x * ENNReal.ofReal (exp (t * x ^ 2))
      = ENNReal.ofReal ((√(2 * π * v))⁻¹ * exp (-b * x ^ 2)) := by
    intro x
    rw [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal,
      mul_assoc, ← exp_add]
    congr 3
    rw [hb, hy]; field_simp; ring
  rw [gaussianReal_of_var_ne_zero 0 hv0,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  simp only [Pi.mul_apply, key]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq hb0).const_mul _)
    (Filter.Eventually.of_forall fun x => by positivity), integral_const_mul, integral_gaussian]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (√(2 * π * v))⁻¹ * √(π / b) = √((1 - y)⁻¹) := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [hb]; field_simp
  rw [e, Real.sqrt_le_left (exp_pos _).le, ← Real.exp_nat_mul]
  have h2 : (1 - y)⁻¹ ≤ 1 + 2 * y := by
    rw [inv_le_iff_one_le_mul₀ h1y]; nlinarith
  refine h2.trans ?_
  have h3 := Real.add_one_le_exp (2 * y)
  push_cast
  linarith

/-- The vector form. -/
theorem lintegral_exp_normSq_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → EuclideanSpace ℝ ι} (hY : HasGaussianLaw Y P)
    (h0 : ∀ a : EuclideanSpace ℝ ι, ∫ ω, ⟪a, Y ω⟫ ∂P = 0)
    (h1 : ∀ a : EuclideanSpace ℝ ι, Var[fun ω => ⟪a, Y ω⟫; P] ≤ ‖a‖ ^ 2) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ 1 / 4) :
    ∫⁻ ω, ENNReal.ofReal (exp (t * ‖Y ω‖ ^ 2)) ∂P ≤
      ENNReal.ofReal (exp (2 * t * ∫ ω, ‖Y ω‖ ^ 2 ∂P)) := by
  have hcomp : ∀ a : EuclideanSpace ℝ ι, HasGaussianLaw (fun ω => ⟪a, Y ω⟫) P := fun a =>
    hY.map_fun (innerSL ℝ a)
  have hmem : ∀ a : EuclideanSpace ℝ ι, MemLp (fun ω => ⟪a, Y ω⟫) 2 P := fun a => (hcomp a).memLp_two
  have hco : ∀ i, MemLp (fun ω => Y ω i) 2 P := fun i => by
    simpa [EuclideanSpace.inner_single_left] using hmem (EuclideanSpace.single i 1)
  -- the covariance matrix and its eigenbasis
  set K : Matrix ι ι ℝ := Matrix.of fun i j => cov[fun ω => Y ω i, fun ω => Y ω j; P] with hK
  have hKh : K.IsHermitian := by
    ext i j
    simp [hK, covariance_comm]
  set b := hKh.eigenvectorBasis with hb
  have hinner : ∀ a : EuclideanSpace ℝ ι, (fun ω => ⟪a, Y ω⟫) = fun ω => ∑ i, a i * Y ω i := by
    intro a; funext ω
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have hcov : ∀ a c : EuclideanSpace ℝ ι,
      cov[fun ω => ⟪a, Y ω⟫, fun ω => ⟪c, Y ω⟫; P] = a.ofLp ⬝ᵥ (K *ᵥ c.ofLp) := by
    intro a c
    rw [hinner a, hinner c,
      covariance_fun_sum_fun_sum (fun i => (hco i).const_mul _) (fun i => (hco i).const_mul _)]
    simp only [covariance_const_mul_left, covariance_const_mul_right, dotProduct, Matrix.mulVec,
      Finset.mul_sum, hK, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have horth : ∀ k l, k ≠ l → cov[fun ω => ⟪b k, Y ω⟫, fun ω => ⟪b l, Y ω⟫; P] = 0 := by
    intro k l hkl
    rw [hcov, hb, hKh.mulVec_eigenvectorBasis, dotProduct_smul]
    have : (b k).ofLp ⬝ᵥ (b l).ofLp = 0 := by
      have h : ⟪b l, b k⟫ = 0 := b.orthonormal.2 hkl.symm
      rw [PiLp.inner_apply] at h
      simpa [dotProduct] using h
    rw [hb] at this
    rw [this, smul_zero]
  have hZ : HasGaussianLaw (fun ω => fun k => ⟪b k, Y ω⟫) P :=
    hY.map_fun (ContinuousLinearMap.pi fun k => innerSL ℝ (b k))
  have hind : iIndepFun (fun k ω => ⟪b k, Y ω⟫) P := hZ.iIndepFun_of_covariance_eq_zero horth
  have hsq : ∀ ω, ‖Y ω‖ ^ 2 = ∑ k, ⟪b k, Y ω⟫ ^ 2 := by
    intro ω
    rw [← b.sum_sq_norm_inner_right (Y ω)]
    simp [sq_abs]
  have hZ2 : ∀ k, ∫ ω, ⟪b k, Y ω⟫ ^ 2 ∂P = Var[fun ω => ⟪b k, Y ω⟫; P] := fun k =>
    (variance_of_integral_eq_zero (hmem _).aemeasurable (h0 _)).symm
  have hv1 : ∀ k, Var[fun ω => ⟪b k, Y ω⟫; P] ≤ 1 := fun k => by
    simpa [b.orthonormal.1 k] using h1 (b k)
  have hone : ∀ k, ∫⁻ ω, ENNReal.ofReal (exp (t * ⟪b k, Y ω⟫ ^ 2)) ∂P ≤
      ENNReal.ofReal (exp (2 * t * Var[fun ω => ⟪b k, Y ω⟫; P])) := by
    intro k
    have hlaw := (hcomp (b k)).map_eq_gaussianReal
    rw [h0] at hlaw
    have hm : Measurable fun x : ℝ => ENNReal.ofReal (exp (t * x ^ 2)) := by fun_prop
    rw [← lintegral_map' hm.aemeasurable (hmem (b k)).aemeasurable, hlaw]
    have := lintegral_exp_sq_gaussianReal (v := Var[fun ω => ⟪b k, Y ω⟫; P].toNNReal)
      (by rw [Real.coe_toNNReal _ (variance_nonneg _ _)]; exact hv1 k) ht0 ht
    rwa [Real.coe_toNNReal _ (variance_nonneg _ _)] at this
  have hprod : ∫⁻ ω, ENNReal.ofReal (exp (t * ‖Y ω‖ ^ 2)) ∂P
      = ∏ k, ∫⁻ ω, ENNReal.ofReal (exp (t * ⟪b k, Y ω⟫ ^ 2)) ∂P := by
    have e : ∀ ω, ENNReal.ofReal (exp (t * ‖Y ω‖ ^ 2))
        = ∏ k, ENNReal.ofReal (exp (t * ⟪b k, Y ω⟫ ^ 2)) := by
      intro ω
      rw [hsq, Finset.mul_sum, exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
    simp_rw [e]
    have hm : Measurable fun x : ℝ => ENNReal.ofReal (exp (t * x ^ 2)) := by fun_prop
    have hae : ∀ k, AEMeasurable (fun ω => ⟪b k, Y ω⟫) P := fun k => (hmem (b k)).aemeasurable
    set Z : ι → Ω → ℝ := fun k => (hae k).mk _ with hZdef
    have hZm : ∀ k, Measurable (Z k) := fun k => (hae k).measurable_mk
    have hZe : ∀ k, (fun ω => ⟪b k, Y ω⟫) =ᵐ[P] Z k := fun k => (hae k).ae_eq_mk
    have hL : ∫⁻ ω, ∏ k, ENNReal.ofReal (exp (t * ⟪b k, Y ω⟫ ^ 2)) ∂P
        = ∫⁻ ω, ∏ k, ENNReal.ofReal (exp (t * Z k ω ^ 2)) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_all_iff.2 hZe] with ω hω
      exact Finset.prod_congr rfl fun k _ => by rw [hω k]
    rw [hL, lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
      (fun k ω => ENNReal.ofReal (exp (t * Z k ω ^ 2))) ((hind.congr hZe).comp _ fun _ => hm)
      fun k => hm.comp (hZm k)]
    refine Finset.prod_congr rfl fun k _ => lintegral_congr_ae ?_
    filter_upwards [hZe k] with ω hω
    rw [hω]
  rw [hprod]
  refine (Finset.prod_le_prod fun k _ => hone k).trans_eq ?_
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, ← Finset.mul_sum]
  congr 3
  simp_rw [hsq]
  rw [integral_finsetSum _ fun k _ => (hmem (b k)).integrable_sq]
  exact Finset.sum_congr rfl fun k _ => (hZ2 k).symm

end MoT.Pf.S23_P5a
