import Mathlib

/-!
# Random series of continuous functions with independent standard normal coefficients
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real

namespace MoT.N14.Cov

variable {ι : Type} [Countable ι]

/-- Independent standard normal coefficients. -/
def coef (ι : Type) : Measure (ι → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (coef ι) := by unfold coef; infer_instance

theorem coef_eval (i : ι) : (coef ι).map (fun ξ => ξ i) = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval _ i

theorem ae_summable {a : ι → ℝ} (ha0 : ∀ i, 0 ≤ a i) (ha : Summable a) :
    ∀ᵐ ξ ∂coef ι, Summable fun i => |ξ i| * a i := by
  set C : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal |x| ∂gaussianReal 0 1 with hC
  have hCt : C ≠ ∞ := by
    have h : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl
    have h2 := h.norm.lintegral_lt_top
    exact h2.ne
  have hm : ∀ i, Measurable fun ξ : ι → ℝ => ENNReal.ofReal (|ξ i| * a i) := fun i =>
    (((measurable_pi_apply i).abs).mul_const _).ennreal_ofReal
  have h1 : ∫⁻ ξ, ∑' i, ENNReal.ofReal (|ξ i| * a i) ∂coef ι = C * ∑' i, ENNReal.ofReal (a i) := by
    rw [lintegral_tsum fun i => (hm i).aemeasurable, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun i => ?_
    simp_rw [ENNReal.ofReal_mul (abs_nonneg _)]
    rw [lintegral_mul_const _ ((measurable_pi_apply i).abs).ennreal_ofReal, hC, ← coef_eval i,
      lintegral_map measurable_abs.ennreal_ofReal (measurable_pi_apply i)]
  have h2 : ∫⁻ ξ, ∑' i, ENNReal.ofReal (|ξ i| * a i) ∂coef ι ≠ ∞ := by
    rw [h1, ← ENNReal.ofReal_tsum_of_nonneg ha0 ha]
    exact ENNReal.mul_ne_top hCt ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hm) h2] with ξ hξ
  have h3 := ENNReal.summable_toReal hξ.ne
  exact h3.congr fun i => ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (ha0 i))

/-! ## One linear combination -/

/-- `∑ ξ_i c_i`. -/
def lin (c : ι → ℝ) (ξ : ι → ℝ) : ℝ := ∑' i, ξ i * c i

theorem ae_hasSum_lin {c : ι → ℝ} (hc : Summable fun i => |c i|) :
    ∀ᵐ ξ ∂coef ι, HasSum (fun i => ξ i * c i) (lin c ξ) := by
  filter_upwards [ae_summable (fun i => abs_nonneg (c i)) hc] with ξ hξ
  have : Summable fun i => ξ i * c i :=
    Summable.of_norm (hξ.congr fun i => by rw [Real.norm_eq_abs, abs_mul])
  exact this.hasSum

theorem tendsto_of_hasSum {f : ι → ℝ} {x : ℝ} (h : HasSum f x) :
    Tendsto (fun s : Finset ι => ∑ i ∈ s, f i) atTop (𝓝 x) := by
  rw [HasSum, SummationFilter.unconditional_filter] at h
  exact h

theorem aemeasurable_lin {c : ι → ℝ} (hc : Summable fun i => |c i|) : AEMeasurable (lin c) (coef ι) := by
  have hm : ∀ s : Finset ι, AEMeasurable (fun ξ : ι → ℝ => ∑ i ∈ s, ξ i * c i) (coef ι) := fun s =>
    (Finset.measurable_sum s fun i _ => (measurable_pi_apply i).mul_const _).aemeasurable
  have ht : ∀ᵐ ξ ∂coef ι, Tendsto (fun s : Finset ι => ∑ i ∈ s, ξ i * c i) atTop (𝓝 (lin c ξ)) := by
    filter_upwards [ae_hasSum_lin hc] with ξ hξ
    exact tendsto_of_hasSum hξ
  exact aemeasurable_of_tendsto_metrizable_ae atTop hm ht

theorem cis_finset (c : ι → ℝ) (s : Finset ι) :
    ∫ ξ, Complex.exp (((∑ i ∈ s, ξ i * c i : ℝ) : ℂ) * I) ∂coef ι =
      Complex.exp (-((∑ i ∈ s, c i ^ 2 : ℝ) : ℂ) / 2) := by
  have hind : iIndepFun (fun (i : ι) (ξ : ι → ℝ) => Complex.exp (((ξ i * c i : ℝ) : ℂ) * I)) (coef ι) :=
    iIndepFun_infinitePi (P := fun _ : ι => gaussianReal 0 1)
      (X := fun i x => Complex.exp (((x * c i : ℝ) : ℂ) * I)) fun i => by fun_prop
  have h1 := (hind.precomp (g := fun i : s => (i : ι)) Subtype.val_injective).integral_fun_prod_eq_prod_integral
    (fun i => (by fun_prop : Measurable fun ξ : ι → ℝ =>
      Complex.exp (((ξ i * c i : ℝ) : ℂ) * I)).aestronglyMeasurable)
  have h2 : ∀ i : ι, ∫ ξ, Complex.exp (((ξ i * c i : ℝ) : ℂ) * I) ∂coef ι =
      Complex.exp (-((c i ^ 2 : ℝ) : ℂ) / 2) := by
    intro i
    have h3 : ∫ ξ, Complex.exp (((ξ i * c i : ℝ) : ℂ) * I) ∂coef ι =
        charFun (gaussianReal 0 1) (c i) := by
      rw [charFun_apply_real, ← coef_eval i, integral_map (measurable_pi_apply i).aemeasurable
        (by fun_prop : Measurable fun x : ℝ => Complex.exp ((c i : ℂ) * (x : ℂ) * I)).aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      push_cast
      ring_nf
    rw [h3, charFun_gaussianReal]
    congr 1
    push_cast
    ring
  have h4 : ∀ ξ : ι → ℝ, Complex.exp (((∑ i ∈ s, ξ i * c i : ℝ) : ℂ) * I) =
      ∏ i : s, Complex.exp (((ξ i * c i : ℝ) : ℂ) * I) := by
    intro ξ
    rw [Finset.prod_coe_sort s fun i => Complex.exp (((ξ i * c i : ℝ) : ℂ) * I), ← Complex.exp_sum]
    push_cast
    rw [Finset.sum_mul]
  simp_rw [h4]
  rw [h1]
  simp_rw [h2]
  rw [Finset.prod_coe_sort s fun i => Complex.exp (-((c i ^ 2 : ℝ) : ℂ) / 2), ← Complex.exp_sum]
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_div]

theorem summable_sq_of_abs {c : ι → ℝ} (hc : Summable fun i => |c i|) : Summable fun i => c i ^ 2 := by
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) (hc.mul_left (∑' j, |c j|))
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (hc.le_tsum i fun j _ => abs_nonneg _) (abs_nonneg _)

theorem cis_lin {c : ι → ℝ} (hc : Summable fun i => |c i|) :
    ∫ ξ, Complex.exp ((lin c ξ : ℂ) * I) ∂coef ι = Complex.exp (-((∑' i, c i ^ 2 : ℝ) : ℂ) / 2) := by
  have h1 : Tendsto (fun s : Finset ι => ∫ ξ, Complex.exp (((∑ i ∈ s, ξ i * c i : ℝ) : ℂ) * I) ∂coef ι) atTop
      (𝓝 (∫ ξ, Complex.exp ((lin c ξ : ℂ) * I) ∂coef ι)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun s => ?_) (Eventually.of_forall fun s => Eventually.of_forall fun ξ => ?_)
      (integrable_const _) ?_
    · exact (by fun_prop : Measurable fun ξ : ι → ℝ =>
        Complex.exp (((∑ i ∈ s, ξ i * c i : ℝ) : ℂ) * I)).aestronglyMeasurable
    · rw [Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [ae_hasSum_lin hc] with ξ hξ
      have hco : Continuous fun x : ℝ => Complex.exp ((x : ℂ) * I) := by fun_prop
      exact (hco.tendsto _).comp (tendsto_of_hasSum hξ)
  have h2 : Tendsto (fun s : Finset ι => Complex.exp (-((∑ i ∈ s, c i ^ 2 : ℝ) : ℂ) / 2)) atTop
      (𝓝 (Complex.exp (-((∑' i, c i ^ 2 : ℝ) : ℂ) / 2))) := by
    have hco : Continuous fun x : ℝ => Complex.exp (-(x : ℂ) / 2) := by fun_prop
    exact (hco.tendsto _).comp (tendsto_of_hasSum (summable_sq_of_abs hc).hasSum)
  simp_rw [cis_finset] at h1
  exact tendsto_nhds_unique h1 h2

/-- The exponential moments of a linear combination. -/
theorem exp_lin {c : ι → ℝ} (hc : Summable fun i => |c i|) (t : ℝ) :
    ∫⁻ ξ, ENNReal.ofReal (Real.exp (t * lin c ξ)) ∂coef ι =
      ENNReal.ofReal (Real.exp (t ^ 2 / 2 * ∑' i, c i ^ 2)) := by
  have hm := aemeasurable_lin hc
  have hv0 : 0 ≤ ∑' i, c i ^ 2 := tsum_nonneg fun i => sq_nonneg _
  have hlaw : (coef ι).map (lin c) = gaussianReal 0 (∑' i, c i ^ 2).toNNReal := by
    have : IsProbabilityMeasure ((coef ι).map (lin c)) := (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
    refine Measure.ext_of_charFun (funext fun u => ?_)
    rw [charFun_apply_real, integral_map hm
      (by fun_prop : Measurable fun x : ℝ => Complex.exp ((u : ℂ) * (x : ℂ) * I)).aestronglyMeasurable,
      charFun_gaussianReal]
    have hcu : Summable fun i => |u * c i| := (hc.mul_left |u|).congr fun i => (abs_mul _ _).symm
    have h1 : ∫ ξ, Complex.exp ((u : ℂ) * (lin c ξ : ℂ) * I) ∂coef ι =
        ∫ ξ, Complex.exp ((lin (fun i => u * c i) ξ : ℂ) * I) ∂coef ι := by
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      have : lin (fun i => u * c i) ξ = u * lin c ξ := by
        unfold lin
        rw [← tsum_mul_left]
        exact tsum_congr fun i => by ring
      simp only [this]
      push_cast
      ring_nf
    rw [h1, cis_lin hcu]
    congr 1
    have e : ∑' i, (u * c i) ^ 2 = u ^ 2 * ∑' i, c i ^ 2 := by
      rw [← tsum_mul_left]
      exact tsum_congr fun i => by ring
    rw [e, Real.coe_toNNReal _ hv0]
    push_cast
    ring
  have hmg : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (t * x)) := by fun_prop
  have h2 : ∫⁻ ξ, ENNReal.ofReal (Real.exp (t * lin c ξ)) ∂coef ι =
      ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(coef ι).map (lin c) :=
    (lintegral_map' hmg.aemeasurable hm).symm
  rw [h2, hlaw, ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal t)
    (Eventually.of_forall fun x => (Real.exp_pos _).le)]
  have h3 := congrFun (mgf_id_gaussianReal (μ := 0) (v := (∑' i, c i ^ 2).toNNReal)) t
  simp only [mgf, id] at h3
  rw [h3, Real.coe_toNNReal _ hv0]
  congr 2
  ring

/-! ## The series -/

/-- `∑ ξ_i v_i(z)`, zero where the bound diverges. -/
def ser (a : ι → ℝ) (v : ι → ℂ → ℝ) (ξ : ι → ℝ) (z : ℂ) : ℝ :=
  open Classical in if Summable (fun i => |ξ i| * a i) then ∑' i, ξ i * v i z else 0

/-- A family of continuous functions with summable bounds. -/
structure Bounded (a : ι → ℝ) (v : ι → ℂ → ℝ) : Prop where
  cont : ∀ i, Continuous (v i)
  le : ∀ i z, |v i z| ≤ a i
  sum : Summable a

variable {a : ι → ℝ} {v : ι → ℂ → ℝ}

theorem Bounded.nonneg (h : Bounded a v) (i : ι) : 0 ≤ a i := (abs_nonneg _).trans (h.le i 0)

theorem Bounded.term_le (h : Bounded a v) (ξ : ι → ℝ) (i : ι) (z : ℂ) : ‖ξ i * v i z‖ ≤ |ξ i| * a i := by
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (h.le i z) (abs_nonneg _)

theorem Bounded.hasSum (h : Bounded a v) {ξ : ι → ℝ} (hξ : Summable fun i => |ξ i| * a i) (z : ℂ) :
    HasSum (fun i => ξ i * v i z) (ser a v ξ z) := by
  rw [ser, if_pos hξ]
  exact (Summable.of_norm_bounded hξ fun i => h.term_le ξ i z).hasSum

theorem Bounded.continuous (h : Bounded a v) (ξ : ι → ℝ) : Continuous (ser a v ξ) := by
  by_cases hξ : Summable fun i => |ξ i| * a i
  · rw [show ser a v ξ = fun z => ∑' i, ξ i * v i z from funext fun z => by rw [ser, if_pos hξ]]
    exact continuous_tsum (fun i => continuous_const.mul (h.cont i)) hξ fun i z => h.term_le ξ i z
  · rw [show ser a v ξ = fun _ => (0 : ℝ) from funext fun z => by rw [ser, if_neg hξ]]
    exact continuous_const

attribute [local irreducible] ser

theorem Bounded.joint (h : Bounded a v) : Measurable fun p : (ι → ℝ) × ℂ => ser a v p.1 p.2 := by
  set S : Set ((ι → ℝ) × ℂ) := {p | Summable fun i => |p.1 i| * a i} with hS
  have hco : ∀ i, Measurable fun p : (ι → ℝ) × ℂ => p.1 i := fun i => (measurable_pi_apply i).comp measurable_fst
  have hE : MeasurableSet S := by
    have e : S = {p | ∑' i, ENNReal.ofReal (|p.1 i| * a i) < ∞} := by
      ext p
      have h0 : ∀ i, 0 ≤ |p.1 i| * a i := fun i => mul_nonneg (abs_nonneg _) (h.nonneg i)
      constructor
      · intro hξ
        show _ < ∞
        rw [← ENNReal.ofReal_tsum_of_nonneg h0 hξ]
        exact ENNReal.ofReal_lt_top
      · intro hξ
        exact (ENNReal.summable_toReal hξ.ne).congr fun i => ENNReal.toReal_ofReal (h0 i)
    rw [e]
    exact measurableSet_lt (Measurable.ennreal_tsum fun i =>
      (((hco i).abs).mul_const _).ennreal_ofReal) measurable_const
  classical
  have hm : ∀ s : Finset ι, Measurable (S.indicator fun p => ∑ i ∈ s, p.1 i * v i p.2) := fun s =>
    (Finset.measurable_sum s fun i _ => (hco i).mul ((h.cont i).measurable.comp measurable_snd)).indicator hE
  have ht : Tendsto (fun s : Finset ι => S.indicator fun p => ∑ i ∈ s, p.1 i * v i p.2) atTop
      (𝓝 fun p : (ι → ℝ) × ℂ => ser a v p.1 p.2) := by
    refine tendsto_pi_nhds.2 fun p => ?_
    by_cases hp : p ∈ S
    · simp only [indicator_of_mem hp]
      exact tendsto_of_hasSum (h.hasSum hp p.2)
    · simp only [indicator_of_notMem hp]
      have e : ser a v p.1 p.2 = 0 := by
        unfold ser
        exact if_neg hp
      rw [e]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable' atTop hm ht

theorem Bounded.measurable (h : Bounded a v) (z : ℂ) : Measurable fun ξ => ser a v ξ z :=
  h.joint.comp (measurable_id.prodMk measurable_const : Measurable fun ξ : ι → ℝ => (ξ, z))

theorem Bounded.abs_at (h : Bounded a v) (x : ℂ) : Summable fun i => |v i x| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => h.le i x) h.sum

theorem Bounded.exp (h : Bounded a v) (t : ℝ) (x : ℂ) :
    ∫⁻ ξ, ENNReal.ofReal (Real.exp (t * ser a v ξ x)) ∂coef ι =
      ENNReal.ofReal (Real.exp (t ^ 2 / 2 * ∑' i, v i x ^ 2)) := by
  rw [← exp_lin (h.abs_at x) t]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_summable h.nonneg h.sum] with ξ hξ
  rw [ser, if_pos hξ]
  rfl

/-- The covariance of the series. -/
def cov (v : ι → ℂ → ℝ) (z w : ℂ) : ℝ := ∑' i, v i z * v i w

theorem Bounded.cis (h : Bounded a v) {φ : ℂ → ℝ} (hφ : Integrable φ) :
    ∫ ξ, Complex.exp (((∫ z, ser a v ξ z * φ z : ℝ) : ℂ) * I) ∂coef ι =
      Complex.exp (-((∫ z, ∫ w, cov v z w * φ z * φ w : ℝ) : ℂ) / 2) := by
  set c : ι → ℝ := fun i => ∫ z, v i z * φ z with hc
  have hvφ : ∀ i, Integrable fun z => v i z * φ z := fun i =>
    hφ.bdd_mul (h.cont i).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact h.le i z)
  have hcle : ∀ i, |c i| ≤ a i * ∫ z, |φ z| := by
    intro i
    rw [← integral_const_mul]
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hφ.abs.const_mul _) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (h.le i z) (abs_nonneg _)
  have hcs : Summable fun i => |c i| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hcle (h.sum.mul_right _)
  have h1 : (fun ξ => Complex.exp (((∫ z, ser a v ξ z * φ z : ℝ) : ℂ) * I)) =ᵐ[coef ι]
      fun ξ => Complex.exp ((lin c ξ : ℂ) * I) := by
    filter_upwards [ae_summable h.nonneg h.sum] with ξ hξ
    have h2 : HasSum (fun i => ∫ z, (ξ i * v i z) * φ z) (∫ z, ser a v ξ z * φ z) := by
      refine hasSum_integral_of_dominated_convergence (fun i z => (|ξ i| * a i) * |φ z|) (fun i => ?_)
        (fun i => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => hξ.mul_right _) ?_
        (Eventually.of_forall fun z => (h.hasSum hξ z).mul_right _)
      · exact ((h.cont i).aestronglyMeasurable.const_mul _).mul hφ.aestronglyMeasurable
      · rw [norm_mul, Real.norm_eq_abs (φ z)]
        exact mul_le_mul_of_nonneg_right (h.term_le ξ i z) (abs_nonneg _)
      · simp_rw [tsum_mul_right]
        exact hφ.abs.const_mul _
    have h3 : (∫ z, ser a v ξ z * φ z) = lin c ξ := by
      rw [lin, ← h2.tsum_eq]
      refine tsum_congr fun i => ?_
      rw [hc]
      dsimp only
      rw [← integral_const_mul]
      simp only [mul_assoc]
    simp only [h3]
  rw [integral_congr_ae h1, cis_lin hcs]
  have h4 : (∫ z, ∫ w, cov v z w * φ z * φ w) = ∑' i, c i ^ 2 := by
    have h5 : ∀ z, HasSum (fun i => (v i z * φ z) * c i) (∫ w, cov v z w * φ z * φ w) := by
      intro z
      have h6 : HasSum (fun i => ∫ w, (v i z * v i w) * φ z * φ w) (∫ w, cov v z w * φ z * φ w) := by
        refine hasSum_integral_of_dominated_convergence (fun i w => (a i * a i) * |φ z| * |φ w|) (fun i => ?_)
          (fun i => Eventually.of_forall fun w => ?_) (Eventually.of_forall fun w => ?_) ?_
          (Eventually.of_forall fun w => ?_)
        · exact (((h.cont i).aestronglyMeasurable.const_mul _).mul_const _).mul hφ.aestronglyMeasurable
        · rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs (φ z), Real.norm_eq_abs (φ w),
            Real.norm_eq_abs, Real.norm_eq_abs]
          have := h.nonneg i
          gcongr
          · exact h.le i z
          · exact h.le i w
        · have : Summable fun i => a i * a i := (summable_sq_of_abs
            (h.sum.congr fun i => (abs_of_nonneg (h.nonneg i)).symm)).congr fun i => sq (a i)
          exact (this.mul_right _).mul_right _
        · simp_rw [tsum_mul_right]
          exact hφ.abs.const_mul _
        · have : Summable fun i => v i z * v i w := by
            have h8 : Summable fun i => a i * a i := (summable_sq_of_abs
              (h.sum.congr fun i => (abs_of_nonneg (h.nonneg i)).symm)).congr fun i => sq (a i)
            refine Summable.of_norm_bounded h8 fun i => ?_
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul (h.le i z) (h.le i w) (abs_nonneg _) (h.nonneg i)
          exact (this.hasSum.mul_right _).mul_right _
      refine h6.congr_fun fun i => ?_
      rw [hc]
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      ring
    have h7 : HasSum (fun i => ∫ z, (v i z * φ z) * c i) (∫ z, ∫ w, cov v z w * φ z * φ w) := by
      refine hasSum_integral_of_dominated_convergence (fun i z => (a i * (a i * ∫ w, |φ w|)) * |φ z|)
        (fun i => ?_) (fun i => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_) ?_
        (Eventually.of_forall h5)
      · exact ((h.cont i).aestronglyMeasurable.mul hφ.aestronglyMeasurable).mul_const _
      · rw [norm_mul, norm_mul, Real.norm_eq_abs (v i z), Real.norm_eq_abs (φ z), Real.norm_eq_abs (c i)]
        have := h.nonneg i
        calc |v i z| * |φ z| * |c i| ≤ a i * |φ z| * (a i * ∫ w, |φ w|) := by
              gcongr
              · exact h.le i z
              · exact hcle i
          _ = _ := by ring
      · have : Summable fun i => a i * a i := (summable_sq_of_abs
          (h.sum.congr fun i => (abs_of_nonneg (h.nonneg i)).symm)).congr fun i => sq (a i)
        exact ((this.mul_right (∫ w, |φ w|)).congr fun i => by ring).mul_right _
      · simp_rw [tsum_mul_right]
        exact hφ.abs.const_mul _
    rw [← h7.tsum_eq]
    refine tsum_congr fun i => ?_
    rw [integral_mul_const, sq]
  rw [h4]

end MoT.N14.Cov
