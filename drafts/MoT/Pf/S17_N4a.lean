import MoT.Anc3Test
import LQGMetric.Field.ExistGFF
import LQGMetric.Field.CircleAvgAffine
import LQGMetric.Field.GFFInvariance
import LQGMetric.Field.CircleAvgRate
import LQGMetric.Field.CircleAvgBridge
import LQGMetric.Field.CircleAvgKolm
import LQGMetric.Field.Measurable
import LQGMetric.Field.MeasurableAvg
import QuantumZipper.Proofs.GFF.CircleMeanValue
import QuantumZipper.Proofs.GFF.CoordRegHarm
import QuantumZipper.Proofs.GFF.K3.GreenLower3
import InteractingSLE.GFF.PushforwardLaw

/-! # The plane field pinned on the unit circle is the normalized whole-plane field

The kernel of the unit circle pin is `-log|z-w| + log⁺|z| + log⁺|w|`; the whole-plane field
normalized by `h_1(0) = 0` has this covariance on all tests. So `gaussField ⊤` of this kernel is its law,
the class of the pin is met, and the law is invariant under translations after a new normalization. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric LQGMetric.CircleAvg
open scoped NNReal ENNReal Real Classical Convolution

namespace MoT.Pf.S17_N4

/-- The pinned plane kernel of the unit circle. -/
def K : ℂ → ℂ → ℝ := S03F1.pinKer S03F1.kerC S03F1.circ

/-- `log⁺|z|`. -/
def logPl (z : ℂ) : ℝ := Real.log (max ‖z‖ 1)

lemma lp_nonneg (z : ℂ) : 0 ≤ logPl z := Real.log_nonneg (le_max_right _ _)

lemma continuous_lp : Continuous logPl :=
  Continuous.log (continuous_norm.max continuous_const) fun _ =>
    (zero_lt_one.trans_le (le_max_right _ _)).ne'

lemma circLog_one (u : ℂ) : circLog 0 1 u = logPl u := circLog_zero_one u

/-! ## The pin -/

lemma prob_circ : IsProbabilityMeasure S03F1.circ :=
  QuantumZipper.isProbabilityMeasure_circleUnif 0 1

lemma int_kerC_circ (z : ℂ) : Integrable (S03F1.kerC z) S03F1.circ := by
  have := (QuantumZipper.CircleMV.integrable_log_norm_sub_circleUnif 0 z 1).neg
  refine this.congr (ae_of_all _ fun w => ?_)
  simp [S03F1.kerC, norm_sub_rev]

lemma pot_circ (z : ℂ) : S03F1.pot S03F1.kerC S03F1.circ z = -logPl z := by
  have hm : Measurable fun w : ℂ => Real.log ‖w - z‖ :=
    Real.measurable_log.comp (measurable_id.sub_const z).norm
  have h1 : S03F1.pot S03F1.kerC S03F1.circ z = -∫ w, Real.log ‖w - z‖ ∂S03F1.circ := by
    unfold S03F1.pot S03F1.kerC
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun w => by simp [norm_sub_rev])
  rw [h1, S03F1.circ, QuantumZipper.CoordReg.integral_circleUnif_eq_circleAverage hm,
    ← circLog_one]
  rfl

lemma integral_lp_circ : ∫ u, logPl u ∂S03F1.circ = 0 := by
  rw [S03F1.circ,
    QuantumZipper.CoordReg.integral_circleUnif_eq_circleAverage continuous_lp.measurable]
  have : Real.circleAverage logPl 0 1 = Real.circleAverage (fun _ => (0 : ℝ)) 0 1 := by
    refine Real.circleAverage_congr_sphere fun u hu => ?_
    have : ‖u‖ = 1 := by simpa using hu
    simp [logPl, this]
  rw [this, Real.circleAverage_const]

lemma K_eq (z w : ℂ) : K z w = -Real.log ‖z - w‖ + logPl z + logPl w := by
  unfold K S03F1.pinKer
  have : (fun u => S03F1.pot S03F1.kerC S03F1.circ u) = fun u => -logPl u := funext pot_circ
  rw [this, integral_neg, integral_lp_circ, pot_circ, pot_circ]
  unfold S03F1.kerC; ring

lemma isPin_circ : S03F1.IsPin ⊤ S03F1.circ := by
  have := prob_circ
  refine ⟨prob_circ, ⟨1, ?_⟩, ae_of_all _ fun w => ?_, int_kerC_circ, ?_⟩
  · have hs : MeasurableSet {w : ℂ | ‖w‖ ≤ 1} := measurableSet_le measurable_norm measurable_const
    unfold S03F1.circ QuantumZipper.circleUnif
    refine Measure.ae_smul_measure ?_ _
    rw [ae_map_iff (measurable_circleMap _ _).aemeasurable hs]
    exact ae_of_all _ fun θ => by simp [norm_circleMap_zero]
  · exact subset_closure (mem_univ _)
  · have : S03F1.pot S03F1.kerC S03F1.circ = fun z => -logPl z := funext pot_circ
    rw [this]; exact continuous_lp.neg

/-! ## The logarithmic energy -/

lemma continuous_conv_log {a : ℂ → ℝ} (ha : Continuous a) (hc : HasCompactSupport a) {l : ℂ → ℝ}
    (hl : LocallyIntegrable l volume) : Continuous fun x => ∫ y, l (x - y) * a y := by
  have h := hc.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) ha hl
  refine h.congr fun x => ?_
  rw [convolution_def]
  exact integral_congr_ae (ae_of_all _ fun y => by simp [mul_comm])

lemma integrable_logK (φ ψ : TestC) :
    Integrable (fun p : ℂ × ℂ => φ p.1 * (-Real.log ‖p.1 - p.2‖) * ψ p.2) (volume.prod volume) := by
  have hl : LocallyIntegrable (fun v : ℂ => |Real.log ‖v‖|) volume := by
    rw [locallyIntegrable_iff]
    exact fun k hk =>
      (locallyIntegrable_iff.1 QuantumZipper.K3.locallyIntegrable_log_norm k hk).abs
  have hm : AEStronglyMeasurable (fun p : ℂ × ℂ => φ p.1 * (-Real.log ‖p.1 - p.2‖) * ψ p.2)
      (volume.prod volume) := by
    have h1 : Measurable fun p : ℂ × ℂ => φ p.1 := φ.continuous.measurable.comp measurable_fst
    have h2 : Measurable fun p : ℂ × ℂ => ψ p.2 := ψ.continuous.measurable.comp measurable_snd
    have h3 : Measurable fun p : ℂ × ℂ => -Real.log ‖p.1 - p.2‖ :=
      (Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm).neg
    exact ((h1.mul h3).mul h2).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  refine ⟨ae_of_all _ fun x => ?_, ?_⟩
  · refine ((integrable_log_mul_test ψ x).const_mul (φ x)).congr (ae_of_all _ fun y => ?_)
    ring
  · have hI : Continuous fun x => ∫ y, |Real.log ‖x - y‖| * |ψ y| :=
      continuous_conv_log (a := fun y => |ψ y|) ψ.continuous.abs
        (ψ.hasCompactSupport.comp_left (g := abs) abs_zero) hl
    have : Integrable fun x => |φ x| * ∫ y, |Real.log ‖x - y‖| * |ψ y| :=
      (φ.continuous.abs.mul hI).integrable_of_hasCompactSupport
        (φ.hasCompactSupport.comp_left (g := abs) abs_zero).mul_right
    refine this.congr (ae_of_all _ fun x => ?_)
    show |φ x| * _ = ∫ y, ‖φ x * (-Real.log ‖x - y‖) * ψ y‖
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_neg]
    ring

lemma logCov_symm (φ ψ : TestC) : logCov φ ψ = logCov ψ φ := by
  unfold logCov
  rw [integral_integral_swap (integrable_logK φ ψ)]
  refine integral_congr_ae (ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun x => ?_))
  simp only [norm_sub_rev x y]; ring

lemma integrable_mul_logPot (φ ψ : TestC) : Integrable fun x => φ x * logPot ψ x := by
  refine (integrable_logK φ ψ).integral_prod_left.congr (ae_of_all _ fun x => ?_)
  show ∫ y, φ x * (-Real.log ‖x - y‖) * ψ y = _
  show _ = φ x * ∫ y, -Real.log ‖x - y‖ * ψ y
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y => by ring)

lemma integrable_lp_mul (φ : TestC) : Integrable fun x => logPl x * φ x :=
  (continuous_lp.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left

/-- The variance of the pairing with `φ` of the pinned field. -/
def vr (φ : TestC) : ℝ := ∫ z, ∫ w, K z w * φ z * φ w

lemma vr_eq (φ : TestC) : vr φ = logCov φ φ + 2 * (∫ x, φ x) * ∫ x, logPl x * φ x := by
  set a := ∫ x, φ x with ha
  set b := ∫ x, logPl x * φ x with hb
  have inner : ∀ z, ∫ w, K z w * φ z * φ w = φ z * logPot φ z + logPl z * φ z * a + φ z * b := by
    intro z
    have h1 : Integrable fun w => φ z * (-Real.log ‖z - w‖ * φ w) :=
      (integrable_log_mul_test φ z).const_mul (φ z)
    have h2 : Integrable fun w => logPl z * φ z * φ w := (integrable_testC φ).const_mul _
    have h3 : Integrable fun w => φ z * (logPl w * φ w) := (integrable_lp_mul φ).const_mul _
    have e : (fun w => K z w * φ z * φ w) = fun w =>
        φ z * (-Real.log ‖z - w‖ * φ w) + logPl z * φ z * φ w + φ z * (logPl w * φ w) := by
      funext w; rw [K_eq]; ring
    rw [e, integral_add (h1.fun_add h2) h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
      integral_const_mul]
    rfl
  have h1 := integrable_mul_logPot φ φ
  have h2 : Integrable fun z => logPl z * φ z * a := (integrable_lp_mul φ).mul_const _
  have h3 : Integrable fun z => φ z * b := (integrable_testC φ).mul_const _
  unfold vr
  simp_rw [inner]
  rw [integral_add (by exact h1.add h2) h3, integral_add h1 h2, integral_mul_const,
    integral_mul_const, logCov_eq_integral_logPot, ← ha, ← hb]
  ring

/-! ## The unit circle bumps -/

/-- Smooth probability densities near the unit circle. -/
def Φ (n : ℕ) : TestC := circBump n 0 1

lemma Φ_nonneg (n : ℕ) (y : ℂ) : 0 ≤ Φ n y := circBump_nonneg n 0 1 y

lemma integral_Φ (n : ℕ) : ∫ y, Φ n y = 1 := integral_circBump n 0 1

lemma abs_logPot_Φ (n : ℕ) (x : ℂ) : |logPot (Φ n) x + logPl x| ≤ (2 : ℝ)⁻¹ ^ n := by
  have h := abs_integral_bump_circLog_sub_le one_pos n 0 x
  rw [div_one, circLog_one] at h
  have e : logPot (Φ n) x = -∫ t, bumpTest n 0 t * circLog 0 1 (x - t) :=
    logPot_circBump n 0 1 x
  rw [e, ← abs_neg]
  convert h using 2
  ring

lemma lp_le_of_Φ_ne (n : ℕ) {y : ℂ} (hy : Φ n y ≠ 0) : logPl y ≤ (2 : ℝ)⁻¹ ^ n := by
  have hlt : ‖y‖ < 1 + (2 : ℝ)⁻¹ ^ n := by
    by_contra hc
    push Not at hc
    refine hy ?_
    have e : Φ n y = Real.circleAverage (fun x => bumpTest n x y) 0 1 := circBump_apply n 0 1 y
    have : Real.circleAverage (fun x => bumpTest n x y) 0 1 =
        Real.circleAverage (fun _ => (0 : ℝ)) 0 1 := by
      refine Real.circleAverage_congr_sphere fun x hx => ?_
      have hx1 : ‖x‖ = 1 := by simpa using hx
      refine bumpTest_eq_zero_of_le n ?_
      have := norm_sub_norm_le y x
      rw [dist_eq_norm]; linarith
    rw [e, this, Real.circleAverage_const]
  have h0 : (0 : ℝ) < max ‖y‖ 1 := zero_lt_one.trans_le (le_max_right _ _)
  have h1 : max ‖y‖ 1 ≤ 1 + (2 : ℝ)⁻¹ ^ n :=
    max_le hlt.le (le_add_of_nonneg_right (by positivity))
  have := Real.log_le_sub_one_of_pos h0
  unfold logPl; linarith

lemma tendsto_pow_half : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma tendsto_logCov_Φ_right (φ : TestC) :
    Tendsto (fun n => logCov φ (Φ n)) atTop (𝓝 (-∫ x, logPl x * φ x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n => (2 : ℝ)⁻¹ ^ n * ∫ x, |φ x|) (fun n => norm_nonneg _)
    (fun n => ?_) (by simpa using tendsto_pow_half.mul_const (∫ x, |φ x|))
  have e : logCov φ (Φ n) - (-∫ x, logPl x * φ x) = ∫ x, φ x * (logPot (Φ n) x + logPl x) := by
    rw [sub_neg_eq_add, logCov_eq_integral_logPot,
      ← integral_add (integrable_mul_logPot φ (Φ n)) (integrable_lp_mul φ)]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have hi : Integrable fun x => (2 : ℝ)⁻¹ ^ n * |φ x| := (integrable_testC φ).abs.const_mul _
  rw [e, ← integral_const_mul]
  refine norm_integral_le_of_norm_le hi (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_logPot_Φ n x) (abs_nonneg _)

lemma tendsto_logCov_Φ_Φ : Tendsto (fun n => logCov (Φ n) (Φ n)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun n => (2 : ℝ)⁻¹ ^ n + (2 : ℝ)⁻¹ ^ n) (fun n => ?_)
    (by simpa using tendsto_pow_half.add tendsto_pow_half)
  have e : logCov (Φ n) (Φ n) =
      ∫ x, (Φ n x * (logPot (Φ n) x + logPl x) - Φ n x * logPl x) := by
    rw [logCov_eq_integral_logPot]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have hi : Integrable fun x => Φ n x * ((2 : ℝ)⁻¹ ^ n + (2 : ℝ)⁻¹ ^ n) :=
    (integrable_testC (Φ n)).mul_const _
  have hv : ∫ x, Φ n x * ((2 : ℝ)⁻¹ ^ n + (2 : ℝ)⁻¹ ^ n) = (2 : ℝ)⁻¹ ^ n + (2 : ℝ)⁻¹ ^ n := by
    rw [integral_mul_const, integral_Φ, one_mul]
  rw [e, ← hv]
  refine norm_integral_le_of_norm_le hi (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (Φ_nonneg n x)]
  rcases eq_or_ne (Φ n x) 0 with h0 | h0
  · simp [h0]
  refine mul_le_mul_of_nonneg_left ?_ (Φ_nonneg n x)
  refine (abs_sub _ _).trans (add_le_add (abs_logPot_Φ n x) ?_)
  rw [abs_of_nonneg (lp_nonneg x)]
  exact lp_le_of_Φ_ne n h0

/-! ## The law -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC}

lemma measurable_cisEval (φ : TestC) : Measurable fun g : DistC => cis (g φ) := by
  unfold cis
  exact Complex.measurable_exp.comp
    ((Complex.measurable_ofReal.comp (measurable_distOn_apply φ)).mul_const _)

omit [IsProbabilityMeasure P] in
lemma char_meanZero (hh : IsWholePlaneGFF h P) (ψ : TestC) (h0 : ∫ x, ψ x = 0) :
    ∫ ω, cis (h ω ψ) ∂P = Complex.exp (-(logCov ψ ψ : ℂ) / 2) := by
  set X : Ω → ℝ := fun ω => h ω ψ with hX
  have hXm : Measurable X := (measurable_distOn_apply ψ).comp hh.measurable
  have hG : HasGaussianLaw X P := hh.gaussian.hasGaussianLaw_eval (⟨ψ, h0⟩ : TestC0)
  have hmean : ∫ ω, X ω ∂P = 0 := hh.centered ⟨ψ, h0⟩
  have hvar : Var[X; P] = logCov ψ ψ := by
    rw [← covariance_self hXm.aemeasurable]
    exact hh.covariance_eq ⟨ψ, h0⟩ ⟨ψ, h0⟩
  have hv0 : 0 ≤ logCov ψ ψ := hvar ▸ variance_nonneg _ _
  have := hG.isGaussian_map
  have hlaw : P.map X = gaussianReal 0 (logCov ψ ψ).toNNReal := by
    rw [IsGaussian.eq_gaussianReal (P.map X), integral_map hXm.aemeasurable (by fun_prop),
      variance_map (by fun_prop) hXm.aemeasurable]
    simp only [id_eq, Function.id_comp]
    rw [hmean, hvar]
    exact this
  have h1 : charFun (P.map X) 1 = ∫ ω, cis (X ω) ∂P := by
    rw [charFun_apply_real, integral_map hXm.aemeasurable (by fun_prop)]
    simp [cis]
  rw [show (fun ω => cis (h ω ψ)) = fun ω => cis (X ω) from rfl, ← h1, hlaw,
    charFun_gaussianReal]
  congr 1
  rw [Real.coe_toNNReal _ hv0]
  push_cast
  ring

omit [IsProbabilityMeasure P] in
lemma ae_tendsto_eval_Φ (hh : IsNormalizedWPGFF h P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => h ω (Φ n)) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_mollAvg hh.1 0 one_pos, hh.2] with ω ⟨a, ha⟩ h0
  have : circleAvg (h ω) 1 0 = a := by
    rw [circleAvg_eq_limUnder]; exact ha.limUnder_eq
  rw [h0] at this
  subst this
  exact ha.congr fun n => circleAverage_pairing (h ω) n 0 1

lemma char_norm (hh : IsNormalizedWPGFF h P) (φ : TestC) :
    ∫ ω, cis (h ω φ) ∂P = Complex.exp (-(vr φ : ℂ) / 2) := by
  set a := ∫ x, φ x with ha
  set b := ∫ x, logPl x * φ x with hb
  set ψ : ℕ → TestC := fun n => φ - a • Φ n with hψ
  have happ : ∀ n x, ψ n x = φ x - a * Φ n x := fun n x => rfl
  have h0 : ∀ n, ∫ x, ψ n x = 0 := by
    intro n
    simp_rw [happ]
    rw [integral_sub (integrable_testC _) ((integrable_testC _).const_mul _),
      integral_const_mul, integral_Φ]
    simp [a]
  have hlim : Tendsto (fun n => ∫ ω, cis (h ω (ψ n)) ∂P) atTop (𝓝 (∫ ω, cis (h ω φ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((measurable_cisEval (ψ n)).comp hh.1.measurable).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) ?_
    · simp only [cis, Complex.norm_exp_ofReal_mul_I]; exact le_rfl
    filter_upwards [ae_tendsto_eval_Φ hh] with ω hω
    have e : ∀ n, h ω (ψ n) = h ω φ - a * h ω (Φ n) := fun n => by
      simp only [ψ, map_sub, map_smul, smul_eq_mul]
    have : Tendsto (fun n => h ω (ψ n)) atTop (𝓝 (h ω φ)) := by
      simp_rw [e]
      simpa using tendsto_const_nhds.sub (hω.const_mul a)
    have hc : Continuous cis := by unfold cis; fun_prop
    exact (hc.tendsto _).comp this
  have hV : ∀ n, logCov (ψ n) (ψ n) =
      logCov φ φ - 2 * a * logCov φ (Φ n) + a ^ 2 * logCov (Φ n) (Φ n) := by
    intro n
    have e : ∀ χ : TestC, logCov χ (ψ n) = logCov χ φ - a * logCov χ (Φ n) := by
      intro χ
      have hp : ∀ x, logPot (ψ n) x = logPot φ x - a * logPot (Φ n) x := by
        intro x
        unfold logPot
        rw [← integral_const_mul, ← integral_sub (integrable_log_mul_test φ x)
          ((integrable_log_mul_test (Φ n) x).const_mul a)]
        exact integral_congr_ae (ae_of_all _ fun y => by simp only [happ]; ring)
      simp only [logCov_eq_integral_logPot]
      rw [← integral_const_mul, ← integral_sub (integrable_mul_logPot χ φ)
        ((integrable_mul_logPot χ (Φ n)).const_mul a)]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [hp]; ring)
    rw [e, logCov_symm (ψ n) φ, logCov_symm (ψ n) (Φ n), e, e, logCov_symm (Φ n) φ]
    ring
  have hVlim : Tendsto (fun n => logCov (ψ n) (ψ n)) atTop (𝓝 (vr φ)) := by
    simp_rw [hV]
    have := (tendsto_const_nhds (x := logCov φ φ)).sub
      ((tendsto_logCov_Φ_right φ).const_mul (2 * a))
    have := this.add (tendsto_logCov_Φ_Φ.const_mul (a ^ 2))
    have e : vr φ = logCov φ φ - 2 * a * (-b) + a ^ 2 * 0 := by
      rw [vr_eq, ← ha, ← hb]; ring
    rw [e]; exact this
  have h2 : Tendsto (fun n => ∫ ω, cis (h ω (ψ n)) ∂P) atTop
      (𝓝 (Complex.exp (-(vr φ : ℂ) / 2))) := by
    simp_rw [char_meanZero hh.1 _ (h0 _)]
    have hc : Continuous fun v : ℝ => Complex.exp (-(v : ℂ) / 2) := by fun_prop
    exact (hc.tendsto _).comp hVlim
  exact tendsto_nhds_unique hlim h2

lemma isGaussField_norm (hh : IsNormalizedWPGFF h P) : IsGaussField ⊤ K (P.map h) := by
  refine ⟨(Measure.isProbabilityMeasure_map_iff hh.1.measurable.aemeasurable).2 inferInstance, fun φ => ?_⟩
  rw [integral_map hh.1.measurable.aemeasurable (measurable_cisEval φ).aestronglyMeasurable,
    char_norm hh φ]
  unfold charGaussian vr
  congr 1
  push_cast
  ring

/-- `gaussField` of the pinned kernel is the law of every normalized whole-plane field. -/
theorem gaussField_eq (hh : IsNormalizedWPGFF h P) : gaussField ⊤ K = P.map h := by
  have h1 : IsGaussField ⊤ K (gaussField ⊤ K) := gaussField_spec ⟨_, isGaussField_norm hh⟩
  have h2 := isGaussField_norm hh
  have := h1.1
  have := h2.1
  refine InteractingSLE.RandomTest.ext_of_integral_cexp_rat fun s c => ?_
  have e : ∀ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) = cis x := fun x => by
    rw [cis, mul_comm]
  simp only [e]
  exact (h1.2 _).trans (h2.2 _).symm

/-- The new normalization after a translation by `z`. -/
def turn (z : ℂ) (g : DistC) : DistC := addConst (affineComp 1 z g) (-circleAvg g 1 z)

lemma measurable_turn (z : ℂ) : Measurable (turn z) := by
  refine measurable_distOn_iff.2 fun φ => ?_
  have e : (fun g : DistC => turn z g φ) =
      fun g => affineComp 1 z g φ + (∫ x, φ x) * (-circleAvg g 1 z) := by
    funext g; exact GFFInv.addConst_apply _ _ _
  rw [e]
  exact ((measurable_distOn_apply φ).comp (measurable_affineComp 1 z)).add
    ((measurable_circleAvg_left 1 z).neg.const_mul _)

/-- The law of the pinned field does not change under a translation with new normalization. -/
theorem map_turn (z : ℂ) : (gaussField ⊤ K).map (turn z) = gaussField ⊤ K := by
  obtain ⟨Ω, _, P, hP, h, hh⟩ := GFFExist.exists_normalizedWPGFF
  rw [gaussField_eq hh, Measure.map_map (measurable_turn z) hh.1.measurable]
  exact map_affine_sub_circleAvg hh one_pos z

lemma isGauss_K : IsGaussField ⊤ K (gaussField ⊤ K) := by
  obtain ⟨Ω, _, P, hP, h, hh⟩ := GFFExist.exists_normalizedWPGFF
  rw [gaussField_eq hh]; exact isGaussField_norm hh

end MoT.Pf.S17_N4
