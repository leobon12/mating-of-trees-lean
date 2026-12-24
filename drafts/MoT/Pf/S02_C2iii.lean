import MoT.Pf.S02_C2i
import MoT.Pf.S02_C2ii
import InteractingSLE.Foundations.Brownian.Existence
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

/-!
# Number 2.C2 (iii): the kernel series has the values of the killed motion; identification

* The kernel integrates each test function of (ii) to the same value as the killed motion.
* The test functions separate finite measures on the open sector.
* Hence the kernel is nonnegative and is the density of the killed motion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real BoundedContinuousFunction

namespace MoT.Pf.S02_C2iii

open MoT.Lev InteractingSLE MoT.Pf.S02_C2i MoT.Pf.S02_C2ii

/-! ## The angular integral -/

theorem integral_cos_int {θ : ℝ} (hθ : 0 < θ) (m : ℤ) :
    ∫ ψ in Ioo 0 θ, Real.cos (m * (π / θ) * ψ) = if m = 0 then θ else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hθ.le]
  split_ifs with h
  · simp [h]
  · have hc : (m : ℝ) * (π / θ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast h) (div_ne_zero Real.pi_ne_zero hθ.ne')
    rw [intervalIntegral.integral_comp_mul_left (fun u => Real.cos u) hc, integral_cos]
    have e : (m : ℝ) * (π / θ) * θ = m * π := by field_simp
    rw [e, mul_zero, Real.sin_int_mul_pi, Real.sin_zero, sub_zero, smul_zero]

theorem integral_sin_mul_sin {θ : ℝ} (hθ : 0 < θ) {j k : ℕ} (hk : 1 ≤ k) :
    ∫ ψ in Ioo 0 θ, Real.sin (j * (π / θ) * ψ) * Real.sin (k * (π / θ) * ψ) = if j = k then θ / 2 else 0 := by
  have h : ∀ ψ : ℝ, Real.sin (j * (π / θ) * ψ) * Real.sin (k * (π / θ) * ψ) =
      (Real.cos ((((j : ℤ) - k : ℤ) : ℝ) * (π / θ) * ψ) - Real.cos ((((j : ℤ) + k : ℤ) : ℝ) * (π / θ) * ψ)) / 2 := by
    intro ψ
    have e1 : (((j : ℤ) - k : ℤ) : ℝ) * (π / θ) * ψ = j * (π / θ) * ψ - k * (π / θ) * ψ := by push_cast; ring
    have e2 : (((j : ℤ) + k : ℤ) : ℝ) * (π / θ) * ψ = j * (π / θ) * ψ + k * (π / θ) * ψ := by push_cast; ring
    rw [e1, e2, Real.cos_sub, Real.cos_add]; ring
  have hint : ∀ c : ℝ, IntegrableOn (fun ψ => Real.cos (c * (π / θ) * ψ)) (Ioo 0 θ) := fun c =>
    ((by fun_prop : Continuous fun ψ => Real.cos (c * (π / θ) * ψ)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  simp_rw [h]
  rw [integral_div, integral_sub (hint _) (hint _), integral_cos_int hθ, integral_cos_int hθ,
    if_neg (show (j : ℤ) + k ≠ 0 by omega), sub_zero]
  by_cases hjk : j = k
  · rw [if_pos (show (j : ℤ) - k = 0 by omega), if_pos hjk]
  · rw [if_neg (show (j : ℤ) - k ≠ 0 by omega), if_neg hjk, zero_div]

/-- Only the term of the same frequency survives. -/
theorem integral_series_mul_sin {θ z φ : ℝ} (hθ : θ ∈ Ioo 0 π) (hz : 0 ≤ z) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ψ in Ioo 0 θ, (∑' j : ℕ, besselI (((j : ℝ) + 1) * (π / θ)) z * Real.sin (((j : ℝ) + 1) * (π / θ) * φ) *
        Real.sin (((j : ℝ) + 1) * (π / θ) * ψ)) * Real.sin (k * (π / θ) * ψ) =
      besselI (k * (π / θ)) z * Real.sin (k * (π / θ) * φ) * (θ / 2) := by
  have hp := one_le_expo hθ
  have hp0 : 0 ≤ π / θ := le_trans zero_le_one hp
  set F : ℕ → ℝ → ℝ := fun j ψ => besselI (((j : ℝ) + 1) * (π / θ)) z * Real.sin (((j : ℝ) + 1) * (π / θ) * φ) *
    Real.sin (((j : ℝ) + 1) * (π / θ) * ψ) * Real.sin (k * (π / θ) * ψ) with hF
  have hI : ∀ j : ℕ, 0 ≤ besselI (((j : ℝ) + 1) * (π / θ)) z := fun j =>
    (besselI_bounds (mul_nonneg (by positivity) hp0) hz).2.1
  have hbound : ∀ j ψ, ‖F j ψ‖ ≤ besselI (((j : ℝ) + 1) * (π / θ)) z := fun j ψ => by
    rw [Real.norm_eq_abs, hF, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (abs_term_le
      (mul_nonneg (by positivity) hp0) hz)
  have hint : ∀ j, IntegrableOn (F j) (Ioo 0 θ) := fun j =>
    ((by rw [hF]; fun_prop : Continuous (F j)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hsum : Summable fun j => ∫ ψ in Ioo 0 θ, ‖F j ψ‖ := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _) (fun j => ?_)
      ((summable_besselI hp hz).mul_left θ)
    refine (integral_mono (hint j).norm (integrable_const _) (hbound j)).trans_eq ?_
    rw [setIntegral_const, Real.volume_real_Ioo_of_le hθ.1.le, sub_zero, smul_eq_mul]
  have h1 := integral_tsum_of_summable_integral_norm hint hsum
  simp_rw [← tsum_mul_right]
  refine h1.symm.trans ?_
  have h2 : ∀ j : ℕ, ∫ ψ in Ioo 0 θ, F j ψ = besselI (((j : ℝ) + 1) * (π / θ)) z *
      Real.sin (((j : ℝ) + 1) * (π / θ) * φ) * (if j + 1 = k then θ / 2 else 0) := fun j => by
    have e : ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [← integral_sin_mul_sin hθ.1 (j := j + 1) hk, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ψ => ?_)
    simp only [hF, e]; ring
  have hk1 : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by
    rw [Nat.cast_sub hk]; push_cast; ring
  rw [tsum_congr h2, tsum_eq_single (k - 1) (fun j hj => by rw [if_neg (by omega), mul_zero]),
    if_pos (by omega), hk1]

/-! ## Bounds -/

/-- Gaussian decay of the kernel in the second variable. -/
theorem abs_coneKernel_le_gauss {θ t : ℝ} (hθ : θ ∈ Ioo 0 π) (ht : 0 < t) (x : ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℂ, |coneKernel θ t x y| ≤ K * Real.exp (-(1 / (4 * t)) * ‖y‖ ^ 2) := by
  have hp := one_le_expo hθ
  have hθ0 := hθ.1
  obtain ⟨C, hC0, hC⟩ := tsum_besselI_le hp
  refine ⟨2 / (θ * t) * C * Real.exp (4 * ‖x‖ ^ 2 / t),
    mul_nonneg (mul_nonneg (by positivity) hC0) (Real.exp_pos _).le, fun y => ?_⟩
  set r : ℝ := ‖x‖ with hr
  set s : ℝ := ‖y‖ with hs
  have hr0 : 0 ≤ r := norm_nonneg _
  have hs0 : 0 ≤ s := norm_nonneg _
  have h2 : ∑' j : ℕ, besselI (((j : ℝ) + 1) * (π / θ)) (r * s / t) ≤ C * Real.exp (2 * (r * s / t)) := by
    have h3 := hC (r * s / t) 1 (by positivity) zero_le_one le_rfl (r * s / t) le_rfl
    rwa [one_mul, Real.one_rpow, mul_one] at h3
  have h6 : Real.exp (-(r ^ 2 + s ^ 2) / (2 * t)) * Real.exp (2 * (r * s / t)) ≤
      Real.exp (4 * r ^ 2 / t) * Real.exp (-(1 / (4 * t)) * s ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h7 : 0 ≤ ((s - 4 * r) ^ 2 + 2 * r ^ 2) / (4 * t) := by positivity
    have h8 : ((s - 4 * r) ^ 2 + 2 * r ^ 2) / (4 * t) =
        (4 * r ^ 2 / t + -(1 / (4 * t)) * s ^ 2) - (-(r ^ 2 + s ^ 2) / (2 * t) + 2 * (r * s / t)) := by
      field_simp
      ring
    linarith
  calc |coneKernel θ t x y|
      ≤ 2 / (θ * t) * Real.exp (-(r ^ 2 + s ^ 2) / (2 * t)) *
          ∑' j : ℕ, besselI (((j : ℝ) + 1) * (π / θ)) (r * s / t) := abs_coneKernel_le_tsum hθ ht x y
    _ ≤ 2 / (θ * t) * Real.exp (-(r ^ 2 + s ^ 2) / (2 * t)) * (C * Real.exp (2 * (r * s / t))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 / (θ * t) * C * (Real.exp (-(r ^ 2 + s ^ 2) / (2 * t)) * Real.exp (2 * (r * s / t))) := by ring
    _ ≤ 2 / (θ * t) * C * (Real.exp (4 * r ^ 2 / t) * Real.exp (-(1 / (4 * t)) * s ^ 2)) :=
        mul_le_mul_of_nonneg_left h6 (mul_nonneg (by positivity) hC0)
    _ = _ := by ring

theorem rpow_le_exp {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) : s ^ a ≤ Real.exp (s * a) := by
  rw [Real.exp_mul]
  exact Real.rpow_le_rpow hs (by linarith [Real.add_one_le_exp s]) ha

theorem abs_testFn_zero_le {ν d : ℝ} (y : ℂ) :
    |testFn ν d 0 y| ≤ ‖y‖ ^ ν * Real.exp (-d * ‖y‖ ^ 2 / 2) := by
  have h : testFn ν d 0 y = ‖y‖ ^ ν * Real.sin (ν * y.arg) * Real.exp (-d * ‖y‖ ^ 2 / 2) := by
    simp [testFn]
  rw [h, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _),
    abs_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg y) _) (Real.abs_sin_le_one _)) (Real.exp_pos _).le

theorem measurable_testFn (ν d t : ℝ) : Measurable (testFn ν d t) := by
  have h := Complex.measurable_arg
  unfold testFn
  fun_prop

theorem measurableSet_sector (θ : ℝ) : MeasurableSet (sector θ) :=
  (measurableSet_lt measurable_const Complex.measurable_arg).inter
    (measurableSet_lt Complex.measurable_arg measurable_const)

/-! ## The kernel on the test functions -/

theorem integral_coneKernel_testFn {θ t d : ℝ} (hθ : θ ∈ Ioo 0 π) (ht : 0 < t) (hd : 0 ≤ d) (j : ℕ) (hj : 1 ≤ j)
    {x : ℂ} (_hxG : x ∈ sector θ) :
    ∫ y in sector θ, coneKernel θ t x y * testFn (j * (π / θ)) d 0 y = testFn (j * (π / θ)) d t x := by
  have hθ0 := hθ.1
  have hθπ := hθ.2
  set ν : ℝ := j * (π / θ) with hνdef
  have hν : 0 < ν := nu_pos hθ hj
  set r : ℝ := ‖x‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  set F : ℝ × ℝ → ℝ := fun q => q.1 * (coneKernel θ t x (Complex.polarCoord.symm q) *
    testFn ν d 0 (Complex.polarCoord.symm q)) with hF
  -- the point with polar coordinates `q`
  have hpolar : ∀ q : ℝ × ℝ, 0 < q.1 → q.2 ∈ Ioo (-π) π →
      (Complex.polarCoord.symm q).arg = q.2 ∧ ‖Complex.polarCoord.symm q‖ = q.1 := by
    intro q h1 h2
    constructor
    · rw [Complex.polarCoord_symm_apply, Complex.ofReal_cos, Complex.ofReal_sin]
      exact Complex.arg_mul_cos_add_sin_mul_I h1 ⟨h2.1, h2.2.le⟩
    · rw [Complex.norm_polarCoord_symm, abs_of_pos h1]
  have hsub : Ioi (0 : ℝ) ×ˢ Ioo 0 θ ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact prod_mono Subset.rfl (Ioo_subset_Ioo (neg_nonpos.2 Real.pi_pos.le) hθπ.le)
  have hstep1 : ∫ y in sector θ, coneKernel θ t x y * testFn ν d 0 y = ∫ q in Ioi (0 : ℝ) ×ˢ Ioo 0 θ, F q := by
    rw [← integral_indicator (measurableSet_sector θ), ← Complex.integral_comp_polarCoord_symm]
    have h : ∀ q ∈ polarCoord.target,
        q.1 • (sector θ).indicator (fun y => coneKernel θ t x y * testFn ν d 0 y) (Complex.polarCoord.symm q) =
          (Ioi (0 : ℝ) ×ˢ Ioo 0 θ).indicator F q := by
      intro q hq
      rw [polarCoord_target] at hq
      obtain ⟨h1, h2⟩ := hq
      have harg := (hpolar q h1 h2).1
      have hiff : Complex.polarCoord.symm q ∈ sector θ ↔ q ∈ Ioi (0 : ℝ) ×ˢ Ioo 0 θ := by
        constructor
        · intro h
          have h' : 0 < (Complex.polarCoord.symm q).arg ∧ (Complex.polarCoord.symm q).arg < θ := h
          rw [harg] at h'
          exact ⟨h1, h'⟩
        · intro h
          show 0 < (Complex.polarCoord.symm q).arg ∧ (Complex.polarCoord.symm q).arg < θ
          rw [harg]; exact h.2
      by_cases h : q ∈ Ioi (0 : ℝ) ×ˢ Ioo 0 θ
      · rw [indicator_of_mem (hiff.2 h), indicator_of_mem h, smul_eq_mul, hF]
      · rw [indicator_of_notMem (mt hiff.1 h), indicator_of_notMem h, smul_zero]
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet h,
      setIntegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo), inter_eq_right.2 hsub]
  have hint : IntegrableOn F (Ioi (0 : ℝ) ×ˢ Ioo 0 θ) (volume.prod volume) := by
    obtain ⟨K, hK0, hK⟩ := abs_coneKernel_le_gauss hθ ht x
    set b : ℝ := 1 / (8 * t) with hb
    have hb0 : 0 < b := by positivity
    have hG : Integrable (fun z : ℝ × ℝ => K * Real.exp (2 * t * ν ^ 2) * (z.1 * Real.exp (-b * z.1 ^ 2)) * 1)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 θ))) :=
      Integrable.mul_prod (f := fun s => K * Real.exp (2 * t * ν ^ 2) * (s * Real.exp (-b * s ^ 2)))
        (g := fun _ => (1 : ℝ)) ((integrable_mul_exp_neg_mul_sq hb0).integrableOn.const_mul _) (integrable_const _)
    rw [IntegrableOn, ← Measure.prod_restrict]
    have hmeas : Measurable F := by
      have hsymm : Measurable fun q : ℝ × ℝ => Complex.polarCoord.symm q := by
        have e : (fun q : ℝ × ℝ => Complex.polarCoord.symm q) =
            fun q => (q.1 : ℂ) * ((Real.cos q.2 : ℂ) + (Real.sin q.2 : ℂ) * Complex.I) :=
          funext fun q => Complex.polarCoord_symm_apply q
        rw [e]; fun_prop
      exact measurable_fst.mul (((measurable_coneKernel hθ x).comp hsymm).mul
        ((measurable_testFn ν d 0).comp hsymm))
    refine hG.mono' hmeas.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with q hq
    have h1 : 0 < q.1 := hq.1
    have h2 := hsub hq
    rw [polarCoord_target] at h2
    have hn := (hpolar q h1 h2.2).2
    have hg : |testFn ν d 0 (Complex.polarCoord.symm q)| ≤ q.1 ^ ν := by
      refine (abs_testFn_zero_le _).trans ?_
      rw [hn]
      refine mul_le_of_le_one_right (Real.rpow_nonneg h1.le _) (Real.exp_le_one_iff.2 ?_)
      have : 0 ≤ d * q.1 ^ 2 := mul_nonneg hd (sq_nonneg _)
      linarith
    have hP := hK (Complex.polarCoord.symm q)
    rw [hn] at hP
    have hexp : Real.exp (-(1 / (4 * t)) * q.1 ^ 2) * q.1 ^ ν ≤
        Real.exp (2 * t * ν ^ 2) * Real.exp (-b * q.1 ^ 2) := by
      refine (mul_le_mul_of_nonneg_left (rpow_le_exp h1.le hν.le) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h7 : 0 ≤ (q.1 - 4 * t * ν) ^ 2 / (8 * t) := by positivity
      have h8 : (q.1 - 4 * t * ν) ^ 2 / (8 * t) =
          (2 * t * ν ^ 2 + -b * q.1 ^ 2) - (-(1 / (4 * t)) * q.1 ^ 2 + q.1 * ν) := by
        rw [hb]; field_simp; ring
      linarith
    rw [Real.norm_eq_abs, hF, abs_mul, abs_mul, abs_of_pos h1, mul_one]
    calc q.1 * (|coneKernel θ t x (Complex.polarCoord.symm q)| * |testFn ν d 0 (Complex.polarCoord.symm q)|)
        ≤ q.1 * ((K * Real.exp (-(1 / (4 * t)) * q.1 ^ 2)) * q.1 ^ ν) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hP hg (abs_nonneg _)
            (mul_nonneg hK0 (Real.exp_pos _).le)) h1.le
      _ = K * q.1 * (Real.exp (-(1 / (4 * t)) * q.1 ^ 2) * q.1 ^ ν) := by ring
      _ ≤ K * q.1 * (Real.exp (2 * t * ν ^ 2) * Real.exp (-b * q.1 ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg hK0 h1.le)
      _ = _ := by ring
  set α : ℝ := (1 + d * t) / t with hα
  set β : ℝ := r / t with hβ
  have hdt : 0 < 1 + d * t := by positivity
  have hα0 : 0 < α := div_pos hdt ht
  have hβ0 : 0 ≤ β := div_nonneg hr0 ht.le
  set c : ℝ := 1 / t * Real.sin (ν * x.arg) * Real.exp (-r ^ 2 / (2 * t)) with hc
  have hinner : ∀ s ∈ Ioi (0 : ℝ), ∫ ψ in Ioo 0 θ, F (s, ψ) =
      c * (s ^ (ν + 1) * Real.exp (-α * s ^ 2 / 2) * besselI ν (β * s)) := by
    intro s (hs : 0 < s)
    set z : ℝ := r * s / t with hz
    have hz0 : 0 ≤ z := div_nonneg (mul_nonneg hr0 hs.le) ht.le
    set A : ℝ := s * (2 / (θ * t) * Real.exp (-(r ^ 2 + s ^ 2) / (2 * t))) *
      (s ^ ν * Real.exp (-d * s ^ 2 / 2)) with hA
    have h : ∀ ψ ∈ Ioo 0 θ, F (s, ψ) = A *
        ((∑' k : ℕ, besselI (((k : ℝ) + 1) * (π / θ)) z * Real.sin (((k : ℝ) + 1) * (π / θ) * x.arg) *
          Real.sin (((k : ℝ) + 1) * (π / θ) * ψ)) * Real.sin (j * (π / θ) * ψ)) := by
      intro ψ hψ
      have hψ' : ψ ∈ Ioo (-π) π := ⟨by linarith [Real.pi_pos, hψ.1], hψ.2.trans hθπ⟩
      obtain ⟨harg, hn⟩ := hpolar (s, ψ) hs hψ'
      have htest : testFn ν d 0 (Complex.polarCoord.symm (s, ψ)) =
          s ^ ν * Real.sin (ν * ψ) * Real.exp (-d * s ^ 2 / 2) := by
        simp only [testFn, harg, hn, mul_zero, add_zero, Real.one_rpow, one_mul, mul_one]
      simp only [hF]
      rw [htest]
      unfold coneKernel
      rw [harg, hn, ← hr, ← hz, ← hνdef, hA]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo h, integral_const_mul, integral_series_mul_sin hθ hz0 hj,
      ← hνdef]
    have hβs : β * s = z := by rw [hβ, hz]; ring
    have hpow : s ^ (ν + 1) = s ^ ν * s := Real.rpow_add_one hs.ne' _
    have hexp : Real.exp (-(r ^ 2 + s ^ 2) / (2 * t)) * Real.exp (-d * s ^ 2 / 2) =
        Real.exp (-r ^ 2 / (2 * t)) * Real.exp (-α * s ^ 2 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add, hα]
      congr 1
      field_simp
      ring
    rw [hβs, hpow, hA, hc]
    have key : s * (2 / (θ * t) * Real.exp (-(r ^ 2 + s ^ 2) / (2 * t))) * (s ^ ν * Real.exp (-d * s ^ 2 / 2)) *
        (besselI ν z * Real.sin (ν * x.arg) * (θ / 2)) =
        (s * s ^ ν * besselI ν z * Real.sin (ν * x.arg) * (1 / t)) *
          (Real.exp (-(r ^ 2 + s ^ 2) / (2 * t)) * Real.exp (-d * s ^ 2 / 2)) := by
      field_simp
    rw [key, hexp]
    ring
  rw [hstep1, Measure.volume_eq_prod, setIntegral_prod F hint, setIntegral_congr_fun measurableSet_Ioi hinner,
    integral_const_mul, (integral_besselI_gauss hν.le hα0 hβ0).2]
  have hpow : β ^ ν * α ^ (-ν - 1) = r ^ ν * (1 + d * t) ^ (-1 - ν) * t := by
    have htν : (0 : ℝ) < t ^ ν := Real.rpow_pos_of_pos ht _
    rw [hβ, hα, Real.div_rpow hr0 ht.le, Real.div_rpow hdt.le ht.le, show -ν - 1 = -1 - ν by ring,
      show t ^ (-1 - ν) = (t ^ ν)⁻¹ * t⁻¹ by
        rw [show -1 - ν = -ν + -1 by ring, Real.rpow_add ht, Real.rpow_neg ht.le, Real.rpow_neg_one]]
    field_simp
  have hexp : Real.exp (-r ^ 2 / (2 * t)) * Real.exp (β ^ 2 / (2 * α)) =
      Real.exp (-d * r ^ 2 / (2 * (1 + d * t))) := by
    rw [← Real.exp_add, hβ, hα]
    congr 1
    field_simp
    ring
  have htest : testFn ν d t x =
      (1 + d * t) ^ (-1 - ν) * r ^ ν * Real.sin (ν * x.arg) * Real.exp (-d * r ^ 2 / (2 * (1 + d * t))) := by
    simp only [testFn, ← hr]
  rw [htest, hpow, hc, ← hexp]
  field_simp

/-! ## Separation of measures -/

/-- On a compact space, finite measures with the same integrals of all monomials in a separating family are equal. -/
theorem ext_of_monomials {E : Type*} [TopologicalSpace E] [CompactSpace E] [PolishSpace E] [MeasurableSpace E]
    [BorelSpace E] (S : Set C(E, ℝ)) (hsep : ∀ x y : E, x ≠ y → ∃ f ∈ S, f x ≠ f y) (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ∀ g ∈ Submonoid.closure S, ∫ a, g a ∂μ = ∫ a, g a ∂ν) :
    μ = ν := by
  set T : Set (E →ᵇ ℝ) := BoundedContinuousFunction.mkOfCompact '' S with hT
  let A : StarSubalgebra ℝ (E →ᵇ ℝ) :=
    { Algebra.adjoin ℝ T with
      star_mem' := fun {g} hg => by
        have e : star g = g := by ext a; simp
        rwa [e] }
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (A := A) ?_ fun g hg => ?_
  · intro x y hxy
    obtain ⟨f, hf, hne⟩ := hsep x y hxy
    refine ⟨f, ⟨f, ⟨BoundedContinuousFunction.mkOfCompact f, Algebra.subset_adjoin ⟨f, hf, rfl⟩, ?_⟩, rfl⟩, hne⟩
    ext a; rfl
  · have hmono : ∀ g ∈ Submonoid.closure T, ∃ g' ∈ Submonoid.closure S, ∀ a, g a = g' a := by
      intro g hg
      induction hg using Submonoid.closure_induction with
      | mem g hg =>
        obtain ⟨f, hf, rfl⟩ := hg
        exact ⟨f, Submonoid.subset_closure hf, fun _ => rfl⟩
      | one => exact ⟨1, one_mem _, fun _ => rfl⟩
      | mul a b _ _ iha ihb =>
        obtain ⟨a', ha', ea⟩ := iha
        obtain ⟨b', hb', eb⟩ := ihb
        exact ⟨a' * b', mul_mem ha' hb', fun z => by simp [ea z, eb z]⟩
    have hg' : g ∈ Submodule.span ℝ (Submonoid.closure T : Set (E →ᵇ ℝ)) := by
      rw [← Algebra.adjoin_eq_span]; exact hg
    clear hg
    induction hg' using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨g', hg', e⟩ := hmono g hg
      simp only [e]
      exact h g' hg'
    | zero => simp
    | add a b _ _ iha ihb =>
      have hadd : ∀ (ρ : Measure E) [IsFiniteMeasure ρ], ∫ z, (a + b) z ∂ρ = ∫ z, a z ∂ρ + ∫ z, b z ∂ρ :=
        fun ρ _ => integral_add (a.integrable ρ) (b.integrable ρ)
      rw [hadd μ, hadd ν, iha, ihb]
    | smul c a _ iha =>
      simp only [BoundedContinuousFunction.coe_smul, integral_smul, iha]

/-- A property closed under linear combinations and true for all `U_k` holds for all powers of `X`. -/
theorem X_pow_mem_span_U (m : ℕ) :
    (Polynomial.X : Polynomial ℝ) ^ m ∈
      Submodule.span ℝ (range fun k : ℕ => Polynomial.Chebyshev.U ℝ k) := by
  set V := Submodule.span ℝ (range fun k : ℕ => Polynomial.Chebyshev.U ℝ k) with hV
  have hU : ∀ k : ℕ, Polynomial.Chebyshev.U ℝ k ∈ V := fun k => Submodule.subset_span ⟨k, rfl⟩
  have hX : ∀ Q ∈ V, Polynomial.X * Q ∈ V := by
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem Q hQ =>
      obtain ⟨k, rfl⟩ := hQ
      cases k with
      | zero =>
        have e : (Polynomial.X : Polynomial ℝ) * Polynomial.Chebyshev.U ℝ ((0 : ℕ) : ℤ) =
            (1 / 2 : ℝ) • Polynomial.Chebyshev.U ℝ ((1 : ℕ) : ℤ) := by
          rw [Nat.cast_zero, Nat.cast_one, Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_one, mul_one,
            Polynomial.smul_eq_C_mul, ← mul_assoc, show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl,
            ← Polynomial.C_mul]
          norm_num
        change Polynomial.X * Polynomial.Chebyshev.U ℝ ((0 : ℕ) : ℤ) ∈ V
        rw [e]; exact V.smul_mem _ (hU 1)
      | succ k =>
        have e : (Polynomial.X : Polynomial ℝ) * Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ) =
            (1 / 2 : ℝ) • (Polynomial.Chebyshev.U ℝ ((k + 2 : ℕ) : ℤ) + Polynomial.Chebyshev.U ℝ (k : ℤ)) := by
          have h := Polynomial.Chebyshev.U_add_two ℝ (k : ℤ)
          rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring,
            show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, h, sub_add_cancel,
            Polynomial.smul_eq_C_mul, show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl, ← mul_assoc,
            ← mul_assoc, ← Polynomial.C_mul]
          norm_num
        change Polynomial.X * Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ) ∈ V
        rw [e]; exact V.smul_mem _ (V.add_mem (hU _) (hU _))
    | zero => rw [mul_zero]; exact V.zero_mem
    | add a b _ _ iha ihb => rw [mul_add]; exact V.add_mem iha ihb
    | smul c a _ iha => rw [mul_smul_comm]; exact V.smul_mem _ iha
  induction m with
  | zero =>
    have := hU 0
    rwa [Nat.cast_zero, Polynomial.Chebyshev.U_zero, ← pow_zero Polynomial.X] at this
  | succ m ih => rw [pow_succ']; exact hX _ ih

/-- The test functions separate finite measures on the open sector. -/
theorem measure_ext_testFn {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (sector θ)ᶜ = 0) (hν : ν (sector θ)ᶜ = 0)
    (h : ∀ j : ℕ, 1 ≤ j → ∀ d : ℝ, 0 < d →
      ∫ y, testFn (j * (π / θ)) d 0 y ∂μ = ∫ y, testFn (j * (π / θ)) d 0 y ∂ν) : μ = ν := by
  have hθ0 := hθ.1
  have hp := one_le_expo hθ
  set p : ℝ := π / θ with hpdef
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have harg := Complex.measurable_arg
  have hμs : ∀ᵐ y ∂μ, y ∈ sector θ := mem_ae_iff.2 hμ
  have hνs : ∀ᵐ y ∂ν, y ∈ sector θ := mem_ae_iff.2 hν
  -- facts on the sector
  have hsec : ∀ y ∈ sector θ, 0 < ‖y‖ ∧ p * y.arg ∈ Ioo 0 π := by
    intro y hy
    have hy' : 0 < y.arg ∧ y.arg < θ := hy
    refine ⟨norm_pos_iff.2 fun h0 => ?_, mul_pos (lt_of_lt_of_le zero_lt_one hp) hy'.1, ?_⟩
    · rw [h0, Complex.arg_zero] at hy'; exact lt_irrefl _ hy'.1
    · calc p * y.arg < p * θ := mul_lt_mul_of_pos_left hy'.2 (lt_of_lt_of_le zero_lt_one hp)
        _ = π := by rw [hpdef]; field_simp
  -- the two new coordinates
  set U : ℂ → Icc (0 : ℝ) 1 := fun y => ⟨Real.exp (-‖y‖ ^ 2 / 2), (Real.exp_pos _).le,
    Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖y‖])⟩ with hUdef
  set C : ℂ → Icc (-1 : ℝ) 1 := fun y => ⟨Real.cos (p * y.arg), Real.neg_one_le_cos _, Real.cos_le_one _⟩ with hCdef
  have hUm : Measurable U := Measurable.subtype_mk (by fun_prop)
  have hCm : Measurable C := Measurable.subtype_mk (by fun_prop)
  -- the weight
  set w : ℂ → ℝ := fun y => ‖y‖ ^ p * Real.sin (p * y.arg) * Real.exp (-‖y‖ ^ 2 / 2) * Real.exp (-(1 / ‖y‖) ^ 2)
    with hwdef
  have hwm : Measurable w := by rw [hwdef]; fun_prop
  set q : ℂ → ℝ≥0 := fun y => (w y).toNNReal with hqdef
  have hqm : Measurable q := hwm.real_toNNReal
  have hwpos : ∀ y ∈ sector θ, 0 < w y := by
    intro y hy
    obtain ⟨h1, h2⟩ := hsec y hy
    exact mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos h1 _) (Real.sin_pos_of_mem_Ioo h2)) (Real.exp_pos _))
      (Real.exp_pos _)
  -- `s^a e^{-s²/2}` is bounded
  have hgb : ∀ a : ℝ, 0 ≤ a → ∀ s : ℝ, 0 ≤ s → s ^ a * Real.exp (-s ^ 2 / 2) ≤ Real.exp (a ^ 2 / 2) := by
    intro a ha s hs
    refine (mul_le_mul_of_nonneg_right (rpow_le_exp hs ha) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (s - a)])
  have hwb : ∀ y, |w y| ≤ Real.exp (p ^ 2 / 2) := by
    intro y
    have h1 := hgb p hp0 ‖y‖ (norm_nonneg _)
    have h0 : 0 ≤ ‖y‖ ^ p * Real.exp (-‖y‖ ^ 2 / 2) :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
    have e : |w y| = ‖y‖ ^ p * Real.exp (-‖y‖ ^ 2 / 2) * |Real.sin (p * y.arg)| * Real.exp (-(1 / ‖y‖) ^ 2) := by
      simp only [hwdef, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) p), Real.abs_exp]
      ring
    rw [e]
    refine le_trans ?_ h1
    refine (mul_le_of_le_one_right (mul_nonneg h0 (abs_nonneg _))
      (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (1 / ‖y‖)]))).trans ?_
    exact mul_le_of_le_one_right h0 (Real.abs_sin_le_one _)
  -- the moments of the weighted measures, first with Chebyshev polynomials
  have hcheb : ∀ n k : ℕ,
      ∫ y, Real.exp (-‖y‖ ^ 2 / 2) ^ n * (Polynomial.Chebyshev.U ℝ k).eval (Real.cos (p * y.arg)) * w y ∂μ =
      ∫ y, Real.exp (-‖y‖ ^ 2 / 2) ^ n * (Polynomial.Chebyshev.U ℝ k).eval (Real.cos (p * y.arg)) * w y ∂ν := by
    intro n k
    set Q : Polynomial ℝ := Polynomial.Chebyshev.U ℝ k with hQ
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      Q.continuous.continuousOn
    set M : ℝ := max M₀ 0 with hM
    have hM0 : 0 ≤ M := le_max_right _ _
    set g : ℂ → ℝ := fun y => Q.eval (Real.cos (p * y.arg)) with hg
    have hgM : ∀ y, |g y| ≤ M := fun y =>
      (hM₀ _ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩).trans (le_max_left _ _)
    have hgm : Measurable g := Q.continuous.measurable.comp (by fun_prop)
    set e : ℝ := ((k : ℝ) + 1) * p with he
    have he0 : 0 ≤ e := mul_nonneg (by positivity) hp0
    set a : ℂ → ℝ := fun y => ‖y‖ ^ e * Real.sin (p * y.arg) * Real.exp (-‖y‖ ^ 2 / 2) with ha
    have ham : Measurable a := by rw [ha]; fun_prop
    have ha0 : ∀ y ∈ sector θ, 0 ≤ a y := fun y hy =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.sin_pos_of_mem_Ioo (hsec y hy).2).le) (Real.exp_pos _).le
    have hab : ∀ y, |a y| ≤ Real.exp (e ^ 2 / 2) := by
      intro y
      have h0 : 0 ≤ ‖y‖ ^ e * Real.exp (-‖y‖ ^ 2 / 2) :=
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
      have e1 : |a y| = ‖y‖ ^ e * Real.exp (-‖y‖ ^ 2 / 2) * |Real.sin (p * y.arg)| := by
        simp only [ha, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) e), Real.abs_exp]
        ring
      rw [e1]
      exact (mul_le_of_le_one_right h0 (Real.abs_sin_le_one _)).trans (hgb e he0 _ (norm_nonneg _))
    set d1 : ℂ → ℝ≥0 := fun y => (a y * (M + g y)).toNNReal with hd1
    set d0 : ℂ → ℝ≥0 := fun y => (a y * M).toNNReal with hd0
    have hd1m : Measurable d1 := (ham.mul (measurable_const.add hgm)).real_toNNReal
    have hd0m : Measurable d0 := (ham.mul_const _).real_toNNReal
    have hfin : ∀ (ρ : Measure ℂ) [IsFiniteMeasure ρ] (f : ℂ → ℝ) (K : ℝ), (∀ y, f y ≤ K) →
        IsFiniteMeasure (ρ.withDensity fun y => ((f y).toNNReal : ℝ≥0∞)) := by
      intro ρ _ f K hf
      refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top ?_
        (lintegral_mono (g := fun _ => (K.toNNReal : ℝ≥0∞)) fun y => ?_))
      · rw [lintegral_const]
        exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
      · exact ENNReal.coe_le_coe.2 (Real.toNNReal_mono (hf y))
    have h1b : ∀ y, a y * (M + g y) ≤ Real.exp (e ^ 2 / 2) * (M + M) := fun y => by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul (hab y) ((abs_add_le _ _).trans ?_) (abs_nonneg _) (Real.exp_pos _).le
      rw [abs_of_nonneg hM0]; exact add_le_add le_rfl (hgM y)
    have h0b : ∀ y, a y * M ≤ Real.exp (e ^ 2 / 2) * M := fun y =>
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hab y)) hM0
    have := hfin μ _ _ h1b
    have := hfin ν _ _ h1b
    have := hfin μ _ _ h0b
    have := hfin ν _ _ h0b
    set A : Measure ℂ := μ.withDensity (fun y => (d1 y : ℝ≥0∞)) + ν.withDensity (fun y => (d0 y : ℝ≥0∞)) with hAdef
    set B : Measure ℂ := ν.withDensity (fun y => (d1 y : ℝ≥0∞)) + μ.withDensity (fun y => (d0 y : ℝ≥0∞)) with hBdef
    have : IsFiniteMeasure A := by rw [hAdef]; infer_instance
    have : IsFiniteMeasure B := by rw [hBdef]; infer_instance
    -- the difference of the two is the signed measure with density `a g`
    have hdiff : ∀ F : ℂ → ℝ, Measurable F → (∃ K, ∀ y, |F y| ≤ K) →
        ∫ y, F y ∂A - ∫ y, F y ∂B = ∫ y, F y * a y * g y ∂μ - ∫ y, F y * a y * g y ∂ν := by
      intro F hF ⟨K, hK⟩
      have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
      have hbdd : ∀ (ρ : Measure ℂ) [IsFiniteMeasure ρ] (f : ℂ → ℝ) (L : ℝ), Measurable f → (∀ y, |f y| ≤ L) →
          Integrable f ρ := fun ρ _ f L hf hL =>
        Integrable.of_bound hf.aestronglyMeasurable L (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hL y)
      have hFa : ∀ y, |F y * a y| ≤ K * Real.exp (e ^ 2 / 2) := fun y => by
        rw [abs_mul]; exact mul_le_mul (hK y) (hab y) (abs_nonneg _) hK0
      have hFag : ∀ y, |F y * a y * g y| ≤ K * Real.exp (e ^ 2 / 2) * M := fun y => by
        rw [abs_mul]; exact mul_le_mul (hFa y) (hgM y) (abs_nonneg _) (mul_nonneg hK0 (Real.exp_pos _).le)
      have i0 : ∀ (ρ : Measure ℂ) [IsFiniteMeasure ρ], Integrable (fun y => F y * a y * M) ρ := fun ρ _ =>
        (hbdd ρ _ _ (hF.mul ham) hFa).mul_const M
      have ig : ∀ (ρ : Measure ℂ) [IsFiniteMeasure ρ], Integrable (fun y => F y * a y * g y) ρ := fun ρ _ =>
        hbdd ρ _ _ ((hF.mul ham).mul hgm) hFag
      have hw1 : ∀ (ρ : Measure ℂ) [IsFiniteMeasure ρ], (∀ᵐ y ∂ρ, y ∈ sector θ) →
          ∫ y, F y ∂(ρ.withDensity fun y => (d1 y : ℝ≥0∞)) =
            ∫ y, F y * a y * M ∂ρ + ∫ y, F y * a y * g y ∂ρ := by
        intro ρ _ hρ
        rw [integral_withDensity_eq_integral_smul hd1m, ← integral_add (i0 ρ) (ig ρ)]
        refine integral_congr_ae (hρ.mono fun y hy => ?_)
        have h0 : 0 ≤ a y * (M + g y) :=
          mul_nonneg (ha0 y hy) (by linarith [neg_abs_le (g y), hgM y])
        simp only [hd1, NNReal.smul_def, Real.coe_toNNReal _ h0, smul_eq_mul]
        ring
      have hw0 : ∀ (ρ : Measure ℂ) [IsFiniteMeasure ρ], (∀ᵐ y ∂ρ, y ∈ sector θ) →
          ∫ y, F y ∂(ρ.withDensity fun y => (d0 y : ℝ≥0∞)) = ∫ y, F y * a y * M ∂ρ := by
        intro ρ _ hρ
        rw [integral_withDensity_eq_integral_smul hd0m]
        refine integral_congr_ae (hρ.mono fun y hy => ?_)
        have h0 : 0 ≤ a y * M := mul_nonneg (ha0 y hy) hM0
        simp only [hd0, NNReal.smul_def, Real.coe_toNNReal _ h0, smul_eq_mul]
        ring
      have hFint : ∀ (ρ : Measure ℂ) [IsFiniteMeasure ρ], Integrable F ρ := fun ρ _ => hbdd ρ _ _ hF hK
      rw [hAdef, hBdef, integral_add_measure (hFint _) (hFint _), integral_add_measure (hFint _) (hFint _),
        hw1 μ hμs, hw1 ν hνs, hw0 μ hμs, hw0 ν hνs]
      ring
    -- equal moments in `U`
    have hmom : ∀ i : ℕ, ∫ y, Real.exp (-‖y‖ ^ 2 / 2) ^ i * a y * g y ∂μ =
        ∫ y, Real.exp (-‖y‖ ^ 2 / 2) ^ i * a y * g y ∂ν := by
      intro i
      have ht : ∀ (ρ : Measure ℂ), (∀ᵐ y ∂ρ, y ∈ sector θ) →
          ∫ y, Real.exp (-‖y‖ ^ 2 / 2) ^ i * a y * g y ∂ρ =
            ∫ y, testFn (((k + 1 : ℕ) : ℝ) * (π / θ)) (1 + i) 0 y ∂ρ := by
        intro ρ hρ
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        have hsin : Real.sin (p * y.arg) * g y = Real.sin (e * y.arg) := by
          have := Polynomial.Chebyshev.U_real_cos (p * y.arg) (k : ℤ)
          rw [hg, hQ, mul_comm, this, he]
          push_cast; ring_nf
        have hex : Real.exp (-‖y‖ ^ 2 / 2) ^ i * Real.exp (-‖y‖ ^ 2 / 2) =
            Real.exp (-(1 + (i : ℝ)) * ‖y‖ ^ 2 / 2) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        have ee : (((k + 1 : ℕ) : ℝ) * (π / θ)) = e := by rw [he, hpdef]; push_cast; ring
        have htf : testFn e (1 + i) 0 y =
            ‖y‖ ^ e * Real.sin (e * y.arg) * Real.exp (-(1 + (i : ℝ)) * ‖y‖ ^ 2 / 2) := by
          simp only [testFn, mul_zero, add_zero, Real.one_rpow, one_mul, mul_one]
        simp only [ee]
        rw [htf, ← hsin, ← hex]
        simp only [ha]
        ring
      rw [ht μ hμs, ht ν hνs]
      exact h (k + 1) (by omega) (1 + i) (by positivity)
    have hmap : A.map U = B.map U := by
      set c : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun u => (u : ℝ), continuous_subtype_val⟩ with hc
      refine ext_of_monomials {c} (fun u v huv => ⟨c, rfl, fun h => huv (Subtype.ext h)⟩) _ _ fun f hf => ?_
      obtain ⟨i, rfl⟩ := Submonoid.mem_closure_singleton.1 hf
      rw [integral_map hUm.aemeasurable (c ^ i).continuous.aestronglyMeasurable,
        integral_map hUm.aemeasurable (c ^ i).continuous.aestronglyMeasurable]
      have hF : Measurable fun y : ℂ => Real.exp (-‖y‖ ^ 2 / 2) ^ i := by fun_prop
      have hb : ∃ K, ∀ y : ℂ, |Real.exp (-‖y‖ ^ 2 / 2) ^ i| ≤ K := ⟨1, fun y => by
        rw [abs_of_nonneg (pow_nonneg (Real.exp_pos _).le _)]
        exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖y‖]))⟩
      have := hdiff _ hF hb
      rw [hmom i, sub_self, sub_eq_zero] at this
      exact this
    -- divide by the power of `‖y‖`
    set σ : ℝ → ℝ := fun u => Real.sqrt (-2 * Real.log u) with hσ
    set F : ℝ → ℝ := fun u => u ^ n * (Real.exp (-(1 / σ u) ^ 2) * (σ u ^ ((k : ℝ) * p))⁻¹) with hF
    have hFm : Measurable F := by rw [hF, hσ]; fun_prop
    have hkp : 0 ≤ (k : ℝ) * p := mul_nonneg (by positivity) hp0
    have hFb : ∀ u ∈ Icc (0 : ℝ) 1, |F u| ≤ Real.exp (((k : ℝ) * p) ^ 2) := by
      intro u hu
      have hs : 0 ≤ σ u := Real.sqrt_nonneg _
      have h2 : Real.exp (-(1 / σ u) ^ 2) * (σ u ^ ((k : ℝ) * p))⁻¹ ≤ Real.exp (((k : ℝ) * p) ^ 2) := by
        rw [← Real.inv_rpow hs, ← one_div]
        have hv : 0 ≤ 1 / σ u := div_nonneg zero_le_one hs
        refine (mul_le_mul_of_nonneg_left (rpow_le_exp hv hkp) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (1 / σ u - (k : ℝ) * p), sq_nonneg (1 / σ u)])
      have h3 : 0 ≤ Real.exp (-(1 / σ u) ^ 2) * (σ u ^ ((k : ℝ) * p))⁻¹ :=
        mul_nonneg (Real.exp_pos _).le (inv_nonneg.2 (Real.rpow_nonneg hs _))
      simp only [hF]
      rw [abs_mul, abs_of_nonneg (pow_nonneg hu.1 _), abs_of_nonneg h3]
      exact (mul_le_of_le_one_left h3 (pow_le_one₀ hu.1 hu.2)).trans h2
    have hAB : ∫ y, F (U y) ∂A = ∫ y, F (U y) ∂B := by
      have hm : Measurable fun u : Icc (0 : ℝ) 1 => F u := hFm.comp measurable_subtype_coe
      rw [← integral_map (f := fun u : Icc (0 : ℝ) 1 => F u) hUm.aemeasurable hm.aestronglyMeasurable,
        ← integral_map (f := fun u : Icc (0 : ℝ) 1 => F u) hUm.aemeasurable hm.aestronglyMeasurable, hmap]
    have hFU : Measurable fun y => F (U y) := hFm.comp (measurable_subtype_coe.comp hUm)
    have := hdiff _ hFU ⟨_, fun y => hFb _ (U y).2⟩
    rw [hAB, sub_self, eq_comm, sub_eq_zero] at this
    have hq : ∀ y ∈ sector θ, F (U y) * a y * g y = Real.exp (-‖y‖ ^ 2 / 2) ^ n * g y * w y := by
      intro y hy
      have hs := (hsec y hy).1
      have hσy : σ (Real.exp (-‖y‖ ^ 2 / 2)) = ‖y‖ := by
        simp only [hσ, Real.log_exp]
        rw [show -2 * (-‖y‖ ^ 2 / 2) = ‖y‖ ^ 2 by ring, Real.sqrt_sq hs.le]
      have hpow : ‖y‖ ^ e = ‖y‖ ^ ((k : ℝ) * p) * ‖y‖ ^ p := by
        rw [← Real.rpow_add hs, he]; congr 1; ring
      have hne : ‖y‖ ^ ((k : ℝ) * p) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
      have hUy : (U y : ℝ) = Real.exp (-‖y‖ ^ 2 / 2) := rfl
      simp only [hF, hUy, hσy, ha, hwdef, hpow]
      field_simp
    rw [integral_congr_ae (hμs.mono hq), integral_congr_ae (hνs.mono hq)] at this
    exact this
  -- all polynomials
  have hint : ∀ (ρ : Measure ℂ) [IsFiniteMeasure ρ] (n : ℕ) (Q : Polynomial ℝ),
      Integrable (fun y => Real.exp (-‖y‖ ^ 2 / 2) ^ n * Q.eval (Real.cos (p * y.arg)) * w y) ρ := by
    intro ρ _ n Q
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      Q.continuous.continuousOn
    have hQm : Measurable fun y : ℂ => Q.eval (Real.cos (p * y.arg)) := Q.continuous.measurable.comp (by fun_prop)
    refine Integrable.of_bound (((by fun_prop : Measurable fun y : ℂ => Real.exp (-‖y‖ ^ 2 / 2) ^ n).mul
      hQm).mul hwm).aestronglyMeasurable (M * Real.exp (p ^ 2 / 2)) (ae_of_all _ fun y => ?_)
    have h1 : |Real.exp (-‖y‖ ^ 2 / 2) ^ n| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg (Real.exp_pos _).le _)]
      exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖y‖]))
    have h2 : |Q.eval (Real.cos (p * y.arg))| ≤ M := hM _ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    refine mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) h1).trans h2) (hwb y) (abs_nonneg _)
      ((abs_nonneg _).trans h2)
  have hpoly : ∀ n : ℕ, ∀ Q ∈ Submodule.span ℝ (range fun k : ℕ => Polynomial.Chebyshev.U ℝ k),
      ∫ y, Real.exp (-‖y‖ ^ 2 / 2) ^ n * Q.eval (Real.cos (p * y.arg)) * w y ∂μ =
      ∫ y, Real.exp (-‖y‖ ^ 2 / 2) ^ n * Q.eval (Real.cos (p * y.arg)) * w y ∂ν := by
    intro n Q hQ
    induction hQ using Submodule.span_induction with
    | mem Q hQ =>
      obtain ⟨k, rfl⟩ := hQ
      exact hcheb n k
    | zero => simp
    | add a b _ _ iha ihb =>
      have e : ∀ y : ℂ, Real.exp (-‖y‖ ^ 2 / 2) ^ n * (a + b).eval (Real.cos (p * y.arg)) * w y =
          Real.exp (-‖y‖ ^ 2 / 2) ^ n * a.eval (Real.cos (p * y.arg)) * w y +
          Real.exp (-‖y‖ ^ 2 / 2) ^ n * b.eval (Real.cos (p * y.arg)) * w y := fun y => by
        rw [Polynomial.eval_add]; ring
      simp_rw [e]
      rw [integral_add (hint μ n a) (hint μ n b), integral_add (hint ν n a) (hint ν n b), iha, ihb]
    | smul c a _ iha =>
      have e : ∀ y : ℂ, Real.exp (-‖y‖ ^ 2 / 2) ^ n * (c • a).eval (Real.cos (p * y.arg)) * w y =
          c * (Real.exp (-‖y‖ ^ 2 / 2) ^ n * a.eval (Real.cos (p * y.arg)) * w y) := fun y => by
        rw [Polynomial.eval_smul, smul_eq_mul]; ring
      simp_rw [e]
      rw [integral_const_mul, integral_const_mul, iha]
  -- the weighted measures have the same image
  set Φ : ℂ → Icc (0 : ℝ) 1 × Icc (-1 : ℝ) 1 := fun y => (U y, C y) with hΦ
  have hΦm : Measurable Φ := hUm.prodMk hCm
  have hfin : ∀ (ρ : Measure ℂ) [IsFiniteMeasure ρ], IsFiniteMeasure (ρ.withDensity fun y => (q y : ℝ≥0∞)) := by
    intro ρ _
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top ?_
      (lintegral_mono (g := fun _ => ((Real.exp (p ^ 2 / 2)).toNNReal : ℝ≥0∞)) fun y => ?_))
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
    · exact ENNReal.coe_le_coe.2 (Real.toNNReal_mono ((le_abs_self _).trans (hwb y)))
  have := hfin μ
  have := hfin ν
  have hmap : (μ.withDensity fun y => (q y : ℝ≥0∞)).map Φ = (ν.withDensity fun y => (q y : ℝ≥0∞)).map Φ := by
    set c1 : C(Icc (0 : ℝ) 1 × Icc (-1 : ℝ) 1, ℝ) := ⟨fun z => (z.1 : ℝ), by fun_prop⟩ with hc1
    set c2 : C(Icc (0 : ℝ) 1 × Icc (-1 : ℝ) 1, ℝ) := ⟨fun z => (z.2 : ℝ), by fun_prop⟩ with hc2
    refine ext_of_monomials {c1, c2} (fun u v huv => ?_) _ _ fun f hf => ?_
    · by_cases h1 : u.1 = v.1
      · exact ⟨c2, Or.inr rfl, fun h => huv (Prod.ext h1 (Subtype.ext h))⟩
      · exact ⟨c1, Or.inl rfl, fun h => h1 (Subtype.ext h)⟩
    obtain ⟨n, m, rfl⟩ := (Submonoid.mem_closure_pair _ _ _).1 hf
    have key : ∀ (ρ : Measure ℂ), (∀ᵐ y ∂ρ, y ∈ sector θ) →
        ∫ z, (c1 ^ n * c2 ^ m) z ∂((ρ.withDensity fun y => (q y : ℝ≥0∞)).map Φ) =
          ∫ y, Real.exp (-‖y‖ ^ 2 / 2) ^ n * (Polynomial.X ^ m : Polynomial ℝ).eval (Real.cos (p * y.arg)) * w y ∂ρ := by
      intro ρ hρ
      rw [integral_map hΦm.aemeasurable (c1 ^ n * c2 ^ m).continuous.aestronglyMeasurable,
        integral_withDensity_eq_integral_smul hqm]
      refine integral_congr_ae (hρ.mono fun y hy => ?_)
      have e : (c1 ^ n * c2 ^ m) (Φ y) = Real.exp (-‖y‖ ^ 2 / 2) ^ n * Real.cos (p * y.arg) ^ m := rfl
      simp only [e, hqdef, NNReal.smul_def, Real.coe_toNNReal _ (hwpos y hy).le, smul_eq_mul,
        Polynomial.eval_pow, Polynomial.eval_X]
      ring
    rw [key μ hμs, key ν hνs]
    exact hpoly n _ (X_pow_mem_span_U m)
  -- go back
  set Ψ : Icc (0 : ℝ) 1 × Icc (-1 : ℝ) 1 → ℂ := fun z =>
    (Real.sqrt (-2 * Real.log z.1) : ℂ) * ((Real.cos (Real.arccos z.2 / p) : ℂ) +
      (Real.sin (Real.arccos z.2 / p) : ℂ) * Complex.I) with hΨ
  have hΨm : Measurable Ψ := by rw [hΨ]; fun_prop
  have hinv : ∀ y ∈ sector θ, Ψ (Φ y) = y := by
    intro y hy
    obtain ⟨hs, h2⟩ := hsec y hy
    have h1 : Real.sqrt (-2 * Real.log (Real.exp (-‖y‖ ^ 2 / 2))) = ‖y‖ := by
      rw [Real.log_exp, show -2 * (-‖y‖ ^ 2 / 2) = ‖y‖ ^ 2 by ring, Real.sqrt_sq hs.le]
    have h3 : Real.arccos (Real.cos (p * y.arg)) / p = y.arg := by
      rw [Real.arccos_cos h2.1.le h2.2.le]
      field_simp [(lt_of_lt_of_le zero_lt_one hp).ne']
    change (Real.sqrt (-2 * Real.log (Real.exp (-‖y‖ ^ 2 / 2))) : ℂ) *
      ((Real.cos (Real.arccos (Real.cos (p * y.arg)) / p) : ℂ) +
        (Real.sin (Real.arccos (Real.cos (p * y.arg)) / p) : ℂ) * Complex.I) = y
    rw [h1, h3, Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.norm_mul_cos_add_sin_mul_I y
  have hback : ∀ (ρ : Measure ℂ), (∀ᵐ y ∂ρ, y ∈ sector θ) →
      ((ρ.withDensity fun y => (q y : ℝ≥0∞)).map Φ).map Ψ = ρ.withDensity fun y => (q y : ℝ≥0∞) := by
    intro ρ hρ
    rw [Measure.map_map hΨm hΦm]
    conv_rhs => rw [← Measure.map_id (μ := ρ.withDensity fun y => (q y : ℝ≥0∞))]
    have h : ∀ᵐ y ∂(ρ.withDensity fun y => (q y : ℝ≥0∞)), y ∈ sector θ :=
      (withDensity_absolutelyContinuous _ _).ae_le hρ
    exact Measure.map_congr (h.mono fun y hy => hinv y hy)
  have heq : (μ.withDensity fun y => (q y : ℝ≥0∞)) = ν.withDensity fun y => (q y : ℝ≥0∞) := by
    rw [← hback μ hμs, ← hback ν hνs, hmap]
  have hcancel : ∀ (ρ : Measure ℂ), (∀ᵐ y ∂ρ, y ∈ sector θ) →
      (ρ.withDensity fun y => (q y : ℝ≥0∞)).withDensity (fun y => (q y : ℝ≥0∞)⁻¹) = ρ := by
    intro ρ hρ
    refine withDensity_inv_same hqm.coe_nnreal_ennreal (hρ.mono fun y hy => ?_)
      (ae_of_all _ fun y => ENNReal.coe_ne_top)
    exact ENNReal.coe_ne_zero.2 (Real.toNNReal_pos.2 (hwpos y hy)).ne'
  rw [← hcancel μ hμs, ← hcancel ν hνs, heq]

/-! ## The density of the killed motion -/

theorem continuousOn_besselI {ν : ℝ} (hν : 0 ≤ ν) {R : ℝ} (hR : 0 ≤ R) : ContinuousOn (besselI ν) (Icc 0 R) := by
  refine continuousOn_tsum (u := fun m : ℕ => (R / 2) ^ (ν + 2 * m) / (m.factorial * Real.Gamma (m + ν + 1)))
    (fun m => ?_) (besselI_bounds hν hR).1 (fun m z hz => ?_)
  · have h : 0 ≤ ν + 2 * (m : ℝ) := by positivity
    exact ((continuous_id.div_const 2).rpow_const (fun _ => Or.inr h) |>.div_const _).continuousOn
  · have hG : 0 < Real.Gamma (m + ν + 1) := Real.Gamma_pos_of_pos (by positivity)
    rw [Real.norm_of_nonneg (term_nonneg hν hz.1 m)]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (by linarith [hz.1]) (by linarith [hz.2]) (by positivity)) (by positivity)

theorem continuousOn_coneKernel {θ t : ℝ} (hθ : θ ∈ Ioo 0 π) (ht : 0 < t) (x : ℂ) :
    ContinuousOn (coneKernel θ t x) (sector θ) := by
  intro y₀ hy₀
  have hp := one_le_expo hθ
  have hp0 : 0 ≤ π / θ := le_trans zero_le_one hp
  set V : Set ℂ := sector θ ∩ Metric.ball 0 (‖y₀‖ + 1) with hV
  have hVo : IsOpen V := (isOpen_sector hθ).inter Metric.isOpen_ball
  have hy₀V : y₀ ∈ V := ⟨hy₀, by rw [mem_ball_zero_iff]; linarith⟩
  set R : ℝ := ‖x‖ * (‖y₀‖ + 1) / t with hR
  have hR0 : 0 ≤ R := by positivity
  have harg : ContinuousOn Complex.arg V := fun y hy =>
    (Complex.continuousAt_arg (Or.inr (im_pos_of_sector hθ hy.1).ne')).continuousWithinAt
  have hz : MapsTo (fun y : ℂ => ‖x‖ * ‖y‖ / t) V (Icc 0 R) := by
    intro y hy
    have h1 : ‖y‖ < ‖y₀‖ + 1 := mem_ball_zero_iff.1 hy.2
    exact ⟨by positivity, div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1.le (norm_nonneg _)) ht.le⟩
  have hsum : ContinuousOn (fun y : ℂ => ∑' j : ℕ, besselI (((j : ℝ) + 1) * (π / θ)) (‖x‖ * ‖y‖ / t) *
      Real.sin (((j : ℝ) + 1) * (π / θ) * x.arg) * Real.sin (((j : ℝ) + 1) * (π / θ) * y.arg)) V := by
    refine continuousOn_tsum (u := fun j : ℕ => besselI (((j : ℝ) + 1) * (π / θ)) R) (fun j => ?_)
      (summable_besselI hp hR0) (fun j y hy => ?_)
    · have hν : 0 ≤ ((j : ℝ) + 1) * (π / θ) := mul_nonneg (by positivity) hp0
      refine (((continuousOn_besselI hν hR0).comp (by fun_prop) hz).mul continuousOn_const).mul ?_
      exact Real.continuous_sin.comp_continuousOn (continuousOn_const.mul harg)
    · have hν : 0 ≤ ((j : ℝ) + 1) * (π / θ) := mul_nonneg (by positivity) hp0
      rw [Real.norm_eq_abs]
      refine (abs_term_le hν (hz hy).1).trans ?_
      exact besselI_mono hν (hz hy).1 hR0 (hz hy).2
  have hcont : ContinuousOn (coneKernel θ t x) V := by
    have h : ContinuousOn (fun y : ℂ => 2 / (θ * t) * Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * t))) V := by
      fun_prop
    exact h.mul hsum
  exact (hcont.continuousAt (hVo.mem_nhds hy₀V)).continuousWithinAt

section law
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The killed law plus the negative part of the kernel is the positive part of the kernel. -/
theorem law_add_neg {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {B : ℝ≥0 → Ω → ℂ} (hB : IsPlanarBrownian 𝓕 B P) {x : ℂ}
    (hx : ∀ ω, B 0 ω = x) (hxG : x ∈ sector θ) (t : ℝ≥0) (ht : 0 < t) :
    (P.restrict {ω | (t : ℝ≥0∞) < exitTime (sector θ) (B · ω)}).map (B t) +
        (volume.restrict (sector θ)).withDensity (fun y => ENNReal.ofReal (-coneKernel θ t x y)) =
      (volume.restrict (sector θ)).withDensity fun y => ENNReal.ofReal (coneKernel θ t x y) := by
  have hprob := hB.isProbabilityMeasure
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  set S : Set Ω := {ω | (t : ℝ≥0∞) < exitTime (sector θ) (B · ω)} with hS
  set f : ℂ → ℝ := coneKernel θ t x with hf
  set lam : Measure ℂ := volume.restrict (sector θ) with hlam
  have hfm : Measurable f := measurable_coneKernel hθ x
  have hfi : Integrable f lam := integrableOn_coneKernel hθ ht' x
  have hBm : Measurable (B t) := (hB.measurable t).mono (𝓕.le t) le_rfl
  have h1 : IsFiniteMeasure (lam.withDensity fun y => ENNReal.ofReal (f y)) :=
    isFiniteMeasure_withDensity_ofReal hfi.2
  have h2 : IsFiniteMeasure (lam.withDensity fun y => ENNReal.ofReal (-f y)) :=
    isFiniteMeasure_withDensity_ofReal hfi.neg.2
  have hlam0 : lam (sector θ)ᶜ = 0 := by
    rw [hlam, Measure.restrict_apply (measurableSet_sector θ).compl, compl_inter_self, measure_empty]
  have hκ0 : (P.restrict S).map (B t) (sector θ)ᶜ = 0 := by
    rw [Measure.map_apply hBm (measurableSet_sector θ).compl,
      Measure.restrict_apply (hBm (measurableSet_sector θ).compl)]
    refine measure_mono_null (t := ∅) (fun ω hω => ?_) measure_empty
    refine hω.1 (by_contra fun h => ?_)
    have h3 : exitTime (sector θ) (B · ω) ≤ (t : ℝ≥0∞) := iInf₂_le t h
    exact absurd hω.2 (not_lt.2 h3)
  refine measure_ext_testFn hθ _ _ ?_ (withDensity_absolutelyContinuous _ _ hlam0) fun j hj d hd => ?_
  · rw [Measure.add_apply, hκ0, withDensity_absolutelyContinuous _ _ hlam0, add_zero]
  set g : ℂ → ℝ := testFn (j * (π / θ)) d 0 with hg
  have hν : 0 < (j : ℝ) * (π / θ) := nu_pos hθ hj
  have hgm : Measurable g := measurable_testFn _ _ _
  set K : ℝ := Real.exp ((j * (π / θ)) ^ 2 / (2 * d)) with hK
  have hgb : ∀ y, ‖g y‖ ≤ K := by
    intro y
    rw [Real.norm_eq_abs]
    refine (abs_testFn_zero_le y).trans ?_
    refine (mul_le_mul_of_nonneg_right (rpow_le_exp (norm_nonneg _) hν.le) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h7 : 0 ≤ (d * ‖y‖ - j * (π / θ)) ^ 2 / (2 * d) := by positivity
    have h8 : (d * ‖y‖ - j * (π / θ)) ^ 2 / (2 * d) =
        (j * (π / θ)) ^ 2 / (2 * d) - (‖y‖ * (j * (π / θ)) + -d * ‖y‖ ^ 2 / 2) := by
      field_simp
      ring
    linarith
  have hgi : ∀ (ρ : Measure ℂ) [IsFiniteMeasure ρ], Integrable g ρ := fun ρ _ =>
    Integrable.of_bound hgm.aestronglyMeasurable K (ae_of_all _ hgb)
  have hκ : ∫ y, g y ∂((P.restrict S).map (B t)) = testFn (j * (π / θ)) d t x := by
    rw [integral_map hBm.aemeasurable hgm.aestronglyMeasurable]
    exact integral_testFn_killed hθ hd.le j hj hB hx hxG t
  have hw : ∀ h : ℂ → ℝ, Measurable h →
      ∫ y, g y ∂(lam.withDensity fun y => ENNReal.ofReal (h y)) = ∫ y, max (h y) 0 * g y ∂lam := by
    intro h hh
    rw [integral_withDensity_eq_integral_toReal_smul hh.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  have hmax : ∀ h : ℂ → ℝ, Measurable h → Integrable h lam → Integrable (fun y => max (h y) 0 * g y) lam := by
    intro h hh hi
    refine (hi.pos_part.bdd_mul (c := K) hgm.aestronglyMeasurable (ae_of_all _ hgb)).congr
      (ae_of_all _ fun y => mul_comm _ _)
  rw [integral_add_measure (hgi _) (hgi _), hκ, hw (fun y => -f y) hfm.neg, hw f hfm,
    ← integral_coneKernel_testFn hθ ht' hd.le j hj hxG]
  change ∫ y, f y * g y ∂lam + ∫ y, max (-f y) 0 * g y ∂lam = ∫ y, max (f y) 0 * g y ∂lam
  have hfg : Integrable (fun y => f y * g y) lam :=
    (hfi.bdd_mul (c := K) hgm.aestronglyMeasurable (ae_of_all _ hgb)).congr (ae_of_all _ fun y => mul_comm _ _)
  rw [← integral_add hfg (hmax (fun y => -f y) hfm.neg hfi.neg)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  rcases le_total 0 (f y) with h | h
  · simp only [max_eq_left h, max_eq_right (neg_nonpos.2 h), zero_mul, add_zero]
  · simp only [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_mul]; ring

end law

/-- The kernel is nonnegative in the sector. -/
theorem coneKernel_nonneg {θ t : ℝ} (hθ : θ ∈ Ioo 0 π) (ht : 0 < t) {x y : ℂ} (hx : x ∈ sector θ) (hy : y ∈ sector θ) :
    0 ≤ coneKernel θ t x y := by
  obtain ⟨Ω, mΩ, P, 𝓕, B, hB, h0⟩ := exists_isPlanarBrownian x
  set f : ℂ → ℝ := coneKernel θ t x with hf
  have hfm : Measurable f := measurable_coneKernel hθ x
  have htt : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.le
  have key := law_add_neg hθ hB h0 hx t.toNNReal (Real.toNNReal_pos.2 ht)
  rw [htt, ← hf] at key
  set N : Set ℂ := sector θ ∩ {y | f y < 0} with hN
  have hNm : MeasurableSet N := (measurableSet_sector θ).inter (hfm measurableSet_Iio)
  have h1 : (volume.restrict (sector θ)).withDensity (fun y => ENNReal.ofReal (f y)) N = 0 := by
    rw [withDensity_apply _ hNm]
    exact setLIntegral_eq_zero hNm fun z hz => ENNReal.ofReal_of_nonpos hz.2.le
  have h2 : (volume.restrict (sector θ)).withDensity (fun y => ENNReal.ofReal (-f y)) N = 0 := by
    rw [← key, Measure.add_apply] at h1
    exact (add_eq_zero.1 h1).2
  rw [withDensity_apply _ hNm] at h2
  have h3 : (volume.restrict (sector θ)) N = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    have h4 := (setLIntegral_eq_zero_iff hNm hfm.neg.ennreal_ofReal).1 h2
    refine h4.mono fun z hz hzN => ?_
    have h5 : -f z ≤ 0 := ENNReal.ofReal_eq_zero.1 (hz hzN)
    exact absurd hzN.2 (not_lt.2 (by linarith : (0 : ℝ) ≤ f z))
  rw [Measure.restrict_apply hNm, inter_eq_left.2 (show N ⊆ sector θ from inter_subset_left)] at h3
  have hNo : IsOpen N :=
    (continuousOn_coneKernel hθ ht x).isOpen_inter_preimage (isOpen_sector hθ) isOpen_Iio
  have hNe : N = ∅ := hNo.measure_eq_zero_iff volume |>.1 h3
  by_contra h
  have : y ∈ N := ⟨hy, not_le.1 h⟩
  rw [hNe] at this
  exact this

/-- **C2.** The law of `B_t` on `{t < τ}` has the density `P_t(x,·)` on the sector. -/
theorem C2_killed_density {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {B : ℝ≥0 → Ω → ℂ} (hB : IsPlanarBrownian 𝓕 B P) {x : ℂ}
    (hx : ∀ ω, B 0 ω = x) (hxG : x ∈ sector θ) (t : ℝ≥0) (ht : 0 < t) :
    (P.restrict {ω | (t : ℝ≥0∞) < exitTime (sector θ) (B · ω)}).map (B t) =
      (volume.restrict (sector θ)).withDensity fun y => ENNReal.ofReal (coneKernel θ t x y) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have key := law_add_neg hθ hB hx hxG t ht
  have h0 : (volume.restrict (sector θ)).withDensity (fun y => ENNReal.ofReal (-coneKernel θ t x y)) = 0 := by
    rw [← withDensity_zero (μ := volume.restrict (sector θ))]
    refine withDensity_congr_ae ((ae_restrict_mem (measurableSet_sector θ)).mono fun y hy => ?_)
    exact ENNReal.ofReal_of_nonpos (neg_nonpos.2 (coneKernel_nonneg hθ ht' hxG hy))
  rwa [h0, add_zero] at key

end MoT.Pf.S02_C2iii
