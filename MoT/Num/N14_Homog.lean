import Mathlib

/-! # 14.3: a homogeneous measure on the positive ray has a power density -/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace MoT.N14

/-- A measure on `(0,∞)`, finite on compact intervals, with `∫ φ dμ = a^d ∫ φ(a t) dμ` for all `a > 0` is `C x^(d-1) dx`. -/
theorem homogeneous_eq (d : ℝ) (μ : Measure ℝ) (hfin : ∀ x y : ℝ, 0 < x → μ (Icc x y) < ⊤) (h0 : μ (Iic 0) = 0)
    (hs : ∀ a : ℝ, 0 < a → ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
      ∫⁻ t, φ t ∂μ = ENNReal.ofReal (a ^ d) * ∫⁻ t, φ (a * t) ∂μ) :
    ∃ C : ℝ, 0 ≤ C ∧ μ = (volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (C * x ^ (d - 1))) := by
  have hpos : ∀ᵐ t ∂μ, 0 < t := by
    rw [ae_iff]
    have : {t : ℝ | ¬0 < t} = Iic 0 := by ext; simp
    rw [this]; exact h0
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (-d)) with hw
  have hwm : Measurable w := (measurable_id.pow_const _).ennreal_ofReal
  set ν : Measure ℝ := (μ.withDensity w).map Real.log with hν
  have hνint : ∀ ψ : ℝ → ℝ≥0∞, Measurable ψ → ∫⁻ u, ψ u ∂ν = ∫⁻ t, w t * ψ (Real.log t) ∂μ := by
    intro ψ hψ
    rw [hν, lintegral_map hψ Real.measurable_log,
      lintegral_withDensity_eq_lintegral_mul μ hwm (g := fun t => ψ (Real.log t)) (hψ.comp Real.measurable_log)]
    rfl
  have hinv : ∀ b : ℝ, ν.map (fun u => b + u) = ν := by
    intro b
    refine Measure.ext_of_lintegral _ fun ψ hψ => ?_
    rw [lintegral_map hψ (measurable_const_add b), hνint (fun u => ψ (b + u)) (hψ.comp (measurable_const_add b)), hνint ψ hψ]
    have ha : 0 < Real.exp b := Real.exp_pos b
    rw [hs _ ha (fun t => w t * ψ (Real.log t)) (hwm.mul (hψ.comp Real.measurable_log)),
      ← lintegral_const_mul _ ((show Measurable fun t => w (Real.exp b * t) * ψ (Real.log (Real.exp b * t)) from
        (hwm.comp (measurable_const_mul _)).mul (hψ.comp (Real.measurable_log.comp (measurable_const_mul _)))))]
    refine lintegral_congr_ae ?_
    filter_upwards [hpos] with t ht
    have h1 : Real.log (Real.exp b * t) = b + Real.log t := by
      rw [Real.log_mul ha.ne' ht.ne', Real.log_exp]
    have h2 : ENNReal.ofReal (Real.exp b ^ d) * w (Real.exp b * t) = w t := by
      simp only [hw]
      rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow ha.le ht.le, ← mul_assoc, ← Real.rpow_add ha,
        add_neg_cancel, Real.rpow_zero, one_mul]
    rw [h1, ← mul_assoc, h2]
  have hloc : IsFiniteMeasureOnCompacts ν := by
    refine ⟨fun K hK => ?_⟩
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    have hsub : K ⊆ Icc (-r) r := by
      intro x hx
      have := hr hx
      rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_le] at this
      exact this
    refine (measure_mono hsub).trans_lt ?_
    rw [← lintegral_indicator_one measurableSet_Icc, hνint ((Icc (-r) r).indicator 1) (measurable_one.indicator measurableSet_Icc)]
    refine lt_of_le_of_lt (lintegral_mono_ae (g := (Icc (Real.exp (-r)) (Real.exp r)).indicator
      fun _ => ENNReal.ofReal (max (Real.exp (-r) ^ (-d)) (Real.exp r ^ (-d)))) ?_) ?_
    · filter_upwards [hpos] with t ht
      by_cases hm : Real.log t ∈ Icc (-r) r
      · have h1 : Real.exp (-r) ≤ t := by rw [← Real.exp_log ht]; exact Real.exp_le_exp.2 hm.1
        have h2 : t ≤ Real.exp r := by rw [← Real.exp_log ht]; exact Real.exp_le_exp.2 hm.2
        rw [indicator_of_mem hm, indicator_of_mem (show t ∈ Icc (Real.exp (-r)) (Real.exp r) from ⟨h1, h2⟩), Pi.one_apply, mul_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases le_total 0 (-d) with hd | hd
        · exact le_max_of_le_right (Real.rpow_le_rpow ht.le h2 hd)
        · exact le_max_of_le_left (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) h1 hd)
      · rw [indicator_of_notMem hm, mul_zero]; exact zero_le
    · rw [lintegral_indicator_const measurableSet_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin _ _ (Real.exp_pos _))
  have hleft : ν.IsAddLeftInvariant := ⟨hinv⟩
  have huniq := Measure.isAddLeftInvariant_eq_smul ν (volume : Measure ℝ)
  set c : ℝ≥0∞ := (Measure.addHaarScalarFactor ν (volume : Measure ℝ) : ℝ≥0∞) with hc
  have hνc : ν = c • (volume : Measure ℝ) := huniq
  have hcfin : c ≠ ⊤ := ENNReal.coe_ne_top
  refine ⟨c.toReal, ENNReal.toReal_nonneg, Measure.ext_of_lintegral _ fun φ hφ => ?_⟩
  have hg : Measurable fun u => ENNReal.ofReal (Real.exp u ^ d) * φ (Real.exp u) :=
    ((Real.measurable_exp.pow_const _).ennreal_ofReal).mul (hφ.comp Real.measurable_exp)
  have h1 : ∫⁻ t, φ t ∂μ = ∫⁻ u, ENNReal.ofReal (Real.exp u ^ d) * φ (Real.exp u) ∂ν := by
    rw [hνint (fun u => ENNReal.ofReal (Real.exp u ^ d) * φ (Real.exp u)) hg]
    refine lintegral_congr_ae ?_
    filter_upwards [hpos] with t ht
    simp only [hw, Real.exp_log ht]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul]
  have h2 := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ) MeasurableSet.univ
    (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn
    (fun x => ENNReal.ofReal (x ^ (d - 1)) * φ x)
  rw [image_univ, Real.range_exp, Measure.restrict_univ] at h2
  have h3 : ∫⁻ u, ENNReal.ofReal (Real.exp u ^ d) * φ (Real.exp u) =
      ∫⁻ x in Ioi 0, ENNReal.ofReal (x ^ (d - 1)) * φ x := by
    rw [h2]
    refine lintegral_congr fun u => ?_
    rw [abs_of_pos (Real.exp_pos u), ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos u).le]
    congr 2
    rw [Real.rpow_sub_one (Real.exp_pos u).ne', mul_div_cancel₀ _ (Real.exp_pos u).ne']
  have hdens : Measurable fun x : ℝ => ENNReal.ofReal (c.toReal * x ^ (d - 1)) :=
    ((measurable_id.pow_const _).const_mul _).ennreal_ofReal
  rw [h1, hνc, lintegral_smul_measure, h3, lintegral_withDensity_eq_lintegral_mul _ hdens hφ, smul_eq_mul,
    ← lintegral_const_mul' _ _ hcfin]
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hcfin, mul_assoc]

end MoT.N14
