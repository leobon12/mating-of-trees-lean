import LQGMetric.Field.MarkovGermVer2A
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The variance of the whole-plane field against a divergence

For compactly supported smooth `G₁, G₂` the logarithmic energy of `-(∂₁G₁ + ∂₂G₂)` is at most
`2π ∫ (G₁² + G₂²)`.
-/

namespace MoT.Pf.S23_P5a

open MeasureTheory ProbabilityTheory Filter Topology Metric Complex
open LQGMetric LQGMetric.MarkovGermVer
open scoped Real

/-- `-(∂₁G₁ + ∂₂G₂)`. -/
noncomputable def negDiv (G₁ G₂ : ℂ → ℝ) (x : ℂ) : ℝ := -(fderiv ℝ G₁ x 1 + fderiv ℝ G₂ x I)

lemma contDiff_dir {G : ℂ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (v : ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => fderiv ℝ G x v :=
  (hG.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by rfl)).clm_apply contDiff_const

lemma sq_add_sq_le_norm_sq (L : ℂ →L[ℝ] ℝ) : L 1 ^ 2 + L I ^ 2 ≤ ‖L‖ ^ 2 := by
  have h1 : L (L 1 • (1 : ℂ) + L I • I) = L 1 ^ 2 + L I ^ 2 := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have h2 : ‖L 1 • (1 : ℂ) + L I • I‖ ^ 2 = L 1 ^ 2 + L I ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have h3 : L 1 ^ 2 + L I ^ 2 ≤ ‖L‖ * ‖L 1 • (1 : ℂ) + L I • I‖ := by
    rw [← h1]
    refine le_trans (le_abs_self _) ?_
    rw [h1, ← h1]
    exact L.le_opNorm _
  nlinarith [sq_nonneg (‖L‖ - ‖L 1 • (1 : ℂ) + L I • I‖), norm_nonneg L,
    norm_nonneg (L 1 • (1 : ℂ) + L I • I)]

/-- Integration by parts against a compactly supported function. -/
lemma integral_mul_dir {f G : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hGc : HasCompactSupport G) (v : ℂ) :
    ∫ x, f x * fderiv ℝ G x v = -∫ x, fderiv ℝ f x v * G x := by
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hG.differentiable (by simp) x)
  · exact ((contDiff_dir hf v).continuous.mul hG.continuous).integrable_of_hasCompactSupport
      hGc.mul_left
  · exact (hf.continuous.mul (contDiff_dir hG v).continuous).integrable_of_hasCompactSupport
      (hGc.fderiv_apply ℝ v).mul_left
  · exact (hf.continuous.mul hG.continuous).integrable_of_hasCompactSupport hGc.mul_left

section

variable {G₁ G₂ : ℂ → ℝ} (h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G₁) (c1 : HasCompactSupport G₁)
  (h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G₂) (c2 : HasCompactSupport G₂)

include h1 h2 in
lemma contDiff_negDiv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (negDiv G₁ G₂) :=
  ((contDiff_dir h1 1).add (contDiff_dir h2 I)).neg

include c1 c2 in
lemma hasCompactSupport_negDiv : HasCompactSupport (negDiv G₁ G₂) :=
  ((c1.fderiv_apply ℝ 1).add (c2.fderiv_apply ℝ I)).neg

include h1 c1 h2 c2 in
lemma integral_negDiv_mul {f : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ∫ x, negDiv G₁ G₂ x * f x =
      (∫ x, fderiv ℝ f x 1 * G₁ x) + ∫ x, fderiv ℝ f x I * G₂ x := by
  have i1 : Integrable fun x => f x * fderiv ℝ G₁ x 1 :=
    (hf.continuous.mul (contDiff_dir h1 1).continuous).integrable_of_hasCompactSupport
      (c1.fderiv_apply ℝ 1).mul_left
  have i2 : Integrable fun x => f x * fderiv ℝ G₂ x I :=
    (hf.continuous.mul (contDiff_dir h2 I).continuous).integrable_of_hasCompactSupport
      (c2.fderiv_apply ℝ I).mul_left
  have e : (fun x => negDiv G₁ G₂ x * f x) =
      fun x => -(f x * fderiv ℝ G₁ x 1 + f x * fderiv ℝ G₂ x I) := by
    funext x
    unfold negDiv
    ring
  rw [e, integral_neg, integral_add i1 i2, integral_mul_dir hf h1 c1, integral_mul_dir hf h2 c2]
  ring

include h1 c1 h2 c2 in
lemma integral_negDiv : ∫ x, negDiv G₁ G₂ x = 0 := by
  have := integral_negDiv_mul h1 c1 h2 c2 (f := fun _ => 1) contDiff_const
  simpa using this

/-- `-(∂₁G₁ + ∂₂G₂)` as a mean-zero test function. -/
noncomputable def divTest : TestC0 :=
  ⟨⟨negDiv G₁ G₂, contDiff_negDiv h1 h2, hasCompactSupport_negDiv c1 c2, Set.subset_univ _⟩,
    integral_negDiv h1 c1 h2 c2⟩

lemma coe_divTest : ((divTest h1 c1 h2 c2).1 : ℂ → ℝ) = negDiv G₁ G₂ := rfl

set_option maxHeartbeats 600000 in
include h1 c1 h2 c2 in
/-- The logarithmic energy of a divergence. -/
theorem logCov_negDiv_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    (hh : IsWholePlaneGFF h P) :
    logCov (negDiv G₁ G₂) (negDiv G₁ G₂) ≤ 2 * π * ∫ x, (G₁ x ^ 2 + G₂ x ^ 2) := by
  set Ψ := negDiv G₁ G₂ with hΨ
  set ψ := divTest h1 c1 h2 c2 with hψ
  set u := MarkovGermVer.logPot Ψ with hu
  set A := ∫ x, (G₁ x ^ 2 + G₂ x ^ 2) with hA
  have hus : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u := contDiff_logPot ψ.1
  have hE : logCov Ψ Ψ = ∫ x, Ψ x * u x := by
    unfold logCov
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hu, MarkovGermVer.logPot]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  obtain ⟨C, R₀, hR₀, hC⟩ := abs_logPot_le ψ
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hbs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b := b.contDiff
  obtain ⟨M, hM⟩ := (hbs.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv ℝ)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  obtain ⟨r, hr⟩ := ((c1.isCompact.union c2.isCompact).union
    ψ.1.hasCompactSupport.isCompact).isBounded.subset_closedBall (0 : ℂ)
  -- the bound with the error of the cut-off
  have key : ∀ R : ℝ, max (max r R₀) 0 < R →
      logCov Ψ Ψ ≤ 2 * π * A + (2 * π)⁻¹ * (C ^ 2 * M ^ 2 * π * 4) / R ^ 2 := by
    intro R hR
    have hR0 : 0 < R := lt_of_le_of_lt (le_max_right _ _) hR
    have hrR : r < R := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hR
    have hR₀R : R₀ < R := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hR
    set χ : ℂ → ℝ := fun x => b (R⁻¹ • x) with hχ
    have hχs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ :=
      hbs.comp (contDiff_const_smul R⁻¹)
    have hχc : HasCompactSupport χ := b.hasCompactSupport.comp_smul (inv_ne_zero hR0.ne')
    have hnorm : ∀ x : ℂ, ‖R⁻¹ • x‖ = ‖x‖ / R := fun x => by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR0, inv_mul_eq_div]
    have hone : ∀ x : ℂ, ‖x‖ < R → χ =ᶠ[𝓝 x] fun _ => 1 := by
      intro x hx
      have : ∀ᶠ y : ℂ in 𝓝 x, ‖y‖ < R := (continuous_norm.tendsto x).eventually_lt_const hx
      filter_upwards [this] with y hy
      refine b.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, hnorm]
      exact (div_le_one hR0).2 hy.le
    have hsub : ∀ x, x ∈ tsupport G₁ ∨ x ∈ tsupport G₂ ∨ x ∈ tsupport (ψ.1 : ℂ → ℝ) →
        ‖x‖ < R := by
      intro x hx
      have : x ∈ tsupport G₁ ∪ tsupport G₂ ∪ tsupport (ψ.1 : ℂ → ℝ) := by
        rcases hx with h | h | h
        · exact .inl (.inl h)
        · exact .inl (.inr h)
        · exact .inr h
      exact lt_of_le_of_lt (mem_closedBall_zero_iff.1 (hr this)) hrR
    have hχ1 : ∀ x ∈ tsupport (ψ.1 : ℂ → ℝ), χ x = 1 := fun x hx =>
      (hone x (hsub x (.inr (.inr hx)))).self_of_nhds
    set w : ℂ → ℝ := fun x => χ x * u x with hw
    have hws : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w := hχs.mul hus
    have hwc : HasCompactSupport w := hχc.mul_right
    have hIw : ∫ x, Ψ x * u x = ∫ x, Ψ x * w x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ tsupport (ψ.1 : ℂ → ℝ)
      · simp only [hw, hχ1 x hx, one_mul]
      · have h0 : Ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp only [h0, zero_mul]
    have id1 : Integrable fun x => fderiv ℝ w x 1 * G₁ x :=
      ((contDiff_dir hws 1).continuous.mul h1.continuous).integrable_of_hasCompactSupport
        c1.mul_left
    have id2 : Integrable fun x => fderiv ℝ w x I * G₂ x :=
      ((contDiff_dir hws I).continuous.mul h2.continuous).integrable_of_hasCompactSupport
        c2.mul_left
    have iG : Integrable fun x => G₁ x ^ 2 + G₂ x ^ 2 := by
      have j : ∀ {G : ℂ → ℝ}, Continuous G → HasCompactSupport G →
          Integrable fun x => G x ^ 2 := by
        intro G hG cG
        have c : HasCompactSupport fun x => G x ^ 2 :=
          cG.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
        exact (show Continuous fun x => G x ^ 2 from hG.pow 2).integrable_of_hasCompactSupport c
      exact (j h1.continuous c1).add (j h2.continuous c2)
    have iD : Integrable fun x => ‖fderiv ℝ w x‖ ^ 2 := by
      have c : HasCompactSupport fun x => ‖fderiv ℝ w x‖ ^ 2 :=
        (hwc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ => ‖L‖ ^ 2) (by simp)
      have d : Continuous fun x => ‖fderiv ℝ w x‖ ^ 2 :=
        (hws.continuous_fderiv (by simp)).norm.pow 2
      exact d.integrable_of_hasCompactSupport c
    have hyoung : ∫ x, Ψ x * u x ≤
        ∫ x, (2 * π * (G₁ x ^ 2 + G₂ x ^ 2) + (2 * π)⁻¹ * ‖fderiv ℝ w x‖ ^ 2) / 2 := by
      rw [hIw, hΨ, integral_negDiv_mul h1 c1 h2 c2 hws, ← integral_add id1 id2]
      refine integral_mono (id1.add id2) (((iG.const_mul _).add (iD.const_mul _)).div_const _)
        fun x => ?_
      have hL := sq_add_sq_le_norm_sq (fderiv ℝ w x)
      have ht : (0 : ℝ) < 2 * π := by positivity
      have y : ∀ a c : ℝ, a * c ≤ (2 * π * c ^ 2 + (2 * π)⁻¹ * a ^ 2) / 2 := by
        intro a c
        have e : (2 * π * c ^ 2 + (2 * π)⁻¹ * a ^ 2) / 2 - a * c =
            (2 * π * c - a) ^ 2 / (2 * (2 * π)) := by
          field_simp
          ring
        have : 0 ≤ (2 * π * c - a) ^ 2 / (2 * (2 * π)) := by positivity
        linarith
      have y1 := y (fderiv ℝ w x 1) (G₁ x)
      have y2 := y (fderiv ℝ w x I) (G₂ x)
      have := mul_le_mul_of_nonneg_left hL (inv_nonneg.2 ht.le)
      simp only
      linarith
    have hsplit : ∫ x, (2 * π * (G₁ x ^ 2 + G₂ x ^ 2) + (2 * π)⁻¹ * ‖fderiv ℝ w x‖ ^ 2) / 2 =
        (2 * π * A + (2 * π)⁻¹ * ∫ x, ‖fderiv ℝ w x‖ ^ 2) / 2 := by
      rw [integral_div, integral_add (iG.const_mul _) (iD.const_mul _), integral_const_mul,
        integral_const_mul]
    have hcut := gradEnergy_cut hh ψ hχs hχc hχ1
    unfold gradEnergy at hcut
    set E := ∫ x, u x ^ 2 * ‖fderiv ℝ χ x‖ ^ 2 with hEdef
    have hcut' : (2 * π)⁻¹ * ∫ x, ‖fderiv ℝ w x‖ ^ 2 =
        (∫ x, Ψ x * u x) + (2 * π)⁻¹ * E := hcut
    have hEle : E ≤ C ^ 2 * M ^ 2 * π * 4 / R ^ 2 := by
      have hpt : ∀ x, u x ^ 2 * ‖fderiv ℝ χ x‖ ^ 2 ≤
          (closedBall (0 : ℂ) (2 * R)).indicator (fun _ => (C / R) ^ 2 * (M / R) ^ 2) x := by
        intro x
        have hd : fderiv ℝ χ x = R⁻¹ • fderiv ℝ b (R⁻¹ • x) := fderiv_comp_smul R⁻¹
        have hdn : ‖fderiv ℝ χ x‖ ≤ M / R := by
          rw [hd, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR0, inv_mul_eq_div]
          exact div_le_div_of_nonneg_right (hM _) hR0.le
        rcases lt_or_ge ‖x‖ R with hx | hx
        · have : fderiv ℝ χ x = 0 := by
            rw [(hone x hx).fderiv_eq]
            simp
          rw [this, norm_zero]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
          exact Set.indicator_nonneg (fun _ _ => by positivity) _
        rcases le_or_gt ‖x‖ (2 * R) with hx2 | hx2
        · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.2 hx2)]
          have hux : |u x| ≤ C / R := by
            have h := hC x (le_trans hR₀R.le hx)
            have hC0 : 0 ≤ C := by
              have := le_trans (abs_nonneg _) h
              exact (div_nonneg_iff.1 this).elim (·.1) fun q => by
                have : 0 < ‖x‖ := lt_of_lt_of_le hR0 hx
                linarith [q.2]
            exact le_trans h (div_le_div_of_nonneg_left hC0 hR0 hx)
          have hux2 : u x ^ 2 ≤ (C / R) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hux 2
          exact mul_le_mul hux2 (pow_le_pow_left₀ (norm_nonneg _) hdn 2) (sq_nonneg _)
            (sq_nonneg _)
        · have : fderiv ℝ χ x = 0 := by
            have h0 : χ =ᶠ[𝓝 x] fun _ => 0 := by
              have : ∀ᶠ y : ℂ in 𝓝 x, 2 * R < ‖y‖ :=
                (continuous_norm.tendsto x).eventually_const_lt hx2
              filter_upwards [this] with y hy
              refine b.zero_of_le_dist ?_
              rw [dist_zero_right, hnorm]
              exact (le_div_iff₀ hR0).2 hy.le
            rw [h0.fderiv_eq]
            simp
          rw [this, norm_zero]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
          exact Set.indicator_nonneg (fun _ _ => by positivity) _
      have iI : Integrable
          ((closedBall (0 : ℂ) (2 * R)).indicator fun _ => (C / R) ^ 2 * (M / R) ^ 2) :=
        (integrable_indicator_iff measurableSet_closedBall).2
          (integrableOn_const (measure_closedBall_lt_top.ne))
      have := integral_mono_of_nonneg
        (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)) iI
        (Eventually.of_forall hpt)
      rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, measureReal_def,
        Complex.volume_closedBall] at this
      refine le_trans this (le_of_eq ?_)
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
        ENNReal.coe_toReal, NNReal.coe_real_pi]
      field_simp
      ring
    have h2π : (0 : ℝ) < (2 * π)⁻¹ := by positivity
    have hfin : (2 * π)⁻¹ * E ≤ (2 * π)⁻¹ * (C ^ 2 * M ^ 2 * π * 4) / R ^ 2 := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hEle h2π.le
    rw [hsplit, hcut', ← hE] at hyoung
    linarith
  have hlim : Tendsto (fun R : ℝ => 2 * π * A + (2 * π)⁻¹ * (C ^ 2 * M ^ 2 * π * 4) / R ^ 2)
      atTop (𝓝 (2 * π * A + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
  rw [add_zero] at hlim
  exact ge_of_tendsto hlim ((eventually_gt_atTop (max (max r R₀) 0)).mono key)

include h1 c1 h2 c2 in
/-- The variance of the whole-plane field against a divergence. -/
theorem variance_negDiv_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    (hh : IsWholePlaneGFF h P) :
    Var[fun ω => h ω (divTest h1 c1 h2 c2).1; P] ≤ 2 * π * ∫ x, (G₁ x ^ 2 + G₂ x ^ 2) := by
  have hm : AEMeasurable (fun ω => h ω (divTest h1 c1 h2 c2).1) P :=
    (hh.gaussian.aemeasurable (divTest h1 c1 h2 c2))
  rw [← covariance_self hm, hh.covariance_eq]
  exact logCov_negDiv_le h1 c1 h2 c2 hh

end

end MoT.Pf.S23_P5a
