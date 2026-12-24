import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N9_3_OneLaunch

/-!
# 2.C10a, part A: polar decomposition of a measure which is homogeneous under a scaling (general)

`T l` (`l > 0`) is a multiplicative action on `X`, `r (T l q) = l r q`, and the image of `ν` under `T l` is `l^p ν`. Then `ν` is, up to the
factor `K/p`, the image of `K l^{-1-p} dl ⊗ ν(· ; r > 1)` under `(l,q) ↦ T l (T (1/r q) q)`. Only Tonelli and one change of variables.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace MoT.S02C10A

lemma lint_scale (g : ℝ → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    ∫⁻ l in Ioi (0 : ℝ), g l = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal r * g (r * u) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ)) (f := fun u => r * u) (f' := fun _ => r) measurableSet_Ioi
    (fun x _ => by simpa using ((hasDerivAt_id x).const_mul r).hasDerivWithinAt) (fun x _ y _ h => mul_left_cancel₀ hr.ne' h) g
  rw [abs_of_pos hr] at h
  rw [← h]
  congr 2
  ext x
  exact ⟨fun hx => ⟨x / r, div_pos hx hr, mul_div_cancel₀ x hr.ne'⟩, fun ⟨u, hu, e⟩ => e ▸ mul_pos hr hu⟩

lemma lint_pow {p K x : ℝ} (hp : 0 < p) (hK : 0 < K) (hx : 0 < x) :
    ∫⁻ u in Ioi (0 : ℝ), (Iio x).indicator (fun u => ENNReal.ofReal (K * u ^ (p - 1) * x ^ (-p))) u = ENNReal.ofReal (K / p) := by
  have hi : IntegrableOn (fun u : ℝ => K * u ^ (p - 1) * x ^ (-p)) (Ioc 0 x) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
    exact ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul K).mul_const _
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hi]
  · rw [← intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]
    congr 1
    have : x ^ p * x ^ (-p) = 1 := by rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
    calc K * (x ^ p / p) * x ^ (-p) = K / p * (x ^ p * x ^ (-p)) := by ring
      _ = K / p := by rw [this, mul_one]
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun u hu => ?_)
    have := Real.rpow_nonneg hu.1.le (p - 1)
    have := Real.rpow_nonneg hx.le (-p)
    simp only [Pi.zero_apply]
    positivity

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν] {T : ℝ → X → X} {r : X → ℝ} {p K : ℝ}

theorem polar (hT : Measurable fun x : ℝ × X => T x.1 x.2) (hTT : ∀ l m : ℝ, 0 < l → 0 < m → ∀ q, T l (T m q) = T (l * m) q)
    (hr : Measurable r) (hrT : ∀ l : ℝ, 0 < l → ∀ q, r (T l q) = l * r q) (hpos : ∀ᵐ q ∂ν, 0 < r q)
    (hsc : ∀ l : ℝ, 0 < l → ν.map (T l) = ENNReal.ofReal (l ^ p) • ν) (hp : 0 < p) (hK : 0 < K) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (K * l ^ (-1 - p)) * ∫⁻ q in {q | 1 < r q}, f (T l (T (r q)⁻¹ q)) ∂ν =
      ENNReal.ofReal (K / p) * ∫⁻ q, f q ∂ν := by
  have hS : MeasurableSet {q | 1 < r q} := measurableSet_lt measurable_const hr
  have hTl : ∀ l, Measurable (T l) := fun l => hT.comp measurable_prodMk_left
  have m1 : Measurable fun x : ℝ × X => ENNReal.ofReal (K * x.1 ^ (-1 - p)) * f (T (x.1 * (r x.2)⁻¹) x.2) := by
    refine Measurable.mul (by fun_prop) (hf.comp (hT.comp (Measurable.prodMk ?_ measurable_snd)))
    exact measurable_fst.mul (hr.comp measurable_snd).inv
  have m2 : Measurable fun x : ℝ × X => ENNReal.ofReal (K * x.1 ^ (-1 - p)) * (ENNReal.ofReal (r x.2 ^ (-p)) * f (T x.1 x.2)) := by
    have := hf.comp hT
    have h2 : Measurable fun x : ℝ × X => r x.2 ^ (-p) := (hr.comp measurable_snd).pow_const _
    exact Measurable.mul (by fun_prop) (h2.ennreal_ofReal.mul this)
  have m3 : Measurable fun x : ℝ × X =>
      (Iio (r x.2)).indicator (fun u => ENNReal.ofReal (K * u ^ (p - 1) * r x.2 ^ (-p))) x.1 * f x.2 := by
    have h2 : Measurable fun x : ℝ × X => r x.2 ^ (-p) := (hr.comp measurable_snd).pow_const _
    have h3 : Measurable fun x : ℝ × X => ENNReal.ofReal (K * x.1 ^ (p - 1) * r x.2 ^ (-p)) := by fun_prop
    exact (h3.indicator (measurableSet_lt measurable_fst (hr.comp measurable_snd))).mul (hf.comp measurable_snd)
  calc ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (K * l ^ (-1 - p)) * ∫⁻ q in {q | 1 < r q}, f (T l (T (r q)⁻¹ q)) ∂ν
      = ∫⁻ l in Ioi (0 : ℝ), ∫⁻ q in {q | 1 < r q}, ENNReal.ofReal (K * l ^ (-1 - p)) * f (T (l * (r q)⁻¹) q) ∂ν := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun hS fun q hq => ?_
        rw [hTT l _ hl (inv_pos.2 (one_pos.trans hq))]
    _ = ∫⁻ q in {q | 1 < r q}, (∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (K * l ^ (-1 - p)) * f (T (l * (r q)⁻¹) q)) ∂ν :=
        lintegral_lintegral_swap m1.aemeasurable
    _ = ∫⁻ q in {q | 1 < r q}, (∫⁻ u in Ioi (0 : ℝ),
          ENNReal.ofReal (K * u ^ (-1 - p)) * (ENNReal.ofReal (r q ^ (-p)) * f (T u q))) ∂ν := by
        refine setLIntegral_congr_fun hS fun q hq => ?_
        have h0 : 0 < r q := one_pos.trans hq
        rw [lint_scale _ h0]
        refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        have hu : 0 < u := hu
        rw [mul_comm (r q) u, mul_inv_cancel_right₀ h0.ne', ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul h0.le,
          ← ENNReal.ofReal_mul (mul_nonneg hK.le (Real.rpow_nonneg hu.le _)), Real.mul_rpow hu.le h0.le]
        congr 2
        rw [show -p = 1 + (-1 - p) by ring, Real.rpow_add h0, Real.rpow_one]
        ring
    _ = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ q in {q | 1 < r q}, ENNReal.ofReal (K * u ^ (-1 - p)) * (ENNReal.ofReal (r q ^ (-p)) * f (T u q)) ∂ν :=
        (lintegral_lintegral_swap m2.aemeasurable).symm
    _ = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ q, (Iio (r q)).indicator (fun u => ENNReal.ofReal (K * u ^ (p - 1) * r q ^ (-p))) u * f q ∂ν := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        have hu : 0 < u := hu
        have hup : 0 < u ^ p := Real.rpow_pos_of_pos hu p
        set G : X → ℝ≥0∞ := fun q => (Iio (r q)).indicator (fun u => ENNReal.ofReal (K * u ^ (p - 1) * r q ^ (-p))) u * f q with hG
        have hGm : Measurable G := m3.comp measurable_prodMk_left
        have e1 : ∫⁻ q, G q ∂ν.map (T u) = ENNReal.ofReal (u ^ p) * ∫⁻ q, G q ∂ν := by
          rw [hsc u hu, lintegral_smul_measure, smul_eq_mul]
        rw [lintegral_map hGm (hTl u)] at e1
        refine (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hup).ne' ENNReal.ofReal_ne_top).1 (Eq.trans ?_ e1)
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hS]
        refine lintegral_congr_ae (hpos.mono fun q hq => ?_)
        simp only [hG, hrT u hu]
        by_cases h1 : 1 < r q
        · rw [indicator_of_mem (show q ∈ {q | 1 < r q} from h1), indicator_of_mem (show u ∈ Iio (u * r q) from by
            simpa using mul_lt_mul_of_pos_left h1 hu), ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hup.le,
            ← ENNReal.ofReal_mul (mul_nonneg hup.le (mul_nonneg hK.le (Real.rpow_nonneg hu.le _))), Real.mul_rpow hu.le hq.le]
          congr 2
          have a1 : u ^ p * u ^ (-1 - p) = u ^ (p - 1) * u ^ (-p) := by
            rw [← Real.rpow_add hu, ← Real.rpow_add hu]; congr 1; ring
          linear_combination K * r q ^ (-p) * a1
        · rw [indicator_of_notMem (show q ∉ {q | 1 < r q} from h1), indicator_of_notMem (show u ∉ Iio (u * r q) from fun h => h1 (by
            have h : u < u * r q := h
            exact (lt_mul_iff_one_lt_right hu).1 h)), zero_mul]
    _ = ∫⁻ q, (∫⁻ u in Ioi (0 : ℝ), (Iio (r q)).indicator (fun u => ENNReal.ofReal (K * u ^ (p - 1) * r q ^ (-p))) u * f q) ∂ν :=
        lintegral_lintegral_swap m3.aemeasurable
    _ = ENNReal.ofReal (K / p) * ∫⁻ q, f q ∂ν := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr_ae (hpos.mono fun q hq => ?_)
        beta_reduce
        rw [lintegral_mul_const _ (Measurable.indicator (by fun_prop) measurableSet_Iio), lint_pow hp hK hq]

end MoT.S02C10A
