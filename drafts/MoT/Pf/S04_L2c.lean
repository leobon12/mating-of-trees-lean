import MoT.Pf.S04_L2a
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# 4.L2 at drift zero, identities of the kernels

Chapman–Kolmogorov for the killed kernel, the decomposition at the last visit of a level, and the density of the norm of a
Gaussian vector in space.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.Pf.S04_L2

/-! ## Chapman–Kolmogorov -/

lemma integrable_g (t : ℝ≥0) : Integrable (g t) := integrable_gaussianPDFReal 0 t

lemma integrable_g_sub (t : ℝ≥0) (x : ℝ) : Integrable fun y => g t (y - x) := (integrable_g t).comp_sub_right x

lemma integral_g_sub {t : ℝ≥0} (ht : t ≠ 0) (x : ℝ) : ∫ y, g t (y - x) = 1 := by
  rw [integral_sub_right_eq_self (fun y => g t y) x]
  exact integral_gaussianPDFReal_eq_one 0 ht

lemma g_mul {s q : ℝ≥0} (hs : s ≠ 0) (hq : q ≠ 0) (x y z : ℝ) :
    g s (y - x) * g q (z - y) = g (s + q) (z - x) * g (s * q / (s + q)) (y - (q * x + s * z) / (s + q)) := by
  have hs' : (0:ℝ) < s := by exact_mod_cast pos_iff_ne_zero.2 hs
  have hq' : (0:ℝ) < q := by exact_mod_cast pos_iff_ne_zero.2 hq
  rw [g_eq, g_eq, g_eq, g_eq]
  push_cast
  have hp : (√(2 * π * s))⁻¹ * (√(2 * π * q))⁻¹ = (√(2 * π * (s + q)))⁻¹ * (√(2 * π * (s * q / (s + q))))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2
    field_simp
  have he : Real.exp (-(y - x) ^ 2 / (2 * s)) * Real.exp (-(z - y) ^ 2 / (2 * q))
      = Real.exp (-(z - x) ^ 2 / (2 * (s + q)))
        * Real.exp (-(y - (q * x + s * z) / (s + q)) ^ 2 / (2 * (s * q / (s + q)))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have : (s:ℝ) + q ≠ 0 := by positivity
    have := hs'.ne'; have := hq'.ne'
    field_simp
    ring
  calc _ = ((√(2 * π * s))⁻¹ * (√(2 * π * q))⁻¹)
        * (Real.exp (-(y - x) ^ 2 / (2 * s)) * Real.exp (-(z - y) ^ 2 / (2 * q))) := by ring
    _ = _ := by rw [hp, he]; ring

lemma integral_g_g {s q : ℝ≥0} (hs : s ≠ 0) (hq : q ≠ 0) (x z : ℝ) :
    ∫ y, g s (y - x) * g q (z - y) = g (s + q) (z - x) := by
  have h : s * q / (s + q) ≠ 0 :=
    div_ne_zero (mul_ne_zero hs hq) (fun h => hs (add_eq_zero.1 h).1)
  simp only [g_mul hs hq]
  rw [integral_const_mul, integral_g_sub h, mul_one]

lemma integrable_g_g (s q : ℝ≥0) (x z : ℝ) : Integrable fun y => g s (y - x) * g q (z - y) := by
  refine (integrable_g_sub s x).mul_bdd (c := (√(2 * π * q))⁻¹)
    ((continuous_g q).comp (by fun_prop : Continuous fun y : ℝ => z - y)).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (g_nonneg _ _)]
  exact g_le _ _

theorem ck {s q : ℝ≥0} (hs : s ≠ 0) (hq : q ≠ 0) (x z : ℝ) :
    ∫ y in Ioi (0:ℝ), k s x y * k q y z = k (s + q) x z := by
  set f : ℝ → ℝ := fun y => g s (y - x) * k q y z with hf
  have hfi : Integrable f := by
    have h1 := integrable_g_g s q x z
    have h2 := integrable_g_g s q x (-z)
    refine (h1.sub h2).congr (Eventually.of_forall fun y => ?_)
    simp only [hf, k, Pi.sub_apply]
    rw [mul_sub, ← g_neg q (-z - y), show -(-z - y) = z + y by ring]
  have hodd : ∀ y, k q (-y) z = -k q y z := fun y => by
    unfold k
    rw [sub_neg_eq_add, ← sub_eq_add_neg, neg_sub]
  have hint : ∀ y, k s x y * k q y z = f y + f (-y) := fun y => by
    simp only [hf, hodd]
    rw [← g_neg s (-y - x), show -(-y - x) = y + x by ring, k]
    ring
  simp only [hint]
  rw [integral_add hfi.integrableOn hfi.comp_neg.integrableOn, integral_comp_neg_Ioi, neg_zero, add_comm,
    ← compl_Ioi, add_comm, integral_add_compl measurableSet_Ioi hfi]
  have e : f = fun y => g s (y - x) * g q (z - y) - g s (y - x) * g q (-z - y) := by
    funext y
    simp only [hf, k]
    rw [mul_sub, ← g_neg q (-z - y), show -(-z - y) = z + y by ring]
  rw [e, integral_sub (integrable_g_g s q x z) (integrable_g_g s q x (-z)), integral_g_g hs hq, integral_g_g hs hq, k,
    ← g_neg (s + q) (-z - x), show -(-z - x) = z + x by ring]

lemma integrable_k (t : ℝ≥0) (x : ℝ) : Integrable fun y => k t x y := by
  have h : Integrable fun y => g t (y + x) := (integrable_g t).comp_add_right x
  exact (integrable_g_sub t x).sub h

lemma ck_lint {s q : ℝ≥0} (hs : s ≠ 0) (hq : q ≠ 0) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (k s x y) * ENNReal.ofReal (k q y z) = ENNReal.ofReal (k (s + q) x z) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun y => k s x y * k q y z :=
    (ae_restrict_mem measurableSet_Ioi).mono fun y hy =>
      mul_nonneg (k_nonneg _ hx (le_of_lt hy)) (k_nonneg _ (le_of_lt hy) hz)
  have hint : Integrable fun y => k s x y * k q y z := by
    refine (integrable_k s x).mul_bdd (c := (√(2 * π * q))⁻¹ + (√(2 * π * q))⁻¹)
      (measurable_k.comp (f := fun y : ℝ => (q, y, z)) (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, k]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_of_nonneg (g_nonneg _ _)] <;> exact g_le _ _
  rw [← ck hs hq, ofReal_integral_eq_lintegral_ofReal hint.integrableOn hnn]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  rw [ENNReal.ofReal_mul (k_nonneg _ hx (le_of_lt hy))]

/-- The killed kernel has mass at most one. -/
lemma mass_k (t : ℝ≥0) (x : ℝ) : ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (k t x y) ≤ 1 := by
  have h1 : ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (k t x y) ≤ ∫⁻ y, ENNReal.ofReal (g t (y - x)) := by
    refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_)
    exact sub_le_self _ (g_nonneg _ _)
  refine h1.trans ?_
  rw [lintegral_sub_right_eq_self (fun y => ENNReal.ofReal (g t y)) x]
  by_cases ht : t = 0
  · subst ht; simp [g, gaussianPDFReal_zero_var]
  · exact (lintegral_gaussianPDFReal_eq_one 0 ht).le

lemma k_diff_nonneg (t : ℝ≥0) {y b w : ℝ} (hy : 0 ≤ y) (hb : 0 ≤ b) (hw : 0 ≤ w) :
    0 ≤ k t y (b + w) - (if b < y then k t (y - b) w else 0) := by
  split_ifs with h
  · have e : k t y (b + w) - k t (y - b) w = k t (y + w - b) 0 + g t (w + y - b) - g t (b + w + y) := by
      unfold k
      rw [show b + w - y = w - (y - b) by ring, show (0:ℝ) - (y + w - b) = -(w + y - b) by ring,
        show (0:ℝ) + (y + w - b) = w + y - b by ring, g_neg]
      ring
    have e0 : k t (y + w - b) 0 = 0 := by
      unfold k; rw [zero_sub, zero_add, g_neg, sub_self]
    rw [e, e0, zero_add, sub_nonneg, g_eq, g_eq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
    exact sq_le_sq' (by linarith) (by linarith)
  · rw [sub_zero]
    exact k_nonneg _ hy (by linarith)

/-- Paths from `x` to `b + w` at time `T`: either above `b` after time `s`, or with a last visit of `b` after `s`. -/
theorem split_last {s T : ℝ≥0} (hs : s ≠ 0) (hsT : s < T) {x b w : ℝ} (hx : 0 ≤ x) (hb : 0 < b) (hw : 0 < w) :
    (∫⁻ y in Ioi b, ENNReal.ofReal (k s x y) * ENNReal.ofReal (k (T - s) (y - b) w))
      + (∫⁻ r in Ioo (s:ℝ) T, ENNReal.ofReal (k r.toNNReal x b * u (T - r.toNNReal) w))
      = ENNReal.ofReal (k T x (b + w)) := by
  set T' := T - s with hT'
  have hT'0 : T' ≠ 0 := (tsub_pos_of_lt hsT).ne'
  have hsum : s + T' = T := add_tsub_cancel_of_le hsT.le
  have h := ck_lint hs hT'0 hx (show 0 ≤ b + w by linarith)
  rw [hsum] at h
  have hmk : Measurable fun y : ℝ => ENNReal.ofReal (k s x y) :=
    ENNReal.measurable_ofReal.comp (measurable_k.comp (f := fun y : ℝ => (s, x, y)) (by fun_prop))
  have hmq : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (k p.2.toNNReal p.1 b * u (T' - p.2.toNNReal) w) := by
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
    · exact measurable_k.comp (f := fun p : ℝ × ℝ => (p.2.toNNReal, p.1, b)) (by fun_prop)
    · exact measurable_u.comp (f := fun p : ℝ × ℝ => (T' - p.2.toNNReal, w))
        ((measurable_const.sub (measurable_real_toNNReal.comp measurable_snd)).prodMk measurable_const)
  set A : ℝ → ℝ≥0∞ := fun y => (Ioi b).indicator (fun y => ENNReal.ofReal (k T' (y - b) w)) y with hA
  have hAm : Measurable A := by
    refine Measurable.indicator ?_ measurableSet_Ioi
    exact ENNReal.measurable_ofReal.comp (measurable_k.comp (f := fun y : ℝ => (T', y - b, w)) (by fun_prop))
  set B : ℝ → ℝ≥0∞ := fun y => ∫⁻ q in Ioo (0:ℝ) T', ENNReal.ofReal (k q.toNNReal y b * u (T' - q.toNNReal) w) with hB
  have hBm : Measurable B := Measurable.lintegral_prod_right' (ν := volume.restrict (Ioo (0:ℝ) T')) hmq
  have hdec : ∀ y ∈ Ioi (0:ℝ), ENNReal.ofReal (k T' y (b + w)) = A y + B y := by
    intro y hy
    have hy0 : (0:ℝ) ≤ y := le_of_lt hy
    have h1 := k_last hT'0 hy0 hb hw
    have h2 := k_diff_nonneg T' hy0 hb.le hw.le
    simp only [hB]
    rw [h1]
    have hAy : A y = ENNReal.ofReal (if b < y then k T' (y - b) w else 0) := by
      simp only [hA, indicator_apply, mem_Ioi]
      split_ifs <;> simp
    have h3 : 0 ≤ (if b < y then k T' (y - b) w else 0) := by
      split_ifs with hby
      exacts [k_nonneg _ (by linarith) hw.le, le_rfl]
    rw [hAy, ← ENNReal.ofReal_add h3 h2, add_sub_cancel]
  have h4 : ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (k s x y) * A y
      = ∫⁻ y in Ioi b, ENNReal.ofReal (k s x y) * ENNReal.ofReal (k T' (y - b) w) := by
    have e : ∀ y, ENNReal.ofReal (k s x y) * A y
        = (Ioi b).indicator (fun y => ENNReal.ofReal (k s x y) * ENNReal.ofReal (k T' (y - b) w)) y := fun y => by
      simp only [hA, indicator_apply]
      split_ifs <;> simp
    simp only [e]
    rw [setLIntegral_indicator measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi hb.le)]
  have h5 : ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (k s x y) * B y
      = ∫⁻ r in Ioo (s:ℝ) T, ENNReal.ofReal (k r.toNNReal x b * u (T - r.toNNReal) w) := by
    have e1 : ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (k s x y) * B y
        = ∫⁻ q in Ioo (0:ℝ) T', ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (k s x y)
            * ENNReal.ofReal (k q.toNNReal y b * u (T' - q.toNNReal) w) := by
      simp only [hB]
      rw [← lintegral_lintegral_swap]
      · refine lintegral_congr fun y => ?_
        exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      · exact ((hmk.comp measurable_fst).mul hmq).aemeasurable
    have e2 : ∀ q ∈ Ioo (0:ℝ) T', ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (k s x y)
          * ENNReal.ofReal (k q.toNNReal y b * u (T' - q.toNNReal) w)
        = ENNReal.ofReal (k (s + q.toNNReal) x b * u (T' - q.toNNReal) w) := by
      intro q hq
      have hq0 : q.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hq.1).ne'
      have hu := u_nonneg (T' - q.toNNReal) hw.le
      have e : ∀ y ∈ Ioi (0:ℝ), ENNReal.ofReal (k s x y) * ENNReal.ofReal (k q.toNNReal y b * u (T' - q.toNNReal) w)
          = (ENNReal.ofReal (k s x y) * ENNReal.ofReal (k q.toNNReal y b)) * ENNReal.ofReal (u (T' - q.toNNReal) w) := by
        intro y hy
        rw [ENNReal.ofReal_mul (k_nonneg _ (le_of_lt hy) hb.le), mul_assoc]
      rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        ck_lint hs hq0 hx hb.le, ← ENNReal.ofReal_mul (k_nonneg _ hx hb.le)]
    rw [e1, setLIntegral_congr_fun measurableSet_Ioo e2]
    have hshift := (measurePreserving_add_left (volume : Measure ℝ) (s:ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addLeft (s:ℝ)).measurableEmbedding
      (fun r => ENNReal.ofReal (k r.toNNReal x b * u (T - r.toNNReal) w)) (Ioo (s:ℝ) T)
    have hpre : (fun q => (s:ℝ) + q) ⁻¹' Ioo (s:ℝ) T = Ioo (0:ℝ) T' := by
      ext q
      simp only [mem_preimage, mem_Ioo, hT', NNReal.coe_sub hsT.le, lt_add_iff_pos_right]
      exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
    rw [← hshift, hpre]
    refine setLIntegral_congr_fun measurableSet_Ioo fun q hq => ?_
    have e : ((s:ℝ) + q).toNNReal = s + q.toNNReal := by
      rw [Real.toNNReal_add s.coe_nonneg hq.1.le, Real.toNNReal_coe]
    show ENNReal.ofReal (k (s + q.toNNReal) x b * u (T' - q.toNNReal) w)
      = ENNReal.ofReal (k ((s:ℝ) + q).toNNReal x b * u (T - ((s:ℝ) + q).toNNReal) w)
    rw [e, hT', tsub_add_eq_tsub_tsub]
  rw [← h4, ← h5, ← lintegral_add_left (f := fun y => ENNReal.ofReal (k s x y) * A y) (hmk.mul hAm), ← h]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  rw [hdec y hy, mul_add]

/-! ## The norm of a Gaussian vector in space -/

/-- Density at `r` of the norm of `x e + √t Z`, `Z` a standard Gaussian vector in space. -/
def rho (t : ℝ≥0) (x r : ℝ) : ℝ := if x = 0 then 2 * u t r * r else r / x * k t x r

lemma rho_nonneg (t : ℝ≥0) {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) : 0 ≤ rho t x r := by
  unfold rho
  split_ifs
  · exact mul_nonneg (mul_nonneg zero_le_two (u_nonneg t hr)) hr
  · exact mul_nonneg (div_nonneg hr hx) (k_nonneg t hx hr)

@[fun_prop]
lemma measurable_rho : Measurable fun p : ℝ≥0 × ℝ × ℝ => rho p.1 p.2.1 p.2.2 := by
  unfold rho
  refine Measurable.ite ?_ ?_ ?_
  · exact measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const
  · exact ((measurable_const.mul
      (measurable_u.comp (f := fun p : ℝ≥0 × ℝ × ℝ => (p.1, p.2.2)) (by fun_prop))).mul (by fun_prop))
  · exact ((by fun_prop : Measurable fun p : ℝ≥0 × ℝ × ℝ => p.2.2 / p.2.1)).mul measurable_k

/-- The two coordinates across: polar coordinates. -/
lemma polar_two {t : ℝ≥0} (ht : t ≠ 0) (y : ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p : ℝ × ℝ, F (y ^ 2 + p.1 ^ 2 + p.2 ^ 2) * ENNReal.ofReal (g t p.1 * g t p.2)
      = ∫⁻ r in Ioi |y|, F (r ^ 2) * ENNReal.ofReal (r / t * Real.exp (-(r ^ 2 - y ^ 2) / (2 * t))) := by
  have htr : (0:ℝ) < t := by exact_mod_cast pos_iff_ne_zero.2 ht
  set h : ℝ → ℝ≥0∞ := fun ρ => F (y ^ 2 + ρ ^ 2) * ENNReal.ofReal (ρ / (2 * π * t) * Real.exp (-ρ ^ 2 / (2 * t)))
    with hh
  have hhm : Measurable h := by rw [hh]; fun_prop
  have hgg : ∀ a c : ℝ, g t a * g t c = (2 * π * t)⁻¹ * Real.exp (-(a ^ 2 + c ^ 2) / (2 * t)) := by
    intro a c
    rw [g_eq, g_eq, mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (by positivity), ← Real.exp_add]
    congr 2; ring
  have h1 : ∫⁻ p : ℝ × ℝ, F (y ^ 2 + p.1 ^ 2 + p.2 ^ 2) * ENNReal.ofReal (g t p.1 * g t p.2)
      = ∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, h p.1 := by
    rw [← lintegral_comp_polarCoord_symm, polarCoord_target]
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    have hp1 : (0:ℝ) < p.1 := hp.1
    have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    simp only [polarCoord_symm_apply, smul_eq_mul, hh, hgg, hsq]
    rw [add_assoc, hsq, mul_left_comm, ← ENNReal.ofReal_mul hp1.le]
    congr 2; ring
  have h2 : ∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, h p.1 = ∫⁻ ρ in Ioi (0:ℝ), h ρ * ENNReal.ofReal (2 * π) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod (fun p : ℝ × ℝ => h p.1) (hhm.comp measurable_fst).aemeasurable]
    refine lintegral_congr fun ρ => ?_
    show ∫⁻ _ in Ioo (-π) π, h ρ = _
    rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
  set φ : ℝ → ℝ := fun r => √(r ^ 2 - y ^ 2) with hφ
  have hpos : ∀ r ∈ Ioi |y|, 0 < r ^ 2 - y ^ 2 := fun r hr => by
    have : |y| < |r| := lt_of_lt_of_le hr (le_abs_self r)
    exact sub_pos.2 (sq_lt_sq.2 this)
  have hr0 : ∀ r ∈ Ioi |y|, 0 < r := fun r hr => lt_of_le_of_lt (abs_nonneg y) hr
  have hd : ∀ r ∈ Ioi |y|, HasDerivWithinAt φ (r / √(r ^ 2 - y ^ 2)) (Ioi |y|) r := by
    intro r hr
    have h3 : HasDerivAt (fun r : ℝ => r ^ 2 - y ^ 2) (2 * r ^ 1) r := (hasDerivAt_pow 2 r).sub_const _
    refine ((h3.sqrt (hpos r hr).ne').congr_deriv ?_).hasDerivWithinAt
    rw [pow_one, mul_div_mul_left _ _ two_ne_zero]
  have hinj : InjOn φ (Ioi |y|) := by
    intro a ha c hc hac
    have h3 : a ^ 2 - y ^ 2 = c ^ 2 - y ^ 2 := by
      have := congrArg (fun z : ℝ => z ^ 2) hac
      simpa only [hφ, Real.sq_sqrt (hpos a ha).le, Real.sq_sqrt (hpos c hc).le] using this
    exact (pow_left_inj₀ (hr0 a ha).le (hr0 c hc).le two_ne_zero).1 (by linarith)
  have himg : φ '' Ioi |y| = Ioi 0 := by
    refine Subset.antisymm ?_ fun ρ hρ => ?_
    · rintro _ ⟨r, hr, rfl⟩
      exact Real.sqrt_pos.2 (hpos r hr)
    · have hρ0 : (0:ℝ) < ρ := hρ
      refine ⟨√(ρ ^ 2 + y ^ 2), ?_, ?_⟩
      · show |y| < √(ρ ^ 2 + y ^ 2)
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg y) (by nlinarith)
      · simp only [hφ]
        rw [Real.sq_sqrt (by positivity), add_sub_cancel_right, Real.sqrt_sq hρ0.le]
  have h4 := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj
    (fun ρ => h ρ * ENNReal.ofReal (2 * π))
  rw [himg] at h4
  rw [h1, h2, h4]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hsp : 0 < √(r ^ 2 - y ^ 2) := Real.sqrt_pos.2 (hpos r hr)
  have hr0' := hr0 r hr
  have hD : 0 ≤ r / √(r ^ 2 - y ^ 2) := (div_pos hr0' hsp).le
  have hsq : √(r ^ 2 - y ^ 2) ^ 2 = r ^ 2 - y ^ 2 := Real.sq_sqrt (hpos r hr).le
  simp only [hh, hφ, abs_of_nonneg hD, hsq]
  rw [add_sub_cancel, mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← ENNReal.ofReal_mul hD]
  congr 2
  generalize √(r ^ 2 - y ^ 2) = S at hsp ⊢
  field_simp

lemma fiber_int {t : ℝ≥0} (ht : t ≠ 0) {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) :
    ∫⁻ y in Ioo (-r) r, ENNReal.ofReal (g t (y - x) * (r / t * Real.exp (-(r ^ 2 - y ^ 2) / (2 * t))))
      = ENNReal.ofReal (rho t x r) := by
  have htr : (0:ℝ) < t := by exact_mod_cast pos_iff_ne_zero.2 ht
  set C : ℝ := (√(2 * π * t))⁻¹ * (r / t) * Real.exp (-(x ^ 2 + r ^ 2) / (2 * t)) with hC
  have e : ∀ y : ℝ, g t (y - x) * (r / t * Real.exp (-(r ^ 2 - y ^ 2) / (2 * t))) = C * Real.exp (x / t * y) := by
    intro y
    have he : Real.exp (-(y - x) ^ 2 / (2 * t)) * Real.exp (-(r ^ 2 - y ^ 2) / (2 * t))
        = Real.exp (-(x ^ 2 + r ^ 2) / (2 * t)) * Real.exp (x / t * y) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [g_eq, hC]
    linear_combination ((√(2 * π * t))⁻¹ * (r / t)) * he
  have hcont : Continuous fun y => C * Real.exp (x / t * y) := by fun_prop
  have hint : IntegrableOn (fun y => C * Real.exp (x / t * y)) (Ioo (-r) r) :=
    (hcont.integrableOn_Icc (a := -r) (b := r)).mono_set Ioo_subset_Icc_self
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun y => mul_nonneg hC0 (Real.exp_pos _).le),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul]
  congr 1
  unfold rho
  split_ifs with h0
  · subst h0
    have h1 : ∫ y in -r..r, Real.exp (0 / (t:ℝ) * y) = 2 * r := by
      simp only [zero_div, zero_mul, Real.exp_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    rw [h1, hC, u, g_eq]
    rw [show -((0:ℝ) ^ 2 + r ^ 2) / (2 * t) = -r ^ 2 / (2 * t) by ring]
    ring
  · have hx0 : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
    have hc : x / (t:ℝ) ≠ 0 := (div_pos hx0 htr).ne'
    rw [intervalIntegral.integral_comp_mul_left (fun y => Real.exp y) hc, integral_exp, smul_eq_mul, hC, k, g_eq, g_eq]
    have e1 : Real.exp (-(x ^ 2 + r ^ 2) / (2 * t)) * Real.exp (x / t * r) = Real.exp (-(r - x) ^ 2 / (2 * t)) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    have e2 : Real.exp (-(x ^ 2 + r ^ 2) / (2 * t)) * Real.exp (x / t * -r) = Real.exp (-(r + x) ^ 2 / (2 * t)) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [← e1, ← e2, inv_div]
    have := hx0.ne'; have := htr.ne'
    field_simp

/-- The density of the norm of `(x + z₁, z₂, z₃)`. -/
lemma radial_axis {t : ℝ≥0} (ht : t ≠ 0) {x : ℝ} (hx : 0 ≤ x) {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ a, ∫⁻ p : ℝ × ℝ, H (√((x + a) ^ 2 + p.1 ^ 2 + p.2 ^ 2)) * ENNReal.ofReal (g t p.1 * g t p.2)
        * ENNReal.ofReal (g t a)
      = ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (rho t x r) * H r := by
  have htr : (0:ℝ) < t := by exact_mod_cast pos_iff_ne_zero.2 ht
  set F : ℝ → ℝ≥0∞ := fun s => H (√s) with hF
  have hFm : Measurable F := hH.comp (by fun_prop)
  set J : ℝ × ℝ → ℝ≥0∞ := fun q => (Ioi |q.1|).indicator (fun r => H r
    * ENNReal.ofReal (g t (q.1 - x) * (r / t * Real.exp (-(r ^ 2 - q.1 ^ 2) / (2 * t))))) q.2 with hJ
  have hJm : Measurable J := by
    have hS : MeasurableSet {q : ℝ × ℝ | |q.1| < q.2} := measurableSet_lt (by fun_prop) measurable_snd
    have hf : Measurable fun q : ℝ × ℝ => H q.2
        * ENNReal.ofReal (g t (q.1 - x) * (q.2 / t * Real.exp (-(q.2 ^ 2 - q.1 ^ 2) / (2 * t)))) := by
      refine (hH.comp measurable_snd).mul (ENNReal.measurable_ofReal.comp ?_)
      exact (measurable_g.comp (f := fun q : ℝ × ℝ => (t, q.1 - x)) (by fun_prop)).mul (by fun_prop)
    exact hf.indicator hS
  have h1 : ∀ a : ℝ, ∫⁻ p : ℝ × ℝ, H (√((x + a) ^ 2 + p.1 ^ 2 + p.2 ^ 2)) * ENNReal.ofReal (g t p.1 * g t p.2)
        * ENNReal.ofReal (g t a) = ∫⁻ r, J (x + a, r) := by
    intro a
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, polar_two ht (x + a) hFm]
    simp only [hJ]
    rw [lintegral_indicator measurableSet_Ioi, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : (0:ℝ) < r := lt_of_le_of_lt (abs_nonneg _) hr
    simp only [hF, Real.sqrt_sq hr0.le, add_sub_cancel_left]
    rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm (g t a)]
  simp only [h1]
  rw [lintegral_add_left_eq_self (fun y => ∫⁻ r, J (y, r)) x, lintegral_lintegral_swap (f := fun y r => J (y, r))
    hJm.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun r => ?_
  by_cases hr : 0 < r
  · rw [indicator_of_mem (mem_Ioi.2 hr)]
    have e : ∀ y, J (y, r) = (Ioo (-r) r).indicator (fun y => H r
        * ENNReal.ofReal (g t (y - x) * (r / t * Real.exp (-(r ^ 2 - y ^ 2) / (2 * t))))) y := by
      intro y
      simp only [hJ, indicator_apply, mem_Ioi, mem_Ioo, abs_lt]
    simp only [e]
    rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ (by
      refine ENNReal.measurable_ofReal.comp ?_
      exact (measurable_g.comp (f := fun y : ℝ => (t, y - x)) (by fun_prop)).mul (by fun_prop)),
      fiber_int ht hx hr, mul_comm]
  · rw [indicator_of_notMem (show r ∉ Ioi (0:ℝ) from hr)]
    have e : ∀ y, J (y, r) = 0 := fun y => by
      simp only [hJ]
      exact indicator_of_notMem (fun h => hr (lt_of_le_of_lt (abs_nonneg _) h)) _
    simp only [e, lintegral_zero]

end MoT.Pf.S04_L2
