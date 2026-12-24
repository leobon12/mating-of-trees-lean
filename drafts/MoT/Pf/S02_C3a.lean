import MoT.Pf.S02_C2iii
import MoT.Pf.S02_Dynkin
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Number 2.C3, first part: comparison with the half-plane

The killed kernel of a sector is at most the reflected heat kernel of the upper half-plane. Used for the boundary
derivative (formula (e)).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Laplacian InnerProductSpace
open scoped NNReal ENNReal Real ComplexConjugate

namespace MoT.Pf.S02_C3a

open MoT.Lev InteractingSLE MoT.Pf.S02_C2i MoT.Pf.S02_C2ii MoT.Pf.S02_C2iii MoT.Pf.S02_Dynkin

/-- The heat kernel of the upper half-plane, killed on the real line. -/
def hk (τ : ℝ) (w z : ℂ) : ℝ :=
  (2 * π * τ)⁻¹ * (Real.exp (-((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) / (2 * τ)) -
    Real.exp (-((z.re - w.re) ^ 2 + (z.im + w.im) ^ 2) / (2 * τ)))

lemma hk_nonneg {τ : ℝ} (hτ : 0 < τ) {w z : ℂ} (hw : 0 ≤ w.im) (hz : 0 ≤ z.im) : 0 ≤ hk τ w z := by
  have h : (z.im - w.im) ^ 2 ≤ (z.im + w.im) ^ 2 := by nlinarith [mul_nonneg hw hz]
  refine mul_nonneg (by positivity) (sub_nonneg.2 (Real.exp_le_exp.2 ?_))
  gcongr

lemma abs_hk_le {τ : ℝ} (hτ : 0 < τ) (w z : ℂ) : |hk τ w z| ≤ (2 * π * τ)⁻¹ := by
  have h1 : ∀ a : ℝ, 0 ≤ a → Real.exp (-a / (2 * τ)) ≤ 1 := fun a ha =>
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have h2 := h1 ((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) (by positivity)
  have h3 := h1 ((z.re - w.re) ^ 2 + (z.im + w.im) ^ 2) (by positivity)
  have h4 := Real.exp_pos (-((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) / (2 * τ))
  have h5 := Real.exp_pos (-((z.re - w.re) ^ 2 + (z.im + w.im) ^ 2) / (2 * τ))
  unfold hk
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * π * τ)⁻¹)]
  exact mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨by linarith, by linarith⟩)

/-- Derivative along a line of one Gaussian factor. -/
lemma hasDerivAt_expq (τ a b s : ℝ) :
    HasDerivAt (fun r : ℝ => Real.exp (-((a + r) ^ 2 + b) / (2 * τ)))
      (Real.exp (-((a + s) ^ 2 + b) / (2 * τ)) * (-(a + s) / τ)) s := by
  have h : HasDerivAt (fun r : ℝ => -((a + r) ^ 2 + b) / (2 * τ)) (-(a + s) / τ) s := by
    refine (((((hasDerivAt_id s).const_add a).pow 2).add_const b).neg.div_const (2 * τ)).congr_deriv ?_
    simp only [id_eq]
    push_cast
    ring
  exact h.exp

lemma hasDerivAt_expq2 (τ a b s : ℝ) :
    HasDerivAt (fun r : ℝ => Real.exp (-((a + r) ^ 2 + b) / (2 * τ)) * (-(a + r) / τ))
      (Real.exp (-((a + s) ^ 2 + b) / (2 * τ)) * (((a + s) / τ) ^ 2 - 1 / τ)) s := by
  have h : HasDerivAt (fun r : ℝ => -(a + r) / τ) (-1 / τ) s :=
    (((hasDerivAt_id s).const_add a).neg.div_const τ).congr_deriv (by ring)
  exact ((hasDerivAt_expq τ a b s).mul h).congr_deriv (by ring)

lemma contDiff_gaussTerm (τ c d : ℝ) :
    ContDiff ℝ 3 (fun z : ℂ => Real.exp (-((z.re - c) ^ 2 + (z.im - d) ^ 2) / (2 * τ))) := by
  have h1 : ContDiff ℝ 3 (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have h2 : ContDiff ℝ 3 (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  exact ((((h1.sub contDiff_const).pow 2).add ((h2.sub contDiff_const).pow 2)).neg.div_const _).exp

lemma contDiff_hk (τ : ℝ) (w : ℂ) : ContDiff ℝ 3 (hk τ w) := by
  have h := contDiff_gaussTerm τ w.re (-w.im)
  simp only [sub_neg_eq_add] at h
  unfold hk
  exact contDiff_const.mul ((contDiff_gaussTerm τ w.re w.im).sub h)

/-- The space part of the heat operator on `hk`. -/
lemma laplacian_hk (τ : ℝ) (w z : ℂ) :
    Δ (hk τ w) z = (2 * π * τ)⁻¹ *
      (Real.exp (-((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) / (2 * τ)) *
          (((z.re - w.re) / τ) ^ 2 + ((z.im - w.im) / τ) ^ 2 - 2 / τ) -
        Real.exp (-((z.re - w.re) ^ 2 + (z.im + w.im) ^ 2) / (2 * τ)) *
          (((z.re - w.re) / τ) ^ 2 + ((z.im + w.im) / τ) ^ 2 - 2 / τ)) := by
  have hu : ContDiffAt ℝ 2 (hk τ w) z := ((contDiff_hk τ w).of_le (by norm_num)).contDiffAt
  set x := z.re - w.re with hx
  set y := z.im - w.im with hy
  set y' := z.im + w.im with hy'
  set K := (2 * π * τ)⁻¹ with hK
  have h1 : iteratedFDeriv ℝ 2 (hk τ w) z ![1, 1] =
      K * (Real.exp (-((x + 0) ^ 2 + y ^ 2) / (2 * τ)) * (((x + 0) / τ) ^ 2 - 1 / τ) -
        Real.exp (-((x + 0) ^ 2 + y' ^ 2) / (2 * τ)) * (((x + 0) / τ) ^ 2 - 1 / τ)) := by
    refine iteratedFDeriv_two_line hu (g1 := fun s => K *
      (Real.exp (-((x + s) ^ 2 + y ^ 2) / (2 * τ)) * (-(x + s) / τ) -
        Real.exp (-((x + s) ^ 2 + y' ^ 2) / (2 * τ)) * (-(x + s) / τ))) (Eventually.of_forall fun s => ?_)
      (((hasDerivAt_expq2 τ x (y ^ 2) 0).sub (hasDerivAt_expq2 τ x (y' ^ 2) 0)).const_mul K)
    have e : (fun r : ℝ => hk τ w (z + r • (1 : ℂ))) = fun r => K *
        (Real.exp (-((x + r) ^ 2 + y ^ 2) / (2 * τ)) - Real.exp (-((x + r) ^ 2 + y' ^ 2) / (2 * τ))) := by
      funext r
      have a1 : (z + r • (1 : ℂ)).re - w.re = x + r := by simp [hx]; ring
      have a2 : (z + r • (1 : ℂ)).im = z.im := by simp
      simp only [hk, a1, a2, hy, hy', hK]
    rw [e]
    exact ((hasDerivAt_expq τ x (y ^ 2) s).sub (hasDerivAt_expq τ x (y' ^ 2) s)).const_mul K
  have h2 : iteratedFDeriv ℝ 2 (hk τ w) z ![Complex.I, Complex.I] =
      K * (Real.exp (-((y + 0) ^ 2 + x ^ 2) / (2 * τ)) * (((y + 0) / τ) ^ 2 - 1 / τ) -
        Real.exp (-((y' + 0) ^ 2 + x ^ 2) / (2 * τ)) * (((y' + 0) / τ) ^ 2 - 1 / τ)) := by
    refine iteratedFDeriv_two_line hu (g1 := fun s => K *
      (Real.exp (-((y + s) ^ 2 + x ^ 2) / (2 * τ)) * (-(y + s) / τ) -
        Real.exp (-((y' + s) ^ 2 + x ^ 2) / (2 * τ)) * (-(y' + s) / τ))) (Eventually.of_forall fun s => ?_)
      (((hasDerivAt_expq2 τ y (x ^ 2) 0).sub (hasDerivAt_expq2 τ y' (x ^ 2) 0)).const_mul K)
    have e : (fun r : ℝ => hk τ w (z + r • Complex.I)) = fun r => K *
        (Real.exp (-((y + r) ^ 2 + x ^ 2) / (2 * τ)) - Real.exp (-((y' + r) ^ 2 + x ^ 2) / (2 * τ))) := by
      funext r
      have a1 : (z + r • Complex.I).re - w.re = x := by simp [hx]
      have a2 : (z + r • Complex.I).im - w.im = y + r := by simp [hy]; ring
      have a3 : (z + r • Complex.I).im + w.im = y' + r := by simp [hy']; ring
      simp only [hk, a1, a2, a3, hK, add_comm (x ^ 2)]
    rw [e]
    exact ((hasDerivAt_expq τ y (x ^ 2) s).sub (hasDerivAt_expq τ y' (x ^ 2) s)).const_mul K
  rw [congrFun (laplacian_eq_iteratedFDeriv_complexPlane (hk τ w)) z, h1, h2]
  simp only [add_zero, add_comm (y ^ 2), add_comm (y' ^ 2)]
  ring

/-- The backward heat equation. -/
lemma heatOp_hk {a s : ℝ} (hs : s < a) (w z : ℂ) :
    heatOp (fun q : ℝ × ℂ => hk (a - q.1) w q.2) (s, z) = 0 := by
  have hτ : a - s ≠ 0 := (sub_pos.2 hs).ne'
  have hg : ∀ q : ℝ, HasDerivAt (fun r => (2 * π * (a - r))⁻¹ * Real.exp (-q / (2 * (a - r))))
      ((2 * π * (a - s))⁻¹ * Real.exp (-q / (2 * (a - s))) * (1 / (a - s) - q / (2 * (a - s) ^ 2))) s := by
    intro q
    have hl : HasDerivAt (fun r : ℝ => a - r) (-1) s := (hasDerivAt_id s).const_sub a
    have h1 := (hl.const_mul (2 * π)).inv (mul_ne_zero (by positivity) hτ)
    have h2 := ((hasDerivAt_const s (-q)).div (hl.const_mul 2) (mul_ne_zero two_ne_zero hτ)).exp
    refine (h1.mul h2).congr_deriv ?_
    simp only [Pi.div_apply, Pi.inv_apply]
    field_simp
    ring
  have hd : deriv (fun r => hk (a - r) w z) s = (2 * π * (a - s))⁻¹ *
      (Real.exp (-((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) / (2 * (a - s))) *
          (1 / (a - s) - ((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) / (2 * (a - s) ^ 2)) -
        Real.exp (-((z.re - w.re) ^ 2 + (z.im + w.im) ^ 2) / (2 * (a - s))) *
          (1 / (a - s) - ((z.re - w.re) ^ 2 + (z.im + w.im) ^ 2) / (2 * (a - s) ^ 2))) := by
    refine HasDerivAt.deriv ?_
    have := (hg ((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2)).sub (hg ((z.re - w.re) ^ 2 + (z.im + w.im) ^ 2))
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).congr_deriv (by ring)
    simp only [hk, Pi.sub_apply]
    ring
  unfold heatOp
  simp only
  rw [hd, laplacian_hk]
  field_simp
  ring

/-- The half-plane test function `hk δ y` read at time `T` on the killed paths of the sector. -/
lemma integral_coneKernel_hk_le {θ T δ : ℝ} (hθ : θ ∈ Ioo 0 π) (hT : 0 < T) (hδ : 0 < δ) {x y : ℂ}
    (hx : x ∈ sector θ) (hy : y ∈ sector θ) :
    ∫ z in sector θ, coneKernel θ T x z * hk δ y z ≤ hk (T + δ) y x := by
  obtain ⟨Ω, mΩ, P, 𝓕, B, hB, h0⟩ := exists_isPlanarBrownian x
  have := hB.isProbabilityMeasure
  set H : Set ℂ := {z | 0 < z.im} with hH
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hsub : sector θ ⊆ H := fun z hz => im_pos_of_sector hθ hz
  set Tn : ℝ≥0 := T.toNNReal with hTn
  have hTc : (Tn : ℝ) = T := Real.coe_toNNReal T hT.le
  have hTpos : 0 < Tn := Real.toNNReal_pos.2 hT
  set v : ℝ × ℂ → ℝ := fun q => hk (T + δ - q.1) y q.2 with hv
  have hτ : ∀ s ∈ Icc 0 (Tn : ℝ), 0 < T + δ - s := fun s hs => by
    have := hs.2
    rw [hTc] at this
    linarith
  have hsmooth : ContDiffOn ℝ 3 v (Iio (T + δ) ×ˢ univ) := by
    have h1 : ContDiff ℝ 3 (fun q : ℝ × ℂ => q.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
    have h2 : ContDiff ℝ 3 (fun q : ℝ × ℂ => q.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
    have hτc : ContDiffOn ℝ 3 (fun q : ℝ × ℂ => T + δ - q.1) (Iio (T + δ) ×ˢ univ) :=
      (contDiff_const.sub contDiff_fst).contDiffOn
    have hne : ∀ q ∈ Iio (T + δ) ×ˢ (univ : Set ℂ), T + δ - q.1 ≠ 0 := fun q hq => (sub_pos.2 hq.1).ne'
    have he : ∀ d : ℝ, ContDiffOn ℝ 3
        (fun q : ℝ × ℂ => Real.exp (-((q.2.re - y.re) ^ 2 + (q.2.im - d) ^ 2) / (2 * (T + δ - q.1))))
        (Iio (T + δ) ×ˢ univ) := fun d =>
      ((((h1.sub contDiff_const).pow 2).add ((h2.sub contDiff_const).pow 2)).neg.contDiffOn.div
        (contDiffOn_const.mul hτc) (fun q hq => mul_ne_zero two_ne_zero (hne q hq))).exp
    have hc : ContDiffOn ℝ 3 (fun q : ℝ × ℂ => (2 * π * (T + δ - q.1))⁻¹) (Iio (T + δ) ×ˢ univ) :=
      (contDiffOn_const.mul hτc).inv (fun q hq => mul_ne_zero (by positivity) (hne q hq))
    refine (hc.mul ((he y.im).sub (he (-y.im)))).congr (fun q _ => ?_)
    simp [hv, hk, sub_neg_eq_add]
  have hIcc : Icc 0 (Tn : ℝ) ×ˢ closure H ⊆ Iio (T + δ) ×ˢ (univ : Set ℂ) := fun q hq =>
    ⟨sub_pos.1 (hτ _ hq.1), mem_univ _⟩
  have key : ∫ ω in {ω | (Tn : ℝ≥0∞) < exitTime H (B · ω)}, v ((Tn : ℝ), B Tn ω) ∂P = v (0, x) := by
    refine dynkin_time_killed (M := (2 * π * δ)⁻¹) (n := 0) hB h0 hHo (hsub hx) Tn
      (hsmooth.continuousOn.mono hIcc) (fun s hs z _ => ?_) (hsmooth.mono ?_) (fun s hs z _ => ?_)
      (fun s _ z hz => ?_)
    · rw [pow_zero, mul_one]
      refine (abs_hk_le (hτ s hs) y z).trans (inv_anti₀ (by positivity) ?_)
      have : δ ≤ T + δ - s := by
        have := hs.2
        rw [hTc] at this
        linarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    · exact (Set.prod_mono Ioo_subset_Icc_self subset_closure).trans hIcc
    · exact heatOp_hk (sub_pos.1 (hτ s (Ioo_subset_Icc_self hs))) y z
    · have hz0 : z.im = 0 := by
        rw [hH, Complex.frontier_setOfPred_lt_im] at hz
        exact hz
      simp [hv, hk, hz0]
  have hden := C2_killed_density hθ hB h0 hx Tn hTpos
  rw [hTc] at hden
  set S : Set Ω := {ω | (Tn : ℝ≥0∞) < exitTime (sector θ) (B · ω)} with hS
  set S' : Set Ω := {ω | (Tn : ℝ≥0∞) < exitTime H (B · ω)} with hS'
  have hSS' : S ⊆ S' := fun ω hω => lt_of_lt_of_le hω (exitTime_mono hsub)
  have hS'm : MeasurableSet S' :=
    measurableSet_lt measurable_const (measurable_exitTime (fun t => hB.measurable' t) hB.continuous hHo)
  have hfc : Continuous (hk δ y) := (contDiff_hk δ y).continuous
  have hint : Integrable (fun ω => hk δ y (B Tn ω)) P :=
    Integrable.of_bound (hfc.measurable.comp (hB.measurable' Tn)).aestronglyMeasurable (2 * π * δ)⁻¹
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_hk_le hδ _ _)
  have hL : ∫ ω in S, hk δ y (B Tn ω) ∂P = ∫ z in sector θ, coneKernel θ T x z * hk δ y z := by
    rw [← integral_map (hB.measurable' Tn).aemeasurable hfc.aestronglyMeasurable, hden,
      integral_withDensity_eq_integral_toReal_smul (measurable_coneKernel hθ x).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun (isOpen_sector hθ).measurableSet (fun z hz => ?_)
    rw [ENNReal.toReal_ofReal (coneKernel_nonneg hθ hT hx hz), smul_eq_mul]
  have hv0 : v (0, x) = hk (T + δ) y x := by simp [hv]
  have hvT : ∀ ω, v ((Tn : ℝ), B Tn ω) = hk δ y (B Tn ω) := fun ω => by
    simp only [hv, hTc, add_sub_cancel_left]
  rw [← hL, ← hv0, ← key]
  simp only [hvT]
  refine setIntegral_mono_set hint.integrableOn ?_ (Eventually.of_forall hSS')
  refine (ae_restrict_iff' hS'm).2 (Eventually.of_forall fun ω hω => ?_)
  have hm : B Tn ω ∈ H := mem_of_lt_exitTime (D := H) (γ := (B · ω)) hω
  exact hk_nonneg hδ (hsub hy).le (le_of_lt hm)

/-- `hk δ y` is an approximate identity at a point `y` of the sector. -/
lemma tendsto_integral_mul_hk {θ K : ℝ} (hθ : θ ∈ Ioo 0 π) {F : ℂ → ℝ} (hFm : Measurable F)
    (hK : ∀ z, |F z| ≤ K) (hFc : ContinuousOn F (sector θ)) {y : ℂ} (hy : y ∈ sector θ) :
    Tendsto (fun δ => ∫ z in sector θ, F z * hk δ y z) (𝓝[>] 0) (𝓝 (F y)) := by
  have hSo := isOpen_sector hθ
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK y)
  have hyim := im_pos_of_sector hθ hy
  set G : ℝ → ℂ → ℝ := fun δ u => (sector θ).indicator (fun z => F z * hk δ y z) (y + Real.sqrt δ • u) * δ with hG
  have hchange : ∀ δ : ℝ, 0 < δ → ∫ z in sector θ, F z * hk δ y z = ∫ u, G δ u := by
    intro δ hδ
    have hs : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
    have h1 := Measure.integral_comp_smul (volume : Measure ℂ)
      (fun w => (sector θ).indicator (fun z => F z * hk δ y z) (y + w)) (Real.sqrt δ)
    rw [Complex.finrank_real_complex, hs, abs_of_pos (inv_pos.2 hδ), smul_eq_mul,
      integral_add_left_eq_self (fun w => (sector θ).indicator (fun z => F z * hk δ y z) w) y,
      integral_indicator hSo.measurableSet] at h1
    rw [hG, integral_mul_const, h1]
    field_simp
  set E : ℂ → ℝ := fun u => Real.exp (-(1 / 2) * ‖u‖ ^ 2) with hE
  have hn : ∀ u : ℂ, ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := fun u => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hform : ∀ δ : ℝ, 0 < δ → ∀ u : ℂ, hk δ y (y + Real.sqrt δ • u) * δ =
      (2 * π)⁻¹ * (E u - Real.exp (-(u.re ^ 2 + (u.im + 2 * y.im / Real.sqrt δ) ^ 2) / 2)) := by
    intro δ hδ u
    have hr : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
    have hs : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
    set r := Real.sqrt δ with hr'
    have a1 : (y + r • u).re - y.re = r * u.re := by simp
    have a2 : (y + r • u).im - y.im = r * u.im := by simp
    have a3 : (y + r • u).im + y.im = r * (u.im + 2 * y.im / r) := by
      simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
      field_simp
      ring
    have e1 : -((r * u.re) ^ 2 + (r * u.im) ^ 2) / (2 * δ) = -(1 / 2) * ‖u‖ ^ 2 := by
      rw [hn, ← hs]
      field_simp
    have e2 : -((r * u.re) ^ 2 + (r * (u.im + 2 * y.im / r)) ^ 2) / (2 * δ)
        = -(u.re ^ 2 + (u.im + 2 * y.im / r) ^ 2) / 2 := by
      rw [← hs]
      field_simp
    simp only [hk, hE, a1, a2, a3, e1, e2]
    field_simp
  have hbound : ∀ δ : ℝ, 0 < δ → ∀ u : ℂ, ‖G δ u‖ ≤ K * (2 * π)⁻¹ * E u := by
    intro δ hδ u
    have hE0 : 0 ≤ E u := (Real.exp_pos _).le
    by_cases hz : y + Real.sqrt δ • u ∈ sector θ
    · have hzim := im_pos_of_sector hθ hz
      have h0 : 0 ≤ hk δ y (y + Real.sqrt δ • u) * δ := mul_nonneg (hk_nonneg hδ hyim.le hzim.le) hδ.le
      have h1 : hk δ y (y + Real.sqrt δ • u) * δ ≤ (2 * π)⁻¹ * E u := by
        rw [hform δ hδ]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) (by positivity)
      simp only [hG, indicator_of_mem hz]
      rw [mul_assoc, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg h0, mul_assoc K]
      exact mul_le_mul (hK _) h1 h0 hK0
    · simp only [hG, indicator_of_notMem hz, zero_mul, norm_zero]
      positivity
  have hsqrt : Tendsto (fun δ : ℝ => Real.sqrt δ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ using Real.sqrt_pos.2 hδ
  have hlim : ∀ u : ℂ, Tendsto (fun δ => G δ u) (𝓝[>] 0) (𝓝 (F y * ((2 * π)⁻¹ * E u))) := by
    intro u
    have hz : Tendsto (fun δ : ℝ => y + Real.sqrt δ • u) (𝓝[>] 0) (𝓝 y) := by
      have : Continuous fun δ : ℝ => y + Real.sqrt δ • u := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have hmem : ∀ᶠ δ : ℝ in 𝓝[>] 0, y + Real.sqrt δ • u ∈ sector θ := hz (hSo.mem_nhds hy)
    have hF : Tendsto (fun δ : ℝ => F (y + Real.sqrt δ • u)) (𝓝[>] 0) (𝓝 (F y)) :=
      ((hFc.continuousAt (hSo.mem_nhds hy)).tendsto).comp hz
    have hinf : Tendsto (fun δ : ℝ => u.im + 2 * y.im / Real.sqrt δ) (𝓝[>] 0) atTop := by
      refine tendsto_atTop_add_const_left _ _ ?_
      have := (tendsto_inv_nhdsGT_zero.comp hsqrt).const_mul_atTop (by linarith : 0 < 2 * y.im)
      simpa [div_eq_mul_inv, Function.comp_def] using this
    have hsq : Tendsto (fun δ : ℝ => (u.im + 2 * y.im / Real.sqrt δ) ^ 2) (𝓝[>] 0) atTop :=
      (tendsto_pow_atTop two_ne_zero).comp hinf
    have hexp : Tendsto (fun δ : ℝ => Real.exp (-(u.re ^ 2 + (u.im + 2 * y.im / Real.sqrt δ) ^ 2) / 2))
        (𝓝[>] 0) (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have h := (tendsto_atTop_add_const_left _ (u.re ^ 2) hsq).atTop_div_const (two_pos : (0 : ℝ) < 2)
      refine (tendsto_neg_atTop_atBot.comp h).congr fun δ => ?_
      simp only [Function.comp_def, neg_div]
    have h2 := hF.mul ((tendsto_const_nhds (x := E u)).sub hexp |>.const_mul (2 * π)⁻¹)
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hmem, self_mem_nhdsWithin] with δ hδm hδ
    simp only [hG, indicator_of_mem hδm]
    rw [mul_assoc, hform δ hδ]
  have hGm : ∀ δ : ℝ, Measurable (G δ) := fun δ => by
    have hfm : Measurable (fun z => F z * hk δ y z) := hFm.mul (contDiff_hk δ y).continuous.measurable
    have hc : Continuous fun u : ℂ => y + Real.sqrt δ • u := by fun_prop
    exact ((hfm.indicator hSo.measurableSet).comp hc.measurable).mul_const δ
  have hEi : Integrable E := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := (1 / 2 : ℂ)) (by norm_num) 0 0
    refine h.norm.congr (Eventually.of_forall fun u => ?_)
    simp only [hE, inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero, Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, ← Complex.ofReal_pow]
  have hDCT := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ)) (μ := (volume : Measure ℂ))
    (F := G) (f := fun u => F y * ((2 * π)⁻¹ * E u)) (fun u => K * (2 * π)⁻¹ * E u)
    (Eventually.of_forall fun δ => (hGm δ).aestronglyMeasurable)
    (by filter_upwards [self_mem_nhdsWithin] with δ hδ using Eventually.of_forall (hbound δ hδ))
    (hEi.const_mul _) (Eventually.of_forall hlim)
  have hval : ∫ u, F y * ((2 * π)⁻¹ * E u) = F y := by
    have h : ∫ u : ℂ, E u = 2 * π := by
      rw [hE, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 1 / 2),
        Complex.finrank_real_complex]
      norm_num
      ring
    rw [integral_const_mul, integral_const_mul, h, inv_mul_cancel₀ (by positivity), mul_one]
  rw [hval] at hDCT
  refine hDCT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (hchange δ hδ).symm

/-- The kernel of the sector is at most the kernel of the half-plane. -/
theorem coneKernel_le_hk {θ T : ℝ} (hθ : θ ∈ Ioo 0 π) (hT : 0 < T) {x y : ℂ} (hx : x ∈ sector θ)
    (hy : y ∈ sector θ) : coneKernel θ T x y ≤ hk T y x := by
  obtain ⟨K, hK0, hK⟩ := abs_coneKernel_le_gauss hθ hT x
  have h1 := tendsto_integral_mul_hk hθ (F := coneKernel θ T x) (K := K) (measurable_coneKernel hθ x)
    (fun z => (hK z).trans (mul_le_of_le_one_right hK0 (Real.exp_le_one_iff.2 (by
      have h4 : 0 ≤ 1 / (4 * T) := by positivity
      have := mul_nonneg h4 (sq_nonneg ‖z‖)
      linarith))))
    (continuousOn_coneKernel hθ hT x) hy
  have h2 : Tendsto (fun δ => hk (T + δ) y x) (𝓝[>] 0) (𝓝 (hk T y x)) := by
    have hc : ContinuousAt (fun δ => hk (T + δ) y x) 0 := by
      have hl : ContinuousAt (fun δ : ℝ => T + δ) 0 := by fun_prop
      have hne : ∀ c : ℝ, c ≠ 0 → c * (T + 0) ≠ 0 := fun c hc => mul_ne_zero hc (by simpa using hT.ne')
      unfold hk
      exact ((continuousAt_const.mul hl).inv₀ (hne _ (by positivity))).mul
        (((continuousAt_const.div (continuousAt_const.mul hl) (hne _ two_ne_zero)).rexp).sub
          ((continuousAt_const.div (continuousAt_const.mul hl) (hne _ two_ne_zero)).rexp))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact integral_coneKernel_hk_le hθ hT hδ hx hy

end MoT.Pf.S02_C3a
