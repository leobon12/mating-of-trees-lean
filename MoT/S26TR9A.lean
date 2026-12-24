import MoT.S24JA
import MoT.S24N5BA

/-!
# 26.Tr9, part A: tools

* `see`: what is seen of a size and a mark through finitely many windows; it is measurable.
* `coneExc_axis`: the excursion law to `(l,0)` is the image of the law to `(0,l)` under the exchange of the coordinates.
* `gapLaw_props`: under `gapLaw` the lifetime is positive and the path ends at `(0,l)`.
* `windows_agree`: windows `[u, u + (j+1) u/2]`, `j < k`, which agree with those of `e` below the lifetime `ζ` give agreement on `[u, ζ - u]`.
* `norm_le_whiten`: `|z| ≤ 2 σ |A z|`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S26TR9

open MoT.Lev MoT.Sk24 MoT.Sfc
open MoT.S02C9 (Mk)
open MoT.S24N5B (window_apply)

/-! ## The data -/

/-- What is seen of `(l, (ε, ζ))` through the windows, in whitened coordinates: the second component of `gapData`. -/
def see (σ ρ : ℝ) {n : ℕ} (a b : Fin n → ℝ≥0) (d : ℝ × Mk) : ℝ × ℝ≥0 × (Fin n → C(ℝ≥0, ℂ)) :=
  seen a b d.1 d.2.2 fun u => whiten σ ρ (d.2.1 u)

theorem measurable_see (σ ρ : ℝ) {n : ℕ} (a b : Fin n → ℝ≥0) : Measurable (see σ ρ a b) := by
  refine measurable_fst.prodMk (measurable_snd.snd.prodMk (measurable_pi_iff.2 fun i => ?_))
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd.snd) ?_ measurable_const
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  have e : (fun d : ℝ × Mk => window (fun u => whiten σ ρ (d.2.1 u)) (a i) (b i - a i) u) =
      fun d => whiten σ ρ (d.2.1 (a i + min u (b i - a i))) :=
    funext fun d => window_apply ((Pf.S02_C0.continuous_whiten σ ρ).comp d.2.1.continuous) _ _ _
  rw [e]
  exact (Pf.S02_C0.continuous_whiten σ ρ).measurable.comp ((ContinuousMap.measurable_eval _).comp measurable_snd.fst)

/-! ## The limit law -/

theorem mass_gammaTwo : gammaTwo univ = 1 := by
  rw [gammaTwo, withDensity_apply _ .univ, Measure.restrict_univ]
  have h := Real.Gamma_eq_integral (s := 2) two_pos
  have hi := Real.GammaIntegral_convergent (s := 2) two_pos
  have e : ∀ x : ℝ, Real.exp (-x) * x ^ ((2 : ℝ) - 1) = x * Real.exp (-x) := fun x => by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]
  simp only [e] at h hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi, ← h, Real.Gamma_two, ENNReal.ofReal_one]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact mul_nonneg (le_of_lt hx) (Real.exp_pos _).le

variable {σ ρ : ℝ}

theorem coneExc_axis (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) {l : ℝ} (hl : 0 < l) :
    coneExc σ ρ (0, l) = (coneExc σ ρ (l, 0)).map Sk02x.swapMark := by
  have h1 : ((l, 0) : ℝ × ℝ) ∈ axes := .inl ⟨hl, rfl⟩
  have h2 : ((0, l) : ℝ × ℝ) ∈ axes := .inr ⟨rfl, hl⟩
  exact S24J.coneExc_eq hσ hρ h2 (S02CE.coneExc_swap hσ ⟨by linarith [hρ.1], hρ.2⟩ h1 (S24J.coneExc_spec hσ hρ h1))

theorem sizeLaw_ac (p : ℝ) : sizeLaw p ≪ volume.restrict (Ioi 0) := (withDensity_absolutelyContinuous _ _).trans
  (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl).absolutelyContinuous

/-- Integrals against `gapLaw`. -/
theorem lintegral_gapLaw (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) {Φ : ℝ × Mk → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ d, Φ d ∂gapLaw σ ρ = ∫⁻ l in Ioi (1 : ℝ), ENNReal.ofReal ((expo ρ - 1) * l ^ (-expo ρ)) * ∫⁻ q, Φ (l, q) ∂coneExc σ ρ (0, l) := by
  have hc := (S24J.n24_J1 hσ hρ).2.1.mono_ac (sizeLaw_ac (expo ρ))
  rw [gapLaw, Measure.lintegral_bind hc hΦ.aemeasurable, sizeLaw]
  have hm : ∀ l : ℝ, Measurable fun e : Mk => (l, e) := fun l => measurable_const.prodMk measurable_id
  simp only [fun l : ℝ => lintegral_map (μ := coneExc σ ρ (0, l)) hΦ (hm l)]
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rfl

/-- Under `gapLaw` the lifetime is positive and the path ends at `(0,l)`. -/
theorem gapLaw_props (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) :
    ∀ᵐ d ∂gapLaw σ ρ, 0 < d.2.2 ∧ d.2.1 d.2.2 = (0, d.1) := by
  have hm : MeasurableSet {d : ℝ × Mk | 0 < d.2.2 ∧ d.2.1 d.2.2 = (0, d.1)} := by
    refine (measurableSet_lt measurable_const measurable_snd.snd).inter (measurableSet_eq_fun ?_ (measurable_const.prodMk measurable_fst))
    have h : Continuous fun q : Mk => q.1 q.2 := by fun_prop
    exact h.measurable.comp measurable_snd
  refine ae_iff.2 ?_
  have h := lintegral_gapLaw hσ hρ (measurable_one.indicator hm.compl)
  rw [lintegral_indicator_one hm.compl] at h
  refine h.trans ((lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
  have hs := S24J.coneExc_spec hσ hρ (w := (0, l)) (.inr ⟨rfl, zero_lt_one.trans hl⟩)
  refine mul_eq_zero_of_right _ ((lintegral_congr_ae ?_).trans lintegral_zero)
  filter_upwards [hs.life, hs.stop] with q h1 h2
  exact indicator_of_notMem (fun h : ((l, q) : ℝ × Mk) ∈ {d : ℝ × Mk | 0 < d.2.2 ∧ d.2.1 d.2.2 = (0, d.1)}ᶜ => h ⟨h1, h2 _ le_rfl⟩) _

/-! ## Whitened coordinates -/

theorem norm_le_whiten (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (z : ℝ × ℝ) : ‖z‖ ≤ 2 * σ * ‖whiten σ ρ z‖ := by
  have hs : 0 < Real.sin (angle ρ) := Real.sin_pos_of_mem_Ioo (Pf.S02_C0.angle_mem hρ)
  have h2 : |z.2| ≤ σ * ‖whiten σ ρ z‖ := by
    have h := Complex.abs_im_le_norm (whiten σ ρ z)
    rw [Pf.S02_C0.whiten_im, abs_div, abs_of_pos hσ, div_le_iff₀ hσ] at h
    linarith
  have h1 : |z.1 + z.2 * Real.cos (angle ρ)| ≤ σ * ‖whiten σ ρ z‖ := by
    have h := Complex.abs_re_le_norm (whiten σ ρ z)
    rw [Pf.S02_C0.whiten_re, abs_div, abs_of_pos (mul_pos hσ hs), div_le_iff₀ (mul_pos hσ hs)] at h
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_left (Real.sin_le_one (angle ρ)) (mul_nonneg (norm_nonneg (whiten σ ρ z)) hσ.le)
    nlinarith
  have h3 : |z.2 * Real.cos (angle ρ)| ≤ |z.2| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have h4 : |z.1| ≤ |z.1 + z.2 * Real.cos (angle ρ)| + |z.2 * Real.cos (angle ρ)| := by
    simpa using abs_sub (z.1 + z.2 * Real.cos (angle ρ)) (z.2 * Real.cos (angle ρ))
  have h5 : 0 ≤ σ * ‖whiten σ ρ z‖ := mul_nonneg hσ.le (norm_nonneg _)
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (by linarith) (by linarith)

theorem whiten_inj (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {z w : ℝ × ℝ} (h : whiten σ ρ z = whiten σ ρ w) : z = w := by
  have := norm_le_whiten hσ hρ (z - w)
  rw [Pf.S02_C0.whiten_sub, h, sub_self, norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-! ## Windows -/

/-- The right ends `u + (j+1) u/2` of the windows. -/
def rEnd (k : ℕ) (u : ℝ≥0) (j : Fin k) : ℝ≥0 := u + (j + 1) * (u / 2)

theorem rEnd_gt {k : ℕ} {u : ℝ≥0} (hu : 0 < u) (j : Fin k) : u < rEnd k u j :=
  lt_add_of_pos_right _ (mul_pos (by positivity) (half_pos hu))

/-- Agreement on the windows below the lifetime gives agreement on `[u, ζ - u]`. -/
theorem windows_agree {k : ℕ} {u ζ : ℝ≥0} (hu : 0 < u) (h2 : 2 * u < ζ) (hk : ζ ≤ k * (u / 2)) {e e' : ℝ≥0 → ℂ} (he : Continuous e)
    (he' : Continuous e') (h : ∀ j : Fin k, rEnd k u j < ζ → window e u (rEnd k u j - u) = window e' u (rEnd k u j - u)) :
    ∀ t ∈ Icc u (ζ - u), e t = e' t := by
  have hu2 : (0 : ℝ≥0) < u / 2 := half_pos hu
  have huu : (u : ℝ) / 2 + u / 2 = u := by ring
  -- the largest number of steps strictly below `ζ`
  have hex : ∃ m : ℕ, ζ ≤ u + (m + 1) * (u / 2) := ⟨k, hk.trans (by
    refine le_add_left ?_
    gcongr
    exact le_self_add)⟩
  classical
  obtain ⟨m, hm, hmin⟩ : ∃ m : ℕ, ζ ≤ u + (m + 1) * (u / 2) ∧ ∀ i < m, u + (i + 1) * (u / 2) < ζ :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_le.1 (Nat.find_min hex hi)⟩
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    subst h0
    have h1 : (ζ : ℝ) ≤ u + (0 + 1) * (u / 2) := by exact_mod_cast hm
    have h3 : (2 : ℝ) * u < ζ := by exact_mod_cast h2
    have h4 : (0 : ℝ) < u := hu
    linarith
  have hi := hmin i i.lt_succ_self
  have hik : i < k := by
    by_contra hle
    have h1 : (k : ℝ) ≤ i := by exact_mod_cast not_lt.1 hle
    have h3 : (u : ℝ) + (i + 1) * (u / 2) < ζ := by exact_mod_cast hi
    have h4 : (ζ : ℝ) ≤ k * (u / 2) := by exact_mod_cast hk
    have h5 : (0 : ℝ) < u := hu
    nlinarith
  intro t ht
  have hr : rEnd k u ⟨i, hik⟩ < ζ := hi
  have hw := h ⟨i, hik⟩ hr
  have hle : ζ - u ≤ rEnd k u ⟨i, hik⟩ := by
    refine tsub_le_iff_right.2 (hm.trans ?_)
    show u + ((i + 1 : ℕ) + 1) * (u / 2) ≤ u + (i + 1) * (u / 2) + u
    rw [← NNReal.coe_le_coe]
    push_cast
    have h5 : (0 : ℝ) < u := hu
    nlinarith
  have := DFunLike.congr_fun hw (t - u)
  rw [window_apply he, window_apply he', min_eq_left (tsub_le_tsub_right (ht.2.trans hle) u), add_tsub_cancel_of_le ht.1] at this
  exact this

end MoT.S26TR9
