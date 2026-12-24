import MoT.Sk02xDef
import MoT.Pf.S02_C1
import MoT.Pf.S02_C3

/-!
# 2.C10b, part A: the analytic side

The right side of the Markov clause of `IsConeExc` is the integral of `Φ(z) J_ξ(z_t)` against one finite measure `pathM θ s t` on paths
(entrance density at age `s`, then the killed motion up to age `t`): `lintegral_pathM`. With the cut-off `cut θ t z = min(1, h(z_t))`
the integrand is bounded, because `h J_ξ ≤ p |ξ|^{p-1}/π`; so the integral depends continuously on `ξ` along a ray: `tendsto_rhs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Pf.S02_C0
open scoped NNReal ENNReal Real

namespace MoT.S02C10B

instance : IsFiniteMeasure Lev.wiener := by unfold Lev.wiener; infer_instance

instance : IsFiniteMeasure wienerC := by unfold wienerC; infer_instance

/-- The path from `y`, stopped at age `t`. -/
def stp (t : ℝ≥0) (x : ℂ × C(ℝ≥0, ℂ)) : C(ℝ≥0, ℂ) :=
  ContinuousMap.const ℝ≥0 x.1 + x.2.comp ⟨fun u => min u t, by fun_prop⟩

lemma continuous_stp (t : ℝ≥0) : Continuous (stp t) :=
  (ContinuousMap.continuous_const'.comp continuous_fst).add ((ContinuousMap.continuous_precomp _).comp continuous_snd)

lemma stp_eq (t : ℝ≥0) (y : ℂ) (w : C(ℝ≥0, ℂ)) : (toC fun u => y + w (min u t)) = stp t (y, w) := by
  have h : Continuous fun u : ℝ≥0 => y + w (min u t) := by fun_prop
  simp only [toC, dite_eq_left h]
  rfl

/-- The paths which stay in the sector up to age `t`. -/
def alive (θ : ℝ) (t : ℝ≥0) : Set C(ℝ≥0, ℂ) := {z | MapsTo z (Icc 0 t) (Lev.sector θ)}

variable {θ : ℝ}

lemma isOpen_sec (hθ : θ ∈ Ioo 0 π) : IsOpen (Lev.sector θ) := Pf.S02_C1.isOpen_sector hθ

lemma measurableSet_alive (hθ : θ ∈ Ioo 0 π) (t : ℝ≥0) : MeasurableSet (alive θ t) :=
  (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc (isOpen_sec hθ)).measurableSet

lemma killedInt_eq (t : ℝ≥0) (y : ℂ) (Φ : C(ℝ≥0, ℂ) → ℝ≥0∞) :
    killedInt θ t y Φ = ∫⁻ w, (alive θ t).indicator Φ (stp t (y, w)) ∂wienerC := by
  refine lintegral_congr fun w => ?_
  have e : w ∈ {w : C(ℝ≥0, ℂ) | ∀ u ≤ t, y + w u ∈ Lev.sector θ} ↔ stp t (y, w) ∈ alive θ t := by
    constructor
    · intro h u hu
      exact h _ (min_le_right u t)
    · intro h u hu
      have := h ⟨zero_le, hu⟩
      change y + w (min u t) ∈ Lev.sector θ at this
      rwa [min_eq_left hu] at this
  by_cases hw : stp t (y, w) ∈ alive θ t
  · rw [indicator_of_mem (e.2 hw), indicator_of_mem hw, stp_eq]
  · rw [indicator_of_notMem (fun h => hw (e.1 h)), indicator_of_notMem hw]

/-- Entrance law at age `s`, then the killed motion for the time `t`, as a measure on paths. -/
def pathM (θ : ℝ) (s t : ℝ≥0) : Measure C(ℝ≥0, ℂ) :=
  ((((volume.restrict (Lev.sector θ)).withDensity fun y => ENNReal.ofReal (entrance (π / θ) s y)).prod wienerC).map (stp t)).restrict
    (alive θ t)

lemma measurable_ent (p s : ℝ) : Measurable fun y => ENNReal.ofReal (entrance p s y) :=
  (Pf.S02_C3.measurable_entrance p s).ennreal_ofReal

lemma lintegral_pathM (hθ : θ ∈ Ioo 0 π) (s t : ℝ≥0) {Φ : C(ℝ≥0, ℂ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ y in Lev.sector θ, ENNReal.ofReal (entrance (π / θ) s y) * killedInt θ t y Φ = ∫⁻ z, Φ z ∂pathM θ s t := by
  have h1 : Measurable ((alive θ t).indicator Φ) := hΦ.indicator (measurableSet_alive hθ t)
  have h2 : Measurable fun x : ℂ × C(ℝ≥0, ℂ) => (alive θ t).indicator Φ (stp t x) := h1.comp (continuous_stp t).measurable
  rw [pathM, ← lintegral_indicator (measurableSet_alive hθ t), lintegral_map h1 (continuous_stp t).measurable,
    lintegral_prod _ h2.aemeasurable, lintegral_withDensity_eq_lintegral_mul _ (measurable_ent _ _) h2.lintegral_prod_right']
  simp only [killedInt_eq, Pi.mul_apply]

lemma integrable_entrance (hθ : θ ∈ Ioo 0 π) {s : ℝ} (hs : 0 < s) : Integrable (entrance (π / θ) s) (volume.restrict (Lev.sector θ)) := by
  obtain ⟨C, c, _, hc, h⟩ := Pf.S02_C3.abs_coneKernel_le_harm hθ hs le_rfl
  refine Integrable.mono' (((Pf.S02_C2i.integrable_gauss_complex hc).const_mul C).integrableOn (s := Lev.sector θ))
    (Pf.S02_C3.measurable_entrance _ _).aestronglyMeasurable ?_
  exact (ae_restrict_iff' (isOpen_sec hθ).measurableSet).2 (Eventually.of_forall fun y hy =>
    (Pf.S02_C3.abs_entrance_le hθ hs (h s ⟨le_rfl, le_rfl⟩) hy).2)

lemma isFinite_pathM (hθ : θ ∈ Ioo 0 π) {s : ℝ≥0} (hs : 0 < s) (t : ℝ≥0) : IsFiniteMeasure (pathM θ s t) := by
  have := isFiniteMeasure_withDensity_ofReal (integrable_entrance hθ (NNReal.coe_pos.2 hs)).2
  unfold pathM
  infer_instance

lemma ae_pathM (hθ : θ ∈ Ioo 0 π) (s t : ℝ≥0) : ∀ᵐ z ∂pathM θ s t, z t ∈ Lev.sector θ :=
  (ae_restrict_mem (measurableSet_alive hθ t)).mono fun _ hz => hz ⟨zero_le, le_rfl⟩

/-! ## The exit density and the cut-off -/

lemma measurable_harm (p : ℝ) : Measurable (harm p) := by
  unfold harm; fun_prop

lemma measurable_exitDens₂ (p : ℝ) : Measurable fun x : ℂ × ℂ => exitDens p x.1 x.2 := by
  have := measurable_harm p
  unfold exitDens; fun_prop

/-- The cut-off `min(1, h(z_t))`. -/
def cut (θ : ℝ) (t : ℝ≥0) (z : C(ℝ≥0, ℂ)) : ℝ≥0∞ := ENNReal.ofReal (min 1 (harm (π / θ) (z t)))

lemma measurable_eval (t : ℝ≥0) : Measurable fun z : C(ℝ≥0, ℂ) => z t := (continuous_eval_const t).measurable

lemma measurable_cut (θ : ℝ) (t : ℝ≥0) : Measurable (cut θ t) :=
  (measurable_const.min ((measurable_harm _).comp (measurable_eval t))).ennreal_ofReal

lemma cut_le (θ : ℝ) (t : ℝ≥0) (z : C(ℝ≥0, ℂ)) : cut θ t z ≤ 1 := ENNReal.ofReal_le_one.2 (min_le_left _ _)

lemma cut_ne_zero (hθ : θ ∈ Ioo 0 π) {t : ℝ≥0} {z : C(ℝ≥0, ℂ)} (hz : z t ∈ Lev.sector θ) : cut θ t z ≠ 0 :=
  (ENNReal.ofReal_pos.2 (lt_min one_pos (Pf.S02_C3.harm_pos hθ hz))).ne'

lemma continuousAt_harm (hθ : θ ∈ Ioo 0 π) {z : ℂ} (hz : z ∈ Lev.sector θ) : ContinuousAt (harm (π / θ)) z :=
  (Pf.S02_C1.continuousOn_harm hθ).continuousAt (mem_of_superset ((isOpen_sec hθ).mem_nhds hz) subset_closure)

lemma continuousAt_cut (hθ : θ ∈ Ioo 0 π) {t : ℝ≥0} {z : C(ℝ≥0, ℂ)} (hz : z t ∈ Lev.sector θ) : ContinuousAt (cut θ t) z := by
  have h1 : ContinuousAt (fun z : C(ℝ≥0, ℂ) => harm (π / θ) (z t)) z :=
    ContinuousAt.comp (f := fun z : C(ℝ≥0, ℂ) => z t) (continuousAt_harm hθ hz) (continuous_eval_const t).continuousAt
  exact ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.min h1)

/-- `ξ` on the boundary has real `ξ^p`, so the distance from `y^p` is at least `h(y)`. -/
lemma harm_le_norm {p : ℝ} {ξ : ℂ} (hξ : harm p ξ = 0) (y : ℂ) : harm p y ≤ ‖y ^ (p : ℂ) - ξ ^ (p : ℂ)‖ := by
  simp only [Pf.S02_C1.harm_eq_im] at hξ ⊢
  have := (le_abs_self _).trans (Complex.abs_im_le_norm (y ^ (p : ℂ) - ξ ^ (p : ℂ)))
  rwa [Complex.sub_im, hξ, sub_zero] at this

lemma cut_mul_exit_le (hθ : θ ∈ Ioo 0 π) {ξ : ℂ} (hξ : harm (π / θ) ξ = 0) {y : ℂ} (hy : y ∈ Lev.sector θ) :
    min 1 (harm (π / θ) y) * exitDens (π / θ) ξ y ≤ π / θ * ‖ξ‖ ^ (π / θ - 1) / π := by
  have h0 := Pf.S02_C3.harm_pos hθ hy
  have hD := harm_le_norm hξ y
  have hp := Pf.S02_C1.expo_pos hθ
  have hc : 0 ≤ π / θ * ‖ξ‖ ^ (π / θ - 1) / π := by positivity
  have h1 : min 1 (harm (π / θ) y) * harm (π / θ) y ≤ ‖y ^ ((π / θ : ℝ) : ℂ) - ξ ^ ((π / θ : ℝ) : ℂ)‖ ^ 2 := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) h0.le).trans (mul_le_mul hD hD h0.le (h0.le.trans hD))
  rw [exitDens, mul_div_assoc, mul_left_comm, ← mul_div_assoc]
  refine mul_le_of_le_one_right hc (div_le_one_of_le₀ h1 (sq_nonneg _))

lemma exitDens_nonneg (hθ : θ ∈ Ioo 0 π) (ξ : ℂ) {y : ℂ} (hy : y ∈ Lev.sector θ) : 0 ≤ exitDens (π / θ) ξ y := by
  have := (Pf.S02_C3.harm_pos hθ hy).le
  have := Pf.S02_C1.expo_pos hθ
  unfold exitDens
  positivity

/-- Continuity of the exit density in the exit point. -/
lemma continuousAt_exitDens (hθ : θ ∈ Ioo 0 π) {ξ : ℂ} (hξ : harm (π / θ) ξ = 0) (hs : ξ ∈ Complex.slitPlane) {y : ℂ}
    (hy : y ∈ Lev.sector θ) : ContinuousAt (fun ξ => exitDens (π / θ) ξ y) ξ := by
  have h1 : 0 < ‖y ^ ((π / θ : ℝ) : ℂ) - ξ ^ ((π / θ : ℝ) : ℂ)‖ := (Pf.S02_C3.harm_pos hθ hy).trans_le (harm_le_norm hξ y)
  have h2 : ContinuousAt (fun ξ : ℂ => ξ ^ ((π / θ : ℝ) : ℂ)) ξ := continuousAt_id.cpow continuousAt_const hs
  have h3 : ContinuousAt (fun ξ : ℂ => ‖ξ‖ ^ (π / θ - 1)) ξ :=
    continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.2 (Complex.slitPlane_ne_zero hs)))
  unfold exitDens
  exact (((continuousAt_const.mul h3).div_const _).mul_const _).div ((continuousAt_const.sub h2).norm.pow 2) (pow_pos h1 2).ne'

/-- **The right side is continuous in the exit point**, for tests with the cut-off. -/
theorem tendsto_rhs (hθ : θ ∈ Ioo 0 π) {s : ℝ≥0} (hs : 0 < s) (t : ℝ≥0) (F : BoundedContinuousFunction C(ℝ≥0, ℂ) ℝ≥0)
    {ξ : ℕ → ℂ} {ξ₀ : ℂ} (hξ : ∀ᶠ n in atTop, harm (π / θ) (ξ n) = 0) (hξ₀ : harm (π / θ) ξ₀ = 0) (hsl : ξ₀ ∈ Complex.slitPlane)
    (hlim : Tendsto ξ atTop (𝓝 ξ₀)) :
    Tendsto (fun n => ∫⁻ z, F z * cut θ t z * ENNReal.ofReal (exitDens (π / θ) (ξ n) (z t)) ∂pathM θ s t) atTop
      (𝓝 (∫⁻ z, F z * cut θ t z * ENNReal.ofReal (exitDens (π / θ) ξ₀ (z t)) ∂pathM θ s t)) := by
  have := isFinite_pathM hθ hs t
  have hb : ContinuousAt (fun ξ : ℂ => π / θ * ‖ξ‖ ^ (π / θ - 1) / π) ξ₀ :=
    (continuousAt_const.mul (continuous_norm.continuousAt.rpow_const
      (Or.inl (norm_ne_zero_iff.2 (Complex.slitPlane_ne_zero hsl))))).div_const _
  set M := π / θ * ‖ξ₀‖ ^ (π / θ - 1) / π + 1 with hM
  have hev := (hb.tendsto.comp hlim).eventually (gt_mem_nhds (lt_add_one _))
  have hF : Measurable fun z => (F z : ℝ≥0∞) := (ENNReal.continuous_coe.comp F.continuous).measurable
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => (nndist F 0 : ℝ≥0∞) * ENNReal.ofReal M) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n => (hF.mul (measurable_cut θ t)).mul
      ((measurable_exitDens₂ _).comp (measurable_const.prodMk (measurable_eval t))).ennreal_ofReal
  · filter_upwards [hξ, hev] with n h1 h2
    filter_upwards [ae_pathM hθ s t] with z hz
    rw [mul_assoc]
    refine mul_le_mul' (ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound F z)) ?_
    rw [cut, ← ENNReal.ofReal_mul (le_min zero_le_one (Pf.S02_C3.harm_pos hθ hz).le)]
    exact ENNReal.ofReal_le_ofReal ((cut_mul_exit_le hθ h1 hz).trans (le_of_lt h2))
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) (measure_ne_top _ _)
  · filter_upwards [ae_pathM hθ s t] with z hz
    exact ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_ofReal ((continuousAt_exitDens hθ hξ₀ hsl hz).tendsto.comp hlim))
      (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top ((cut_le θ t z).trans_lt ENNReal.one_lt_top).ne))

/-! ## The end points -/

variable {σ ρ : ℝ}

open MoT.Sk02x in
lemma whiten_axPt (σ ρ : ℝ) (b : Bool) (x : ℝ) : whiten σ ρ (axPt b x) = (x : ℂ) * whiten σ ρ (axPt b 1) := by
  cases b <;> apply Complex.ext <;> simp [whiten, axPt, div_eq_mul_inv]; ring

open MoT.Sk02x in
lemma arg_axPt (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (b : Bool) {x : ℝ} (hx : 0 < x) :
    ((whiten σ ρ (axPt b x)).arg = 0 ∨ (whiten σ ρ (axPt b x)).arg = angle ρ) ∧ whiten σ ρ (axPt b x) ≠ 0 := by
  have hs := sin_angle_pos hρ
  have ha := angle_mem hρ
  cases b
  · have e : whiten σ ρ (axPt false x) =
        ((x / (σ * Real.sin (angle ρ)) : ℝ) : ℂ) * (Complex.cos (angle ρ) + Complex.sin (angle ρ) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      apply Complex.ext
      · rw [whiten_re, Complex.re_ofReal_mul]
        simp only [axPt, Bool.cond_false, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im]
        ring
      · rw [whiten_im, Complex.im_ofReal_mul]
        simp only [axPt, Bool.cond_false, Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_im]
        field_simp
        ring
    have hr : 0 < x / (σ * Real.sin (angle ρ)) := by positivity
    have h1 := Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith [ha.1, Real.pi_pos], ha.2.le⟩
    rw [← e] at h1
    exact ⟨Or.inr h1, fun h0 => by rw [h0, Complex.arg_zero] at h1; exact ha.1.ne h1⟩
  · have e : whiten σ ρ (axPt true x) = ((x / (σ * Real.sin (angle ρ)) : ℝ) : ℂ) := by simp [whiten, axPt]
    have hr : 0 < x / (σ * Real.sin (angle ρ)) := by positivity
    rw [e]
    exact ⟨Or.inl (Complex.arg_ofReal_of_nonneg hr.le), Complex.ofReal_ne_zero.2 hr.ne'⟩

open MoT.Sk02x in
lemma harm_axPt (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (b : Bool) {x : ℝ} (hx : 0 < x) :
    harm (π / angle ρ) (whiten σ ρ (axPt b x)) = 0 := by
  rcases (arg_axPt hσ hρ b hx).1 with h | h
  · simp [harm, h]
  · simp [harm, h, div_mul_cancel₀ π (angle_mem hρ).1.ne']

open MoT.Sk02x in
lemma slit_axPt (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (b : Bool) {x : ℝ} (hx : 0 < x) :
    whiten σ ρ (axPt b x) ∈ Complex.slitPlane := by
  obtain ⟨h, h0⟩ := arg_axPt hσ hρ b hx
  refine Complex.mem_slitPlane_iff_arg.2 ⟨?_, h0⟩
  rcases h with h | h
  · rw [h]; exact Real.pi_pos.ne
  · rw [h]; exact (angle_mem hρ).2.ne

end MoT.S02C10B
