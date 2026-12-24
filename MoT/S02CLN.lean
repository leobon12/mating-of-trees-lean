import MoT.S02CLM
import MoT.S24N5AH

/-!
# 2.coneLim, part N: scaling and transfer to the quadrant

`cl_scale`: the right side of the Markov clause under scaling. `exists_coneExc_ray`: the excursion law for `w = (0,l)` and every `-1 < ρ < 1`,
as the image of the law of `exists_fibre` under the scaling with factor `r/r₁` and the inverse of the whitening map.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev InteractingSLE
open scoped NNReal ENNReal Real

namespace MoT.S02CL

open MoT.S24N5A MoT.S02C10B MoT.Sec2C8b MoT.Pf.S02_C2i MoT.Pf.S02_C8bc MoT.Pf.S02_C0

variable {θ : ℝ}

lemma scl_apply (c : ℝ≥0) (x : PathC) (u : ℝ≥0) : scl c x u = ((c : ℝ) : ℂ) * x (u / c ^ 2) := rfl

lemma measurable_scl (c : ℝ≥0) : Measurable (scl c) := measurable_path _ fun _ => (measurable_evalC _).const_mul _

/-- The right side of the Markov clause for the end point `ξ`. -/
def rhs (θ : ℝ) (ξ : ℂ) (s t : ℝ≥0) (Φ : PathC → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ y in Lev.sector θ, ENNReal.ofReal (entrance (π / θ) s y / exitVertex (π / θ) ‖ξ‖) * killedInt θ t y fun x => Φ x * JJ θ ξ (x t)

lemma rhs_ry (hθ : θ ∈ Ioo 0 π) {r : ℝ} (hr : 0 < r) (s t : ℝ≥0) (Φ : PathC → ℝ≥0∞) : rhs θ (ry θ r) s t Φ = (jv θ r)⁻¹ * cl θ s t Φ r := by
  have hj := jv_pos hθ hr
  have hj' : (jv θ r)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hj).ne'
  rw [rhs, cl, norm_ry hr, ← lintegral_const_mul' _ _ hj']
  refine lintegral_congr fun y => ?_
  simp only [dens_eq]
  rw [div_eq_mul_inv, ENNReal.ofReal_mul' (inv_pos.2 hj).le, ENNReal.ofReal_inv_of_pos hj, mul_comm (ENNReal.ofReal _), mul_assoc]
  rfl

/-- **Scaling** of the right side. -/
theorem rhs_scale (hθ : θ ∈ Ioo 0 π) {c : ℝ≥0} (hc : 0 < c) {ξ : ℂ} (hξ : ξ ≠ 0) (s t : ℝ≥0) {Φ : PathC → ℝ≥0∞} (hΦ : Measurable Φ) :
    rhs θ (((c : ℝ) : ℂ) * ξ) (c ^ 2 * s) (c ^ 2 * t) Φ = rhs θ ξ s t fun x => Φ (scl c x) := by
  have hc' : (0 : ℝ) < c := hc
  have hS := (isOpen_sec hθ).measurableSet
  have hn : ‖((c : ℝ) : ℂ) * ξ‖ = c * ‖ξ‖ := by rw [norm_mul, Complex.norm_of_nonneg hc'.le]
  have mJ : Measurable (JJ θ (((c : ℝ) : ℂ) * ξ)) := (measurable_exit (π / θ) _).ennreal_ofReal
  rw [rhs, rhs, lint_sector_scale hθ hc', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hS fun y hy => ?_
  have h1 : killedInt θ (c ^ 2 * t) (((c : ℝ) : ℂ) * y) (fun x => Φ x * JJ θ (((c : ℝ) : ℂ) * ξ) (x (c ^ 2 * t))) =
      (killedInt θ t y fun x => Φ (scl c x) * JJ θ ξ (x t)) * ENNReal.ofReal (c : ℝ)⁻¹ := by
    have m : Measurable fun x : PathC => Φ x * JJ θ (((c : ℝ) : ℂ) * ξ) (x (c ^ 2 * t)) := hΦ.mul (mJ.comp (measurable_evalC _))
    rw [killedInt_scale hθ hc t y m, ← killedInt_mul_const t y _ ENNReal.ofReal_ne_top]
    refine S02CE.killedInt_congr t y fun x hx => ?_
    have e : c ^ 2 * t / c ^ 2 = t := mul_div_cancel_left₀ _ (pow_ne_zero 2 hc.ne')
    rw [scl_apply, e, JJ_scale hc' hξ hx]
    ring
  rw [h1, hn]
  have e1 : ((c ^ 2 * s : ℝ≥0) : ℝ) = (c : ℝ) ^ 2 * s := by push_cast; rfl
  have e2 : (c : ℝ) ^ 2 * (entrance (π / θ) ((c : ℝ) ^ 2 * s) (((c : ℝ) : ℂ) * y) / exitVertex (π / θ) (c * ‖ξ‖)) * (c : ℝ)⁻¹ =
      entrance (π / θ) s y / exitVertex (π / θ) ‖ξ‖ := by
    have h2 : (c : ℝ) ^ (-(π / θ) - 2) = (c : ℝ) ^ (-(π / θ) - 1) * (c : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one (c : ℝ), ← Real.rpow_add hc']; congr 1; ring
    have h3 := (Real.rpow_pos_of_pos hc' (-(π / θ) - 1)).ne'
    have h4 := (Real.rpow_pos_of_pos (norm_pos_iff.2 hξ) (-(π / θ) - 1)).ne'
    have h5 := (Pf.S02_C1.expo_pos hθ).ne'
    have h6 := Real.pi_ne_zero
    have h7 := hc'.ne'
    rw [entrance_scale _ hc' s.coe_nonneg, exitVertex, exitVertex, Real.mul_rpow hc'.le (norm_nonneg _), h2]
    generalize π / θ = p at *
    field_simp
  rw [e1, ← e2, ENNReal.ofReal_mul' (inv_pos.2 hc').le, ENNReal.ofReal_mul (by positivity)]
  ring

/-! ## The map to the quadrant -/

variable {σ ρ : ℝ}

/-- Scaling by `c` and the inverse whitening map. -/
def toQ (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (c : ℝ≥0) (q : Run) : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 :=
  (⟨fun u => (whitenE hσ hρ).symm (scl c q.1 u), by fun_prop⟩, c ^ 2 * q.2)

lemma whiten_toQ (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (c : ℝ≥0) (q : Run) (u : ℝ≥0) :
    whiten σ ρ ((toQ hσ hρ c q).1 u) = ((c : ℝ) : ℂ) * q.1 (u / c ^ 2) := (whitenE hσ hρ).apply_symm_apply _

lemma measurable_toQ (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (c : ℝ≥0) : Measurable (toQ hσ hρ c) := by
  refine Measurable.prodMk (ContinuousMap.measurable_iff_eval.2 fun u => ?_) (measurable_snd.const_mul _)
  exact (whitenE hσ hρ).symm.continuous.measurable.comp (((measurable_evalC _).comp measurable_fst).const_mul _)

lemma embed_toQ (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {c : ℝ≥0} (hc : 0 < c) : MeasurableEmbedding (toQ hσ hρ c) := by
  refine (measurable_toQ hσ hρ c).measurableEmbedding fun q q' h => run_ext (fun u => ?_) ?_
  · have h1 := whiten_toQ hσ hρ c q (c ^ 2 * u)
    rw [h, whiten_toQ, mul_div_cancel_left₀ _ (pow_ne_zero 2 hc.ne')] at h1
    exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (NNReal.coe_ne_zero.2 hc.ne')) h1).symm
  · exact mul_left_cancel₀ (pow_ne_zero 2 hc.ne') (congrArg Prod.snd h)

lemma whiten_injective (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) : Function.Injective (whiten σ ρ) := (whitenE hσ hρ).injective

lemma window_toQ (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {c : ℝ≥0} (hc : 0 < c) (q : Run) (s t : ℝ≥0) :
    window (fun u => whiten σ ρ ((toQ hσ hρ c q).1 u)) (c ^ 2 * s) (c ^ 2 * t) = scl c (window (fun u => q.1 u) s t) := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  simp only [whiten_toQ]
  ext u
  rw [S02CE.window_apply (by fun_prop), scl_apply, S02CE.window_apply q.1.continuous]
  congr 2
  rw [add_div, mul_div_cancel_left₀ _ hc2]
  congr 1
  rcases le_total u (c ^ 2 * t) with h | h
  · rw [min_eq_left h, min_eq_left (div_le_of_le_mul₀ zero_le zero_le (by rwa [mul_comm]))]
  · rw [min_eq_right h, mul_div_cancel_left₀ _ hc2, min_eq_right ((le_div_iff₀ (by positivity)).2 (by rwa [mul_comm]))]

/-- **Existence for the axis `(0,l)`.** -/
theorem exists_coneExc_ray (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {l : ℝ} (hl : 0 < l) : ∃ μ, IsConeExc σ ρ (0, l) μ := by
  have hθ := angle_mem hρ
  obtain ⟨hr, hw⟩ := S24J.whiten_ray hσ hρ hl
  obtain ⟨r1, hr1, κ, hp, hN, hcl⟩ := exists_fibre hθ
  have hr1' : 0 < r1 := II_pos hr1
  set r : ℝ := ‖whiten σ ρ (0, l)‖
  set c : ℝ≥0 := ⟨r / r1, by positivity⟩ with hcdef
  have hcr : (c : ℝ) = r / r1 := rfl
  have hc : 0 < c := by rw [← NNReal.coe_pos, hcr]; positivity
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  have hw' : whiten σ ρ (0, l) = ((c : ℝ) : ℂ) * ry (angle ρ) r1 := by
    rw [← ry_mul, hcr, div_mul_cancel₀ _ hr1'.ne', hw]
    rfl
  have he := embed_toQ hσ hρ hc
  have hae : ∀ {p : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 → Prop}, (∀ᵐ q ∂κ, p (toQ hσ hρ c q)) → ∀ᵐ q ∂κ.map (toQ hσ hρ c), p q := fun h => he.ae_map_iff.2 h
  have hdiv : ∀ {u v : ℝ≥0}, u < c ^ 2 * v ↔ u / c ^ 2 < v := fun {u v} => by rw [div_lt_iff₀ (pos_iff_ne_zero.2 hc2), mul_comm]
  have hq2 : ∀ q, (toQ hσ hρ c q).2 = c ^ 2 * q.2 := fun _ => rfl
  refine ⟨κ.map (toQ hσ hρ c), ⟨by rw [he.map_apply, preimage_univ, measure_univ]⟩, hae ?_, hae ?_, hae ?_, hae ?_, fun s t hs Φ hΦ => ?_⟩
  · filter_upwards [hN] with q hq
    refine whiten_injective hσ hρ ?_
    have h0 : whiten σ ρ 0 = 0 := (whitenE hσ hρ).map_zero
    rw [whiten_toQ, zero_div, hq.1.1, mul_zero, h0]
  · filter_upwards [hN] with q hq
    rw [hq2]
    exact mul_pos (pos_iff_ne_zero.2 hc2) hq.1.2
  · filter_upwards [hN] with q hq u hu0 hu
    rw [hq2, hdiv] at hu
    have h1 := (smul_sector (NNReal.coe_pos.2 hc) _).2 (hq.2.1 (u / c ^ 2) (div_pos hu0 (pos_iff_ne_zero.2 hc2)) hu)
    rw [← whiten_toQ hσ hρ c q u, ← whiten_image_quadrant hσ hρ] at h1
    obtain ⟨z, hz, h2⟩ := h1
    rwa [← whiten_injective hσ hρ h2]
  · filter_upwards [hN] with q hq u hu
    rw [hq2, ← not_lt, hdiv, not_lt] at hu
    refine whiten_injective hσ hρ ?_
    have h1 : fin q = ry (angle ρ) r1 := by
      have h2 := hq.2.2.2
      rw [← Complex.norm_mul_exp_arg_mul_I (fin q), h2.1, show ‖fin q‖ = r1 from h2.2]
      rfl
    rw [whiten_toQ, hq.2.2.1 _ hu, h1, hw']
  · obtain ⟨s', rfl⟩ : ∃ s', s = c ^ 2 * s' := ⟨s / c ^ 2, (mul_div_cancel₀ _ hc2).symm⟩
    obtain ⟨t', rfl⟩ : ∃ t', t = c ^ 2 * t' := ⟨t / c ^ 2, (mul_div_cancel₀ _ hc2).symm⟩
    have hs' : 0 < s' := pos_of_mul_pos_right hs zero_le
    have h1 := fibre_all hθ hr1' hcl hs' t' (hΦ.comp (measurable_scl c))
    rw [he.lintegral_map]
    have h2 : ∀ q : Run, {q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | c ^ 2 * s' + c ^ 2 * t' < q.2}.indicator
        (fun q => Φ (window (fun u => whiten σ ρ (q.1 u)) (c ^ 2 * s') (c ^ 2 * t'))) (toQ hσ hρ c q) =
        {q : Run | s' + t' < q.2}.indicator (fun q => (Φ ∘ scl c) (window (fun u => q.1 u) s' t')) q := fun q => by
      have h3 : c ^ 2 * s' + c ^ 2 * t' < (toQ hσ hρ c q).2 ↔ s' + t' < q.2 := by
        rw [hq2, ← mul_add, mul_lt_mul_iff_right₀ (pos_iff_ne_zero.2 hc2)]
      by_cases h4 : s' + t' < q.2
      · rw [indicator_of_mem (show q ∈ {q : Run | s' + t' < q.2} from h4), indicator_of_mem (show toQ hσ hρ c q ∈ {q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 |
          c ^ 2 * s' + c ^ 2 * t' < q.2} from h3.2 h4), window_toQ hσ hρ hc]
        rfl
      · rw [indicator_of_notMem (show q ∉ {q : Run | s' + t' < q.2} from h4), indicator_of_notMem (show toQ hσ hρ c q ∉ {q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 |
          c ^ 2 * s' + c ^ 2 * t' < q.2} from fun h => h4 (h3.1 h))]
    rw [lintegral_congr h2, h1, ← rhs_ry hθ hr1']
    have h5 := rhs_scale hθ hc (ry_ne (θ := angle ρ) hr1') s' t' hΦ
    rw [← hw'] at h5
    exact h5.symm

end MoT.S02CL
