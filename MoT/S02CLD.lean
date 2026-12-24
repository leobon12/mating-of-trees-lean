import MoT.S02CLC

/-!
# 2.coneLim, part D: the limit at the vertex, as a formula

`limit_form`: the killed motion from `y`, transformed by `J_ξ`, seen on `[s,s+t]`, converges for `y → 0` to the entrance density at age `s`, the killed
motion and `J_ξ` at the end: the right side of the Markov clause of `IsConeExc`. The kernel divided by `h(y)` converges and has a Gaussian bound
(2.C3), `h(y)/J_ξ(y) → 1/j`, and the rest is dominated convergence.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev InteractingSLE
open scoped NNReal ENNReal Real

namespace MoT.S02CL

open MoT.S24N5A MoT.S02C10B MoT.Pf.S02_C2i

variable {θ : ℝ} {ξ : ℂ}

/-- `h/J_ξ` away from the zeros of `h`. -/
lemma harm_div_exit (hθ : θ ∈ Ioo 0 π) (hξ : ξ ≠ 0) {y : ℂ} (hy : y ∈ Lev.sector θ) :
    harm (π / θ) y * (exitDens (π / θ) ξ y)⁻¹ =
      ‖y ^ ((π / θ : ℝ) : ℂ) - ξ ^ ((π / θ : ℝ) : ℂ)‖ ^ 2 / (π / θ * ‖ξ‖ ^ (π / θ - 1) / π) := by
  have h0 := (Pf.S02_C3.harm_pos hθ hy).ne'
  have hp := (Pf.S02_C1.expo_pos hθ).ne'
  have h1 := (Real.rpow_pos_of_pos (norm_pos_iff.2 hξ) (π / θ - 1)).ne'
  have hpi := Real.pi_ne_zero
  rw [exitDens, inv_div]
  generalize ‖y ^ ((π / θ : ℝ) : ℂ) - ξ ^ ((π / θ : ℝ) : ℂ)‖ ^ 2 = D
  generalize hq : π / θ = q at *
  field_simp

lemma tendsto_harm_div (hθ : θ ∈ Ioo 0 π) (hξ : ξ ≠ 0) :
    Tendsto (fun y => harm (π / θ) y * (exitDens (π / θ) ξ y)⁻¹) (𝓝[Lev.sector θ] 0) (𝓝 (exitVertex (π / θ) ‖ξ‖)⁻¹) := by
  have hp := Pf.S02_C1.expo_pos hθ
  have hr : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have h1 : Tendsto (fun y : ℂ => y ^ ((π / θ : ℝ) : ℂ)) (𝓝 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simp only [Complex.norm_cpow_real]
    have h : Tendsto (fun y : ℂ => ‖y‖ ^ (π / θ)) (𝓝 0) (𝓝 (‖(0 : ℂ)‖ ^ (π / θ))) :=
      (continuous_norm.tendsto 0).rpow_const (Or.inr hp.le)
    rwa [norm_zero, Real.zero_rpow hp.ne'] at h
  have h2 : Tendsto (fun y : ℂ => ‖y ^ ((π / θ : ℝ) : ℂ) - ξ ^ ((π / θ : ℝ) : ℂ)‖ ^ 2 / (π / θ * ‖ξ‖ ^ (π / θ - 1) / π)) (𝓝 0)
      (𝓝 (‖(0 : ℂ) - ξ ^ ((π / θ : ℝ) : ℂ)‖ ^ 2 / (π / θ * ‖ξ‖ ^ (π / θ - 1) / π))) :=
    ((h1.sub_const _).norm.pow 2).div_const _
  have e : ‖(0 : ℂ) - ξ ^ ((π / θ : ℝ) : ℂ)‖ ^ 2 / (π / θ * ‖ξ‖ ^ (π / θ - 1) / π) = (exitVertex (π / θ) ‖ξ‖)⁻¹ := by
    rw [zero_sub, norm_neg, Complex.norm_cpow_real, exitVertex]
    have e1 : ‖ξ‖ ^ (-(π / θ) - 1) * (‖ξ‖ ^ (π / θ)) ^ 2 = ‖ξ‖ ^ (π / θ - 1) := by
      rw [sq, ← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
    have h3 := (Real.rpow_pos_of_pos hr (-(π / θ) - 1)).ne'
    have h4 := (Real.rpow_pos_of_pos hr (π / θ)).ne'
    have hpi := Real.pi_ne_zero
    rw [← e1]
    generalize hq : π / θ = q at *
    have := hp.ne'
    field_simp
  rw [← e]
  refine (h2.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy using (harm_div_exit hθ hξ hy).symm

lemma killedInt_mul_const (t : ℝ≥0) (y : ℂ) (Φ : PathC → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    killedInt θ t y (fun x => Φ x * c) = killedInt θ t y Φ * c := by
  simp only [killedInt_eq]
  rw [← lintegral_mul_const' _ _ hc]
  refine lintegral_congr fun w => ?_
  by_cases h : stp t (y, w) ∈ alive θ t
  · simp only [indicator_of_mem h]
  · simp only [indicator_of_notMem h, zero_mul]

lemma killedInt_mono (t : ℝ≥0) (y : ℂ) {Φ Ψ : PathC → ℝ≥0∞} (h : ∀ x, Φ x ≤ Ψ x) : killedInt θ t y Φ ≤ killedInt θ t y Ψ := by
  simp only [killedInt_eq]
  exact lintegral_mono fun w => indicator_le_indicator (h _)

lemma measurable_JJ (θ : ℝ) (ξ : ℂ) : Measurable (JJ θ ξ) := (measurable_exit (π / θ) ξ).ennreal_ofReal

/-- The transformed motion as an integral over its position at age `s`. -/
lemma transform_eq (hθ : θ ∈ Ioo 0 π) {s t : ℝ≥0} (hs : 0 < s) {Φ : PathC → ℝ≥0} (hΦ : Measurable Φ) {y : ℂ} (hy : y ∈ Lev.sector θ) :
    killedInt θ (s + t) y (fun x => Φ (window (fun u => x u) s t) * ENNReal.ofReal (exitDens (π / θ) ξ (x (s + t)) / exitDens (π / θ) ξ y)) =
      ∫⁻ z in Lev.sector θ, ENNReal.ofReal (coneKernel θ s y z * (exitDens (π / θ) ξ y)⁻¹) * killedInt θ t z fun x => Φ x * JJ θ ξ (x t) := by
  have h0 : 0 ≤ (exitDens (π / θ) ξ y)⁻¹ := inv_nonneg.2 (exitDens_nonneg hθ ξ hy)
  have hG : Measurable fun x : PathC => (Φ x : ℝ≥0∞) * JJ θ ξ (x t) := hΦ.coe_nnreal_ennreal.mul ((measurable_JJ θ ξ).comp (measurable_evalC t))
  have e : ∀ x : PathC, (Φ (window (fun u => x u) s t) : ℝ≥0∞) * ENNReal.ofReal (exitDens (π / θ) ξ (x (s + t)) / exitDens (π / θ) ξ y) =
      (fun x : PathC => (Φ x : ℝ≥0∞) * JJ θ ξ (x t) * ENNReal.ofReal (exitDens (π / θ) ξ y)⁻¹) (window (fun u => x u) s t) := fun x => by
    simp only [S02CE.window_apply x.continuous, min_self]
    rw [div_eq_mul_inv, ENNReal.ofReal_mul' h0, mul_assoc]
  simp only [e]
  rw [killedInt_first hθ hy hs t (hG.mul_const _)]
  refine lintegral_congr fun z => ?_
  rw [killedInt_mul_const t z _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul' h0]
  ring

/-- **The limit at the vertex.** -/
theorem limit_form (hθ : θ ∈ Ioo 0 π) (hξ : GoodEnd θ ξ) {s t : ℝ≥0} (hs : 0 < s) {Φ : PathC → ℝ≥0} (hΦ : Measurable Φ)
    (hb : ∃ C, ∀ x, Φ x ≤ C) :
    Tendsto (fun y => killedInt θ (s + t) y
        (fun x => Φ (window (fun u => x u) s t) * ENNReal.ofReal (exitDens (π / θ) ξ (x (s + t)) / exitDens (π / θ) ξ y)))
      (𝓝[Lev.sector θ] 0)
      (𝓝 (∫⁻ z in Lev.sector θ, ENNReal.ofReal (entrance (π / θ) s z / exitVertex (π / θ) ‖ξ‖) *
        killedInt θ t z fun x => Φ x * JJ θ ξ (x t))) := by
  obtain ⟨B, hB⟩ := hb
  have hS := (isOpen_sec hθ).measurableSet
  have hs' : (0 : ℝ) < s := hs
  have hG : Measurable fun x : PathC => (Φ x : ℝ≥0∞) * JJ θ ξ (x t) := hΦ.coe_nnreal_ennreal.mul ((measurable_JJ θ ξ).comp (measurable_evalC t))
  have hg : ∀ z ∈ Lev.sector θ, killedInt θ t z (fun x => Φ x * JJ θ ξ (x t)) ≤ JJ θ ξ z * B := fun z hz => by
    refine (killedInt_mono t z (Ψ := fun x => JJ θ ξ (x t) * B) fun x => ?_).trans ?_
    · rw [mul_comm]
      exact mul_le_mul' le_rfl (ENNReal.coe_le_coe.2 (hB x))
    · rw [killedInt_mul_const t z _ ENNReal.coe_ne_top]
      exact mul_le_mul' (hξ.le t z hz) le_rfl
  obtain ⟨C, c, hC0, hc, hC⟩ := Pf.S02_C3.abs_coneKernel_le_harm hθ hs' le_rfl
  have hC' := hC s ⟨le_rfl, le_rfl⟩
  have hD := tendsto_harm_div hθ hξ.ne
  set d := (exitVertex (π / θ) ‖ξ‖)⁻¹ with hd
  have hd1 : ∀ᶠ y in 𝓝[Lev.sector θ] (0 : ℂ), harm (π / θ) y * (exitDens (π / θ) ξ y)⁻¹ ≤ d + 1 :=
    hD.eventually (ge_mem_nhds (lt_add_one d))
  have hev := Pf.S02_C3.eventually_norm_le_one θ
  -- the factorization of the density
  have hfac : ∀ y ∈ Lev.sector θ, ∀ z, coneKernel θ s y z * (exitDens (π / θ) ξ y)⁻¹ =
      coneKernel θ s y z / harm (π / θ) y * (harm (π / θ) y * (exitDens (π / θ) ξ y)⁻¹) := fun y hy z => by
    have h0 := (Pf.S02_C3.harm_pos hθ hy).ne'
    field_simp
  refine Tendsto.congr' (f₁ := fun y => ∫⁻ z in Lev.sector θ, ENNReal.ofReal (coneKernel θ s y z * (exitDens (π / θ) ξ y)⁻¹) *
    killedInt θ t z fun x => Φ x * JJ θ ξ (x t)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy using (transform_eq hθ hs hΦ hy).symm
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun z => ENNReal.ofReal (C * (d + 1)) * B * (JJ θ ξ z * ENNReal.ofReal (Real.exp (-c * ‖z‖ ^ 2)))) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun y => ?_
    exact (((Pf.S02_C8b2.measurable_coneKernel₂ hθ).comp measurable_prodMk_left).mul_const _).ennreal_ofReal.mul (measurable_killedInt hθ t hG)
  · filter_upwards [hev, hd1] with y hy hy1
    refine (ae_restrict_iff' hS).2 (Eventually.of_forall fun z hz => ?_)
    have h0 := Pf.S02_C3.harm_pos hθ hy.1
    have hq : 0 ≤ harm (π / θ) y * (exitDens (π / θ) ξ y)⁻¹ := mul_nonneg h0.le (inv_nonneg.2 (exitDens_nonneg hθ ξ hy.1))
    have h1 : coneKernel θ s y z * (exitDens (π / θ) ξ y)⁻¹ ≤ C * (d + 1) * Real.exp (-c * ‖z‖ ^ 2) := by
      rw [hfac y hy.1 z]
      have h2 : coneKernel θ s y z / harm (π / θ) y ≤ C * Real.exp (-c * ‖z‖ ^ 2) := by
        rw [div_le_iff₀ h0]
        refine ((le_abs_self _).trans (hC' y hy.1 hy.2 z)).trans_eq (by ring)
      refine (mul_le_mul h2 hy1 hq (by positivity)).trans_eq (by ring)
    calc _ ≤ ENNReal.ofReal (C * (d + 1) * Real.exp (-c * ‖z‖ ^ 2)) * (JJ θ ξ z * B) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal h1) (hg z hz)
      _ = _ := by rw [ENNReal.ofReal_mul' (Real.exp_pos _).le]; ring
  · rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)]
    exact (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top) (hξ.gauss c hc)).ne
  · refine (ae_restrict_iff' hS).2 (Eventually.of_forall fun z hz => ?_)
    refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ?_) (Or.inr ((hg z hz).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)).ne)
    refine (((Pf.S02_C3.abs_entrance_le hθ hs' hC' hz).1.mul hD).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy using (hfac y hy z).symm

end MoT.S02CL
