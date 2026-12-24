import MoT.Pf.S23_C3a

/-!
# 23.C3, large windows: the estimate, reduced to the disk property 23.1 and to open statements of Section 3

`c3_of_holderDisk`. The open statements used are `anc_3_2` (negative moments of the area of a disk), `anc_3_text_symm`
(dilation invariance of the lateral field) and, through `quantum_clock`, the facts of Sections 3 and 4 behind it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real

namespace MoT.Pf.S23_C3

open MoT MoT.Sfc MoT.Anc MoT.Pf.S17_N17_3b

theorem planeContinuity (γ : ℝ) (hm : Measurable (qArea γ : Fld deletedPlane → Measure ℂ)) {B : Set ℂ}
    (hB : MeasurableSet B) : Measurable fun k : PlaneField => planeArea γ k B :=
  (Measure.measurable_coe hB).comp
    (hm.comp (IGBlueprint.Lib.N2_3R.measurable_restrictField (U := (⊤ : Window)) le_D))

/-- **The lateral area has a first negative moment at every scale.** -/
theorem lat_moment {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∃ C D r₀ : ℝ, 0 < r₀ ∧ ∀ α : ℝ, 0 < α → ∀ z : ℂ, α / 16 ≤ ‖z‖ → ‖z‖ ≤ α / 2 → ∀ ρ : ℝ, 0 < ρ / α → ρ / α < r₀ →
      ∫⁻ Y, (A0 γ Y (ball z ρ))⁻¹ ∂gaussField ⊤ latC ≤
        ENNReal.ofReal (Real.exp (-(γ * Q γ * Real.log α))) * ENNReal.ofReal (C * (ρ / α) ^ (-D)) := by
  have hI := MoT.Pf.S17_N17_3c.inputs hγ
  have hres := IGBlueprint.Lib.N2_3R.measurable_restrictField (U := (⊤ : Window)) le_D
  have hgauss := gaussField_spec (U := ⊤) (G := latC) exists_latC
  have hloc : LocGFF deletedPlane ((gaussField ⊤ latC).map (restrictField deletedPlane)) := by
    have h := (anc_3_text_fields hγ).2.2.2.2.1.1
    have e : offMarks ![(0 : ℂ)] = deletedPlane := by
      unfold offMarks deletedPlane
      congr 2
      simp
    rwa [e] at h
  set K : Set ℂ := {u | 1 / 16 ≤ ‖u‖ ∧ ‖u‖ ≤ 1 / 2} with hK
  have hKc : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) (1 / 2)).of_isClosed_subset ?_ fun u hu => ?_
    · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    · rw [mem_closedBall_zero_iff]; exact hu.2
  have hKU : K ⊆ points deletedPlane := by
    intro u hu
    rw [points_D]
    intro h0
    have h1 := hu.1
    rw [mem_singleton_iff.1 h0, norm_zero] at h1
    norm_num at h1
  obtain ⟨C, D, r₀, hr₀, h⟩ := (anc_3_2 hγ).2 deletedPlane MoT.Pf.S17_N17_3c.gC _ MoT.Pf.S17_N17_3c.cont_gC
    (MoT.Pf.S17_N17_3c.gauss_D hgauss) hloc K hKU hKc 1 one_pos
  refine ⟨C, D, r₀, hr₀, fun α hα z hz1 hz2 ρ hρ0 hρ => ?_⟩
  have ha : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  set z' : ℂ := (α : ℂ)⁻¹ * z with hz'
  have hz'K : z' ∈ K := by
    have e : ‖z'‖ = ‖z‖ / α := by
      rw [hz', norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα.le, inv_mul_eq_div]
    constructor
    · rw [e, le_div_iff₀ hα]; linarith
    · rw [e, div_le_iff₀ hα]; linarith
  set F : PlaneField → ℝ≥0∞ := fun Y => (A0 γ Y (ball z' (ρ / α)))⁻¹ with hF
  have hFm : Measurable F := ((Measure.measurable_coe measurableSet_ball).comp (meas_A0 hI.meas)).inv
  have hsym := anc_3_text_symm.2.2.2.1 (α : ℂ) ha
  have hlaw : ∫⁻ Y, F (S03F1.comp ⊤ (mulChart α) Y) ∂gaussField ⊤ latC = ∫⁻ Y, F Y ∂gaussField ⊤ latC := by
    conv_rhs => rw [← hsym.2]
    rw [lintegral_map' hFm.aemeasurable hsym.1]
  have hpre : (fun u : ℂ => (α : ℂ)⁻¹ * u) ⁻¹' ball z' (ρ / α) = ball z ρ := by
    ext u
    have e : dist ((α : ℂ)⁻¹ * u) z' = dist u z / α := by
      rw [hz', dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hα.le, inv_mul_eq_div]
    rw [mem_preimage, mem_ball, mem_ball, e, div_lt_div_iff_of_pos_right hα]
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(γ * Q γ * Real.log α))) with hc
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have heq : ∀ᵐ Y ∂gaussField ⊤ latC, (A0 γ Y (ball z ρ))⁻¹ = c * F (S03F1.comp ⊤ (mulChart α) Y) := by
    filter_upwards [hI.rules] with Y hY
    have h := comp_area (γ := γ) hα (Real.exp_log hα).symm Y hY
    have h' : A0 γ (S03F1.comp ⊤ (mulChart α) Y) (ball z' (ρ / α)) = c * A0 γ Y (ball z ρ) := by
      rw [h, Measure.smul_apply, Measure.map_apply (measurable_const_mul _) measurableSet_ball, hpre, smul_eq_mul]
    simp only [hF]
    rw [h', ENNReal.mul_inv (Or.inl hc0) (Or.inl hct), ← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul]
  have hmm : ∫⁻ Y, F Y ∂gaussField ⊤ latC ≤ ENNReal.ofReal (C * (ρ / α) ^ (-D)) := by
    have h1 := h z' hz'K (ρ / α) ⟨hρ0, hρ⟩
    have hq : Measurable fun k : Fld deletedPlane => qArea γ k (ball z' (ρ / α)) ^ (-(1 : ℝ)) :=
      ((Measure.measurable_coe measurableSet_ball).comp hI.meas).pow_const _
    rw [lintegral_map hq hres] at h1
    simpa only [ENNReal.rpow_neg_one, hF, A0] using h1
  rw [lintegral_congr_ae heq, lintegral_const_mul' _ _ hct, hlaw]
  exact mul_le_mul' le_rfl hmm

/-- Constants: a bound for large `R` with a positive power gives a bound for all `R ≥ 1`. -/
theorem all_of_large {p : ℝ → ℝ≥0∞} (hp : ∀ R, p R ≤ 1) {c R₀ : ℝ} (hc : 0 < c) (hR₀ : 1 ≤ R₀) {A : ℝ}
    (h : ∀ R, R₀ ≤ R → p R ≤ ENNReal.ofReal (A * R ^ (-c))) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ R, 1 ≤ R → p R ≤ ENNReal.ofReal (C * R ^ (-c)) := by
  refine ⟨max A (R₀ ^ c), c, lt_max_of_lt_right (Real.rpow_pos_of_pos (by linarith) _), hc, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  rcases le_total R₀ R with h1 | h1
  · refine (h R h1).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hR0.le _)
  · refine (hp R).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : R ^ c ≤ R₀ ^ c := Real.rpow_le_rpow hR0.le h1 hc.le
    calc (1 : ℝ) = R ^ c * R ^ (-c) := by rw [← Real.rpow_add hR0, add_neg_cancel, Real.rpow_zero]
      _ ≤ max A (R₀ ^ c) * R ^ (-c) :=
        mul_le_mul_of_nonneg_right (h2.trans (le_max_right _ _)) (Real.rpow_nonneg hR0.le _)

set_option maxHeartbeats 800000 in
/-- **23.C3, from the disk property.** -/
theorem c3_of_holderDisk {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hH : HolderDisk γ)
    (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (T : ℝ) (hT : 0 < T) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ R : ℝ, 1 ≤ R →
      P {x | R ≤ Metric.diam ((quantumCurve γ (h x) (ξ x)).η '' Icc (-T) T)} ≤ ENNReal.ofReal (C * R ^ (-c)) := by
  have := hC.prob
  have hI := MoT.Pf.S17_N17_3c.inputs hγ
  obtain ⟨M, hMt, hH⟩ := hH
  obtain ⟨C₁, D, r₀, hr₀, hlat⟩ := lat_moment hγ
  set d : ℝ := dr γ with hd
  have hd0 : 0 < d := by
    have h4 : 0 < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
    exact div_pos h4 (by linarith [hγ.1])
  have hdQ : d = Q γ - γ := by
    have hg : γ ≠ 0 := hγ.1.ne'
    rw [hd]
    unfold dr coneDrift Q QuantumZipper.Qc
    field_simp
    ring
  have hγ0 := hγ.1
  set ε : ℝ := γ * d / (4 * (|D| + 2)) with hε
  have hD2 : 0 < |D| + 2 := by positivity
  have hε0 : 0 < ε := div_pos (mul_pos hγ0 hd0) (by positivity)
  set c₀ : ℝ := min ε (min (γ * d / 4) (d ^ 2 / 64)) with hc₀
  have hc0 : 0 < c₀ := lt_min hε0 (lt_min (by positivity) (by positivity))
  have hev : ∀ᶠ R : ℝ in atTop, 64 ≤ R ∧ 1 ≤ Real.log R ∧ R ^ (-ε) / 64 < r₀ := by
    have h1 : Tendsto (fun R : ℝ => R ^ (-ε) / 64) atTop (𝓝 (0 / 64)) := (tendsto_rpow_neg_atTop hε0).div_const _
    rw [zero_div] at h1
    exact (eventually_ge_atTop 64).and ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and
      (h1.eventually (gt_mem_nhds hr₀)))
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 hev
  set A : ℝ := M.toReal + 1 + 2 * T * |C₁| * (64 : ℝ) ^ D * 131 ^ 2 with hA
  refine all_of_large (fun R => prob_le_one) hc0 (le_max_right R₁ 1) (A := A) fun R hR => ?_
  obtain ⟨h64, hlog, hsmall⟩ := hR₁ R ((le_max_left _ _).trans hR)
  have hR0 : (0 : ℝ) < R := by linarith
  have hR1 : (1 : ℝ) ≤ R := by linarith
  set L : ℝ := Real.log R with hL
  have hexpL : Real.exp L = R := Real.exp_log hR0
  -- the scale
  set m : ℤ := ⌊Real.logb 2 R⌋ - 2 with hm
  have h2m : R / 8 < (2 : ℝ) ^ m ∧ (2 : ℝ) ^ m ≤ R / 4 := by
    have h1 : (2 : ℝ) ^ ⌊Real.logb 2 R⌋ ≤ R := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Int.floor_le (Real.logb 2 R))
      rwa [Real.rpow_intCast, Real.rpow_logb two_pos (by norm_num) hR0] at this
    have h2 : R < (2 : ℝ) ^ (⌊Real.logb 2 R⌋ + 1) := by
      have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (Int.lt_floor_add_one (Real.logb 2 R))
      rw [Real.rpow_logb two_pos (by norm_num) hR0] at this
      rwa [← Int.cast_one, ← Int.cast_add, Real.rpow_intCast] at this
    have e : (2 : ℝ) ^ m = (2 : ℝ) ^ ⌊Real.logb 2 R⌋ / 4 := by
      rw [hm, zpow_sub₀ two_ne_zero]
      norm_num
    rw [zpow_add_one₀ two_ne_zero] at h2
    rw [e]
    constructor <;> linarith
  obtain ⟨Cm, hCmm, hCm1, hCmi, hCmae⟩ := hH m
  -- the net
  set ρ : ℝ := R ^ (1 - ε) / 64 with hρ
  have hρ0 : 0 < ρ := div_pos (Real.rpow_pos_of_pos hR0 _) (by norm_num)
  have hρR : ρ / R = R ^ (-ε) / 64 := by
    rw [hρ, sub_eq_add_neg, Real.rpow_add hR0, Real.rpow_one]
    field_simp
  have hρle : ρ ≤ R / 64 := by
    have := Real.rpow_le_rpow_of_exponent_le hR1 (show 1 - ε ≤ 1 by linarith)
    rw [Real.rpow_one] at this
    exact div_le_div_of_nonneg_right this (by norm_num)
  have hRε1 : 1 ≤ R ^ ε := Real.one_le_rpow hR1 hε0.le
  set N : ℤ := ⌈64 * R ^ ε⌉ with hN
  have hN0 : 0 ≤ N := Int.ceil_nonneg (by positivity)
  classical
  set I : Finset (ℤ × ℤ) := (Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N).filter
    fun p => R / 16 ≤ ‖node ρ p‖ ∧ ‖node ρ p‖ ≤ R / 2 with hIdef
  set S : Set PlaneField := ⋃ p ∈ I, {k | planeArea γ k (ball (node ρ p) ρ) ≤ ENNReal.ofReal (2 * T)} with hS
  have hSm : MeasurableSet S := Finset.measurableSet_biUnion _ fun p _ =>
    measurableSet_le (planeContinuity γ hI.meas measurableSet_ball) measurable_const
  set B : Set Contour := {c | R ^ ε ≤ Cm c} with hB
  have hBm : MeasurableSet B := measurableSet_le measurable_const hCmm
  -- the three events
  have hsub : ∀ᵐ x ∂P, R ≤ Metric.diam ((quantumCurve γ (h x) (ξ x)).η '' Icc (-T) T) →
      x ∈ ξ ⁻¹' B ∨ x ∈ h ⁻¹' S := by
    have hP7 := ae_of_ae_map hC.curve.1 (by rw [hC.curve.2]; exact hCmae)
    filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, hP7] with x hx h7 hdiam
    obtain ⟨hmt, hprop, -, -, h0, τ, -, -, hτ⟩ := hx
    set η := quantumCurve γ (h x) (ξ x) with hη
    by_cases hbig : R ^ ε ≤ Cm (ξ x)
    · exact Or.inl hbig
    refine Or.inr ?_
    have hcont : Continuous η.η := hprop.1
    obtain ⟨a, b, hab, habT, hann, hD⟩ := cross hcont h0 hT hR0 hdiam
    have himg : (ξ x).η '' Icc (τ.symm a) (τ.symm b) = η.η '' Icc a b := by
      rw [hτ]
      change (η.η ∘ τ) '' _ = _
      rw [image_comp, τ.image_Icc, τ.apply_symm_apply, τ.apply_symm_apply]
    set W := η.η '' Icc a b with hW
    have hWann : ∀ u ∈ W, R / 8 ≤ ‖u‖ ∧ ‖u‖ ≤ R / 4 := by
      rintro _ ⟨t, ht, rfl⟩
      exact hann t ht
    have hDle : diam W ≤ R / 2 := by
      refine diam_le_of_forall_dist_le (by positivity) fun u hu v hv => ?_
      rw [dist_eq_norm]
      linarith [norm_sub_le u v, (hWann u hu).2, (hWann v hv).2]
    have hW2 : (ξ x).η '' Icc (τ.symm a) (τ.symm b) ⊆ closedBall 0 (2 * (2 : ℝ) ^ m) := by
      rw [himg]
      intro u hu
      rw [mem_closedBall_zero_iff]
      linarith [(hWann u hu).2, h2m.1]
    obtain ⟨w, hw⟩ := h7 (τ.symm a) (τ.symm b) (τ.symm.strictMono hab) hW2 (by rw [himg]; linarith)
    rw [himg] at hw
    set r : ℝ := (2 : ℝ) ^ m * (diam W / (2 : ℝ) ^ m) ^ (5 / 4 : ℝ) / Cm (ξ x) with hr
    have h2m0 : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos two_pos _
    have hrge : 2 * ρ ≤ r := by
      have h1 : (1 / 2 : ℝ) ≤ diam W / (2 : ℝ) ^ m := by
        rw [le_div_iff₀ h2m0]; linarith [h2m.2]
      have h2 : (1 / 4 : ℝ) ≤ (diam W / (2 : ℝ) ^ m) ^ (5 / 4 : ℝ) := by
        have h3 := Real.rpow_le_rpow (by norm_num) h1 (show (0 : ℝ) ≤ 5 / 4 by norm_num)
        have h4 := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
          (show (5 / 4 : ℝ) ≤ 2 by norm_num)
        rw [Real.rpow_two] at h4
        norm_num at h4 h3 ⊢
        linarith
      have h5 : R / 32 ≤ (2 : ℝ) ^ m * (diam W / (2 : ℝ) ^ m) ^ (5 / 4 : ℝ) := by
        have := mul_le_mul h2m.1.le h2 (by norm_num) h2m0.le
        linarith
      have hC1 : 0 < Cm (ξ x) := lt_of_lt_of_le one_pos (hCm1 _)
      rw [hr, le_div_iff₀ hC1]
      have h6 : 2 * ρ * Cm (ξ x) ≤ 2 * ρ * R ^ ε :=
        mul_le_mul_of_nonneg_left (not_le.1 hbig).le (by positivity)
      have h7 : 2 * ρ * R ^ ε = R / 32 := by
        rw [hρ, sub_eq_add_neg, Real.rpow_add hR0, Real.rpow_one, Real.rpow_neg hR0.le]
        field_simp
        ring
      linarith
    have hr0 : 0 < r := by linarith
    have hwW := hWann w (hw (mem_ball_self hr0))
    have hK : ‖w‖ / ρ + 1 ≤ 64 * R ^ ε := by
      have h1 : ‖w‖ / ρ ≤ 16 * R ^ ε := by
        rw [div_le_iff₀ hρ0]
        have e : 16 * R ^ ε * ρ = R / 4 := by
          rw [hρ, sub_eq_add_neg, Real.rpow_add hR0, Real.rpow_one, Real.rpow_neg hR0.le]
          field_simp
          ring
        rw [e]; exact hwW.2
      linarith
    obtain ⟨p, hp, hp1, hp2⟩ := near_node hρ0 w hK
    have hmemI : ∀ k : ℤ, |(k : ℝ)| ≤ 64 * R ^ ε → k ∈ Finset.Icc (-N) N := by
      intro k hk
      have h1 : |(k : ℝ)| ≤ N := hk.trans (Int.le_ceil _)
      rw [Finset.mem_Icc]
      exact abs_le.1 (by exact_mod_cast h1)
    have hpI : p ∈ I := by
      rw [hIdef, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hmemI _ hp1, hmemI _ hp2⟩, ?_, ?_⟩
      · have := norm_sub_norm_le w (node ρ p)
        rw [norm_sub_rev] at this
        linarith [hwW.1]
      · have := norm_sub_norm_le (node ρ p) w
        linarith [hwW.2]
    have hball : ball (node ρ p) ρ ⊆ η.η '' Icc (-T) T := by
      intro u hu
      refine image_mono habT (hw ?_)
      rw [mem_ball] at hu ⊢
      have h1 := dist_triangle u (node ρ p) w
      rw [dist_eq_norm (node ρ p) w] at h1
      linarith
    show h x ∈ S
    rw [hS]
    refine mem_iUnion₂.2 ⟨p, hpI, (measure_mono hball).trans ?_⟩
    have := hmt (-T) T (by linarith)
    rw [two_mul]
    rw [sub_neg_eq_add] at this
    exact this.le
  -- the curve's constant
  have hPB : P (ξ ⁻¹' B) ≤ ENNReal.ofReal (M.toReal * R ^ (-c₀)) := by
    have h1 : P (ξ ⁻¹' B) = curveLaw γ B := by
      rw [← hC.curve.2, Measure.map_apply_of_aemeasurable hC.curve.1 hBm]
    have hRε0 : 0 < R ^ ε := Real.rpow_pos_of_pos hR0 _
    have h2 : curveLaw γ B ≤ M / ENNReal.ofReal (R ^ ε) := by
      refine le_trans ?_ (ENNReal.div_le_div_right hCmi _)
      refine le_trans (measure_mono fun c hc => ?_)
        (meas_ge_le_lintegral_div hCmm.ennreal_ofReal.aemeasurable (ENNReal.ofReal_pos.2 hRε0).ne'
          ENNReal.ofReal_ne_top)
      exact ENNReal.ofReal_le_ofReal hc
    refine h1.le.trans (h2.trans ?_)
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hMt.ne, div_eq_mul_inv,
      ← ENNReal.ofReal_inv_of_pos hRε0, ← Real.rpow_neg hR0.le]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le hR1 (neg_le_neg (min_le_left _ _))))
  -- the field
  have hPS : P (h ⁻¹' S) ≤ ENNReal.ofReal ((1 + 2 * T * |C₁| * (64 : ℝ) ^ D * 131 ^ 2) * R ^ (-c₀)) := by
    set n : ℕ := ⌈L⌉₊ with hn
    have hn0 : 0 < n := Nat.ceil_pos.2 (by linarith)
    set a : ℝ := d / 2 * L with ha
    have ha0 : 0 < a := mul_pos (by linarith) (by linarith)
    set Bad : Set HalfPath := {b | ∃ t : ℝ≥0, (t : ℝ) ≤ n ∧ b t ≤ -a} with hBad
    set K : ℝ≥0∞ := ENNReal.ofReal (2 * T * R ^ (γ * d / 2 + γ ^ 2)) with hK
    set Lat : Set PlaneField := ⋃ p ∈ I, {Y | A0 γ Y (ball (node ρ p) ρ) ≤ K} with hLat
    have h1 : P (h ⁻¹' S) ≤ (fieldSample ⊤ latC) (coneF γ ⁻¹' S) := by
      obtain ⟨F, hF, heq⟩ := MoT.Pf.S17_N17_3.aemeas_coneF γ
      refine (Measure.le_map_apply hC.field.1 S).trans (le_of_eq ?_)
      rw [hC.field.2, coneField_eq, Measure.map_congr heq, Measure.map_apply hF hSm]
      refine measure_congr ?_
      filter_upwards [heq] with q hq
      show (F q ∈ S) = (coneF γ q ∈ S)
      rw [hq]
    have h2 : (fieldSample ⊤ latC) (coneF γ ⁻¹' S) ≤ wiener Bad + gaussField ⊤ latC Lat := by
      have : IsProbabilityMeasure (fieldSample ⊤ latC) := by infer_instance
      have hprod : fieldSample ⊤ latC = twoSided.prod (gaussField ⊤ latC) := rfl
      have hstart : ∀ᵐ q ∂fieldSample ⊤ latC, Start q.1 := by
        rw [hprod]
        exact Measure.quasiMeasurePreserving_fst.ae ae_start
      have hrule : ∀ᵐ q ∂fieldSample ⊤ latC, AreaRule γ deletedPlane (restrictField deletedPlane q.2) := by
        rw [hprod]
        exact Measure.quasiMeasurePreserving_snd.ae hI.rules
      have hinc : ∀ᵐ q ∂fieldSample ⊤ latC, q ∈ coneF γ ⁻¹' S →
          q ∈ (Prod.fst ⁻¹' ((fun b : TwoSided => b.1) ⁻¹' Bad)) ∪ (Prod.snd ⁻¹' Lat) := by
        have hint : ∀ᵐ q ∂fieldSample ⊤ latC, IntegrableOn (gR γ (MoT.Pf.S17_N17_3b.R γ q.1)) (closedBall 0 1) := by
          rw [hprod]
          exact Measure.quasiMeasurePreserving_fst.ae (ae_int γ)
        filter_upwards [hstart, hrule, hint] with q hq hr hi hmem
        by_cases hbad : q.1.1 ∈ Bad
        · exact Or.inl hbad
        refine Or.inr ?_
        obtain ⟨p, hp, hle⟩ := mem_iUnion₂.1 hmem
        refine mem_iUnion₂.2 ⟨p, hp, ?_⟩
        have hcR := cont_R γ hq
        have hloc : LocallyIntegrable (gR γ (MoT.Pf.S17_N17_3b.R γ q.1)) := locInt (contOn_gR γ hcR) hi
        have heq := (plane_eq γ hcR hloc q.2 hr).1
        change planeArea γ (coneF γ q) (ball (node ρ p) ρ) ≤ ENNReal.ofReal (2 * T) at hle
        rw [show coneF γ q = radField γ (MoT.Pf.S17_N17_3b.R γ q.1) q.2 from rfl, heq,
          withDensity_apply _ measurableSet_ball] at hle
        set e : ℝ := γ * d / 2 + γ ^ 2 with he
        have hlow : ∀ u ∈ ball (node ρ p) ρ,
            ENNReal.ofReal (R ^ (-e)) ≤ E γ (MoT.Pf.S17_N17_3b.R γ q.1) u := by
          intro u hu
          have hpI := (Finset.mem_filter.1 (hIdef ▸ hp)).2
          rw [mem_ball, dist_eq_norm] at hu
          have h1 : 1 ≤ ‖u‖ := by
            have := norm_sub_norm_le (node ρ p) u
            rw [norm_sub_rev] at this
            linarith [hpI.1]
          have h2 : ‖u‖ ≤ R := by
            have := norm_sub_norm_le u (node ρ p)
            linarith [hpI.2]
          have hu0 : 0 < ‖u‖ := by linarith
          set x := Real.log ‖u‖ with hx
          have hx0 : 0 ≤ x := Real.log_nonneg h1
          have hxL : x ≤ L := Real.log_le_log hu0 h2
          have hb : -a < q.1.1 x.toNNReal := by
            by_contra h
            refine hbad ⟨x.toNNReal, ?_, not_lt.1 h⟩
            rw [Real.coe_toNNReal x hx0]
            exact hxL.trans (Nat.le_ceil L)
          have hg : gR γ (MoT.Pf.S17_N17_3b.R γ q.1) u = q.1.1 x.toNNReal - γ * x := by
            simp only [gR, MoT.Pf.S17_N17_3b.R, firstHit, ← hx, if_pos hx0, Real.sqrt_one, one_mul, ← hd]
            rw [hdQ]
            ring
          unfold E
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.rpow_def_of_pos hR0, ← hL, hg]
          refine Real.exp_le_exp.2 ?_
          have h3 : γ * (-a - γ * L) ≤ γ * (q.1.1 x.toNNReal - γ * x) :=
            mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hxL hγ0.le]) hγ0.le
          refine le_trans (le_of_eq ?_) h3
          rw [he, ha]
          ring
        have h5 : ENNReal.ofReal (R ^ (-e)) * A0 γ q.2 (ball (node ρ p) ρ) ≤ ENNReal.ofReal (2 * T) := by
          refine le_trans ?_ hle
          rw [← setLIntegral_const]
          exact setLIntegral_mono' measurableSet_ball hlow
        show A0 γ q.2 (ball (node ρ p) ρ) ≤ K
        have h6 : ENNReal.ofReal (R ^ e) * ENNReal.ofReal (R ^ (-e)) = 1 := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR0.le _), ← Real.rpow_add hR0, add_neg_cancel,
            Real.rpow_zero, ENNReal.ofReal_one]
        have h7 := mul_le_mul' (le_refl (ENNReal.ofReal (R ^ e))) h5
        rw [← mul_assoc, h6, one_mul, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR0.le _)] at h7
        rw [hK, mul_comm (2 * T)]
        exact h7
      refine (measure_mono_ae hinc).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
      · rw [hprod, ← prod_univ, Measure.prod_prod, measure_univ, mul_one]
        refine (measure_mono (preimage_mono (subset_toMeasurable wiener Bad))).trans_eq ?_
        rw [mp_fst.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet, measure_toMeasurable]
      · rw [hprod, ← univ_prod, Measure.prod_prod, measure_univ, one_mul]
    have h3 : wiener Bad ≤ ENNReal.ofReal (R ^ (-c₀)) := by
      refine (bm_low ha0 hn0).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.rpow_def_of_pos hR0, ← hL]
      refine Real.exp_le_exp.2 ?_
      have hnL : (n : ℝ) ≤ 2 * L := by
        have := Nat.ceil_lt_add_one (show 0 ≤ L by linarith)
        rw [← hn] at this
        linarith
      have h4 : d ^ 2 / 64 * L ≤ a ^ 2 / (8 * n) := by
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
        rw [le_div_iff₀ (by positivity), ha]
        have : d ^ 2 / 64 * L * (8 * n) ≤ d ^ 2 / 64 * L * (8 * (2 * L)) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by positivity) (by linarith))
        nlinarith
      have h5 : c₀ ≤ d ^ 2 / 64 := (min_le_right _ _).trans (min_le_right _ _)
      have h6 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ L by linarith)
      linarith
    have h4 : gaussField ⊤ latC Lat ≤ ENNReal.ofReal (2 * T * |C₁| * (64 : ℝ) ^ D * 131 ^ 2 * R ^ (-c₀)) := by
      set X : ℝ := 2 * T * |C₁| * (64 : ℝ) ^ D * R ^ (-(γ * d / 2) + ε * D) with hX
      have hX0 : 0 ≤ X := mul_nonneg (by positivity) (Real.rpow_nonneg hR0.le _)
      have hone : ∀ p ∈ I, gaussField ⊤ latC {Y | A0 γ Y (ball (node ρ p) ρ) ≤ K} ≤ ENNReal.ofReal X := by
        intro p hp
        have hpI := (Finset.mem_filter.1 (hIdef ▸ hp)).2
        have hRe : 0 < 2 * T * R ^ (γ * d / 2 + γ ^ 2) := mul_pos (by linarith) (Real.rpow_pos_of_pos hR0 _)
        have hK0 : K ≠ 0 := (ENNReal.ofReal_pos.2 hRe).ne'
        have hKt : K ≠ ⊤ := ENNReal.ofReal_ne_top
        set F : PlaneField → ℝ≥0∞ := fun Y => (A0 γ Y (ball (node ρ p) ρ))⁻¹ with hF
        have hFm : Measurable F := ((Measure.measurable_coe measurableSet_ball).comp (meas_A0 hI.meas)).inv
        have h1 : gaussField ⊤ latC {Y | A0 γ Y (ball (node ρ p) ρ) ≤ K} ≤ K * ∫⁻ Y, F Y ∂gaussField ⊤ latC := by
          refine le_trans (measure_mono fun Y hY => ?_)
            ((meas_ge_le_lintegral_div hFm.aemeasurable (ENNReal.inv_ne_zero.2 hKt)
              (ENNReal.inv_ne_top.2 hK0)).trans_eq ?_)
          · exact ENNReal.inv_le_inv.2 hY
          · rw [div_eq_mul_inv, inv_inv, mul_comm]
        have h2 := hlat R hR0 (node ρ p) hpI.1 hpI.2 ρ (div_pos hρ0 hR0) (by rw [hρR]; exact hsmall)
        refine h1.trans ((mul_le_mul' le_rfl h2).trans ?_)
        rw [hK, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hRe.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : Real.exp (-(γ * Q γ * Real.log R)) = R ^ (-(γ * Q γ)) := by
          rw [Real.rpow_def_of_pos hR0]; ring_nf
        have e2 : (ρ / R) ^ (-D) = (64 : ℝ) ^ D * R ^ (ε * D) := by
          rw [hρR, Real.div_rpow (Real.rpow_nonneg hR0.le _) (by norm_num), ← Real.rpow_mul hR0.le,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 64), div_inv_eq_mul, neg_mul_neg, mul_comm]
        have e3 : R ^ (γ * d / 2 + γ ^ 2) * R ^ (-(γ * Q γ)) * R ^ (ε * D) = R ^ (-(γ * d / 2) + ε * D) := by
          rw [← Real.rpow_add hR0, ← Real.rpow_add hR0]
          congr 1
          have : Q γ = d + γ := by rw [hdQ]; ring
          rw [this]; ring
        rw [e1, e2, hX, ← e3]
        have h3 : C₁ ≤ |C₁| := le_abs_self _
        have h4 : (0 : ℝ) ≤ 2 * T * R ^ (γ * d / 2 + γ ^ 2) * R ^ (-(γ * Q γ)) * ((64 : ℝ) ^ D * R ^ (ε * D)) := by
          have := Real.rpow_nonneg hR0.le (-(γ * Q γ))
          have := Real.rpow_nonneg hR0.le (ε * D)
          have := Real.rpow_nonneg (show (0 : ℝ) ≤ 64 by norm_num) D
          exact mul_nonneg (mul_nonneg hRe.le (by positivity)) (by positivity)
        have h5 := mul_le_mul_of_nonneg_right h3 h4
        refine le_trans (le_of_eq (by ring)) (h5.trans (le_of_eq (by ring)))
      have hcard : (I.card : ℝ) ≤ (131 * R ^ ε) ^ 2 := by
        have h1 : I.card ≤ (Finset.Icc (-N) N).card * (Finset.Icc (-N) N).card := by
          rw [hIdef, ← Finset.card_product]
          exact Finset.card_filter_le _ _
        have h2 : (((Finset.Icc (-N) N).card : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by
          rw [Int.card_Icc]
          have h3 : (((N + 1 - -N).toNat : ℕ) : ℤ) = 2 * N + 1 := by
            rw [Int.toNat_of_nonneg (by omega)]; ring
          exact_mod_cast h3
        have h4 : (N : ℝ) ≤ 64 * R ^ ε + 1 := (Int.ceil_lt_add_one _).le
        have h5 : (0 : ℝ) ≤ 2 * (N : ℝ) + 1 := by
          have : (0 : ℝ) ≤ N := by exact_mod_cast hN0
          linarith
        have h6 : 2 * (N : ℝ) + 1 ≤ 131 * R ^ ε := by linarith
        calc (I.card : ℝ) ≤ (2 * (N : ℝ) + 1) * (2 * (N : ℝ) + 1) := by rw [← h2]; exact_mod_cast h1
          _ ≤ (131 * R ^ ε) ^ 2 := by rw [sq]; exact mul_le_mul h6 h6 h5 (h5.trans h6)
      have hsum : gaussField ⊤ latC Lat ≤ ENNReal.ofReal ((131 * R ^ ε) ^ 2 * X) := by
        refine (measure_biUnion_finset_le I _).trans ((Finset.sum_le_sum hone).trans ?_)
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_natCast]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hcard) le_rfl
      refine hsum.trans (ENNReal.ofReal_le_ofReal ?_)
      have e4 : (131 * R ^ ε) ^ 2 * X =
          2 * T * |C₁| * (64 : ℝ) ^ D * 131 ^ 2 * R ^ (-(γ * d / 2) + ε * D + (ε + ε)) := by
        rw [hX, Real.rpow_add hR0 _ (ε + ε), Real.rpow_add hR0 ε ε]
        ring
      rw [e4]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1 ?_) (by positivity)
      have h1 : ε * (|D| + 2) = γ * d / 4 := by
        rw [hε]; field_simp
      have h2 : ε * D ≤ ε * |D| := mul_le_mul_of_nonneg_left (le_abs_self _) hε0.le
      have h3 : c₀ ≤ γ * d / 4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    refine h1.trans (h2.trans ((add_le_add h3 h4).trans ?_))
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg hR0.le _)
      (mul_nonneg (by positivity) (Real.rpow_nonneg hR0.le _))]
    exact ENNReal.ofReal_le_ofReal (by rw [add_mul, one_mul])
  have hfin : P {x | R ≤ Metric.diam ((quantumCurve γ (h x) (ξ x)).η '' Icc (-T) T)} ≤
      P (ξ ⁻¹' B) + P (h ⁻¹' S) := by
    refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
    filter_upwards [hsub] with x hx hmem using hx hmem
  refine hfin.trans ((add_le_add hPB hPS).trans ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hR0.le _))
    (mul_nonneg (by positivity) (Real.rpow_nonneg hR0.le _))]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by rw [hA]; ring))

end MoT.Pf.S23_C3
