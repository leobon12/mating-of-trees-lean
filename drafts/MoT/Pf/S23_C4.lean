/- 23.C4, Statement 23.2: the third moments of the diameters of the pieces of a fine partition of
`[-T, T]`, in units of the exterior capacity of `η [-T, T]`, have expectations which tend to zero.

The sum of the powers `5/2` is at most a constant times `C_m²`, `2^m ≤ diam η [-T, T] < 2^(m+1)` and
`C_m` the constant of 23.1 at that scale; `C_m²` is integrable by the tails of the diameter (23.C2,
23.C3) and the moments of `C_m`; and the largest ratio tends to zero because `η` is continuous. The
disks of the pieces are disjoint because the curve has area time. -/
import MoT.Pf.S23_C2
import MoT.Pf.S23_C3b
import MoT.Pf.S23_P7
import MoT.Pf.S23_C4a
import MoT.Pf.S23_C4b

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint MoT MoT.Sfc MoT.Sec23
open scoped NNReal ENNReal Real

namespace MoT.Pf.S23_C4

open MoT.Pf.S23_C4a MoT.Pf.S23_C4b
open QuantumZipper.CA.Koebe

local instance : MeasurableSpace C(ℝ, ℂ) := borel _
local instance : BorelSpace C(ℝ, ℂ) := ⟨rfl⟩

open scoped Classical in
/-- A change of scale of space and time is a measurable map of contours. -/
theorem measurable_scale {a : ℂ} (ha : a ≠ 0) {k : ℝ} (hk : k ≠ 0) :
    Measurable fun c : Contour => retime (dilate a c) fun t => k * t := by
  refine measurable_comap_iff.2 (Measurable.prodMk ?_ ?_)
  · exact measurable_pi_iff.2 fun t => (measurable_eta (k * t)).const_mul a
  · have hiff : ∀ c : Contour, Continuous (fun t => a * c.η (k * t)) ↔ Continuous c.η := by
      intro c
      refine ⟨fun h => ?_, fun h => (h.comp (continuous_const.mul continuous_id)).const_mul a⟩
      have h2 : c.η = fun s => a⁻¹ * (a * c.η (k * (s / k))) := by
        funext s
        rw [mul_div_cancel₀ s hk, inv_mul_cancel_left₀ ha]
      rw [h2]
      exact (h.comp (continuous_id.div_const k)).const_mul a⁻¹
    have h3 : Measurable fun c : Contour => decide (Continuous c.η) :=
      measurable_snd.comp (comap_measurable _)
    have h4 : (fun c : Contour => decide (Continuous (retime (dilate a c) fun t => k * t).η))
        = fun c : Contour => decide (Continuous c.η) := by
      funext c
      exact decide_eq_decide.2 (hiff c)
    exact h4 ▸ h3

/-- The constants of 23.1 at all scales, each with the moments of the first one. -/
theorem scaled (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∃ Cm : ℤ → Contour → ℝ, (∀ m, Measurable (Cm m)) ∧ (∀ m c, 1 ≤ Cm m c) ∧
      (∀ p : ℝ, 0 < p → ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ m, ∫⁻ c, ENNReal.ofReal (Cm m c ^ p) ∂curveLaw γ = K) ∧
      ∀ᵐ c ∂curveLaw γ, ∀ (m : ℤ) (σ τ : ℝ), σ < τ →
        c.interval σ τ ⊆ closedBall 0 (2 * (2 : ℝ) ^ m) → 0 < diam (c.interval σ τ) →
        ∃ w : ℂ, ball w ((2 : ℝ) ^ m * (diam (c.interval σ τ) / (2 : ℝ) ^ m) ^ (5 / 4 : ℝ) / Cm m c) ⊆
          c.interval σ τ := by
  obtain ⟨C, hCm, hC1, hmom, -, hlaw, hae⟩ := MoT.Pf.S23_P7.P7_packing γ hγ
  have hprob : IsProbabilityMeasure (curveLaw γ) := MoT.Pf.S17_N17_3b.curve_prob hγ
  have hprob' : IsProbabilityMeasure (contourLaw (γ ^ 2)) := hprob
  set S : ℤ → Contour → Contour := fun m c =>
    retime (dilate ((2 : ℂ) ^ m)⁻¹ c) fun t => (4 : ℝ) ^ m * t with hS
  have hlaw' : ∀ m, (curveLaw γ).map (S m) = curveLaw γ := hlaw
  have hSm : ∀ m, AEMeasurable (S m) (curveLaw γ) := fun m =>
    (measurable_scale (inv_ne_zero (zpow_ne_zero m two_ne_zero))
      (zpow_ne_zero m four_ne_zero)).aemeasurable
  have hg : ∀ m, AEMeasurable (fun c => C (S m c)) (curveLaw γ) := fun m =>
    hCm.comp_aemeasurable (hSm m)
  set Cm : ℤ → Contour → ℝ := fun m c => max 1 ((hg m).mk _ c) with hCmdef
  have heq : ∀ m, ∀ᵐ c ∂curveLaw γ, Cm m c = C (S m c) := fun m =>
    (hg m).ae_eq_mk.mono fun c hc => by
      simp only [hCmdef, ← hc]
      exact max_eq_right (hC1 _)
  refine ⟨Cm, fun m => measurable_const.max (hg m).measurable_mk, fun m c => le_max_left _ _,
    fun p hp => ⟨_, hmom p hp, fun m => ?_⟩, ?_⟩
  · have hmp : Measurable fun c : Contour => ENNReal.ofReal (C c ^ p) := by fun_prop
    calc ∫⁻ c, ENNReal.ofReal (Cm m c ^ p) ∂curveLaw γ
        = ∫⁻ c, ENNReal.ofReal (C (S m c) ^ p) ∂curveLaw γ :=
          lintegral_congr_ae ((heq m).mono fun c hc => by simp only [hc])
      _ = ∫⁻ c, ENNReal.ofReal (C c ^ p) ∂(curveLaw γ).map (S m) :=
          (lintegral_map' hmp.aemeasurable (hSm m)).symm
      _ = ∫⁻ c, ENNReal.ofReal (C c ^ p) ∂contourLaw (γ ^ 2) := by
          rw [hlaw' m]
          rfl
  · have h2 : ∀ᵐ c ∂curveLaw γ, ∀ m, Cm m c = C (S m c) := ae_all_iff.2 heq
    have h1 : ∀ᵐ c ∂curveLaw γ, ∀ (m : ℤ) (σ τ : ℝ), σ < τ →
        c.interval σ τ ⊆ closedBall 0 (2 * (2 : ℝ) ^ m) → 0 < diam (c.interval σ τ) →
        ∃ w : ℂ, ball w ((2 : ℝ) ^ m * (diam (c.interval σ τ) / (2 : ℝ) ^ m) ^ (5 / 4 : ℝ) / C (S m c)) ⊆
          c.interval σ τ := hae
    filter_upwards [h1, h2] with c hc hc' m σ τ h3 h4 h5
    rw [hc' m]
    exact hc m σ τ h3 h4 h5

theorem summable_zgeom {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : Summable fun m : ℤ => r ^ m.natAbs := by
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using summable_geometric_of_lt_one h0 h1
  · simpa using summable_geometric_of_lt_one h0 h1

/-- **The integrable majorant.** A variable with summably small bins, times square constants with
bounded fourth moments. -/
theorem lintegral_bins_lt_top {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℤ → Set Ω}
    (hB : ∀ m, MeasurableSet (B m)) {g : ℤ → Ω → ℝ≥0∞} (hg : ∀ m, AEMeasurable (g m) P)
    {K : ℝ≥0∞} (hK : K < ⊤) (hgK : ∀ m, ∫⁻ x, g m x ^ (2 : ℝ) ∂P ≤ K)
    {A q : ℝ} (hA : 0 ≤ A) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hPB : ∀ m, P (B m) ≤ ENNReal.ofReal (A * q ^ m.natAbs)) :
    ∫⁻ x, ∑' m : ℤ, (B m).indicator (g m) x ∂P < ⊤ := by
  rw [lintegral_tsum fun m => (hg m).indicator (hB m)]
  have hterm : ∀ m, ∫⁻ x, (B m).indicator (g m) x ∂P
      ≤ K ^ (1 / 2 : ℝ) * ENNReal.ofReal (√A * (√q) ^ m.natAbs) := by
    intro m
    have h1 : ∫⁻ x, (B m).indicator (g m) x ∂P = ∫⁻ x, (g m * (B m).indicator fun _ => (1 : ℝ≥0∞)) x ∂P := by
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ B m <;> simp [hx]
    have h2 : ∫⁻ x, (B m).indicator (fun _ => (1 : ℝ≥0∞)) x ^ (2 : ℝ) ∂P = P (B m) := by
      have : (fun x => (B m).indicator (fun _ => (1 : ℝ≥0∞)) x ^ (2 : ℝ))
          = (B m).indicator fun _ => (1 : ℝ≥0∞) := by
        funext x
        by_cases hx : x ∈ B m <;> simp [hx]
      rw [this, lintegral_indicator_const (hB m), one_mul]
    rw [h1]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two (hg m)
      (aemeasurable_const.indicator (hB m))).trans ?_
    rw [h2]
    refine mul_le_mul' (ENNReal.rpow_le_rpow (hgK m) (by norm_num)) ?_
    refine (ENNReal.rpow_le_rpow (hPB m) (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hA (pow_nonneg hq0 _)) (by norm_num),
      ← Real.sqrt_eq_rpow, Real.sqrt_mul hA]
    congr 2
    rw [Real.sqrt_eq_iff_eq_sq (pow_nonneg hq0 _) (pow_nonneg (Real.sqrt_nonneg _) _), ← pow_mul,
      mul_comm, pow_mul, Real.sq_sqrt hq0]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm) ?_
  rw [ENNReal.tsum_mul_left]
  refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hK.ne) ?_
  have hsq : √q < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using hq1
  exact (Summable.tsum_ofReal_ne_top
    ((summable_zgeom (Real.sqrt_nonneg q) hsq).mul_left √A)).lt_top

variable {Ω : Type} [MeasurableSpace Ω]

/-- The diameter of `η [-T, T]` lies in the bin `[2^m, 2^(m+1))` with a probability which decays
geometrically in `|m|`. -/
theorem prob_bin (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (T : ℝ) (hT : 0 < T) :
    ∃ A q : ℝ, 0 ≤ A ∧ 0 ≤ q ∧ q < 1 ∧ ∀ m : ℤ,
      P {x | diam ((quantumCurve γ (h x) (ξ x)).η '' Icc (-T) T) ∈ Ico ((2 : ℝ) ^ m) (2 ^ (m + 1))}
        ≤ ENNReal.ofReal (A * q ^ m.natAbs) := by
  obtain ⟨C₂, c₂, hC₂, hc₂, h2⟩ := MoT.Pf.S23_C2.c2_small_window γ hγ P h ξ hC T hT
  have hH : MoT.Pf.S23_C3.HolderDisk γ := by
    obtain ⟨Cm, hm, h1, hmom, hae⟩ := scaled γ hγ
    obtain ⟨K, hK, hKm⟩ := hmom 1 one_pos
    refine ⟨K, hK, fun m => ⟨Cm m, hm m, h1 m, ?_, ?_⟩⟩
    · simp only [Real.rpow_one] at hKm
      exact (hKm m).le
    · filter_upwards [hae] with c hc σ τ h3 h4 h5
      exact hc m σ τ h3 h4 h5
  obtain ⟨C₃, c₃, hC₃, hc₃, h3⟩ := MoT.Pf.S23_C3.c3_of_holderDisk γ hγ hH P h ξ hC T hT
  set c := min c₂ c₃ with hc
  have hc0 : 0 < c := lt_min hc₂ hc₃
  set q : ℝ := (2 : ℝ) ^ (-c) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hc0)
  refine ⟨max (C₂ * 2 ^ c₂) C₃, q, le_max_of_le_right hC₃.le, hq0.le, hq1, fun m => ?_⟩
  have hqm : q ^ m.natAbs = (2 : ℝ) ^ (-c * (m.natAbs : ℝ)) := by
    rw [hq, Real.rpow_mul zero_le_two, Real.rpow_natCast]
  have hzp : ∀ (k : ℤ) (e : ℝ), ((2 : ℝ) ^ k) ^ e = (2 : ℝ) ^ ((k : ℝ) * e) := fun k e => by
    rw [Real.rpow_mul zero_le_two, Real.rpow_intCast]
  rcases lt_or_ge m 0 with hm | hm
  · have hρ : (2 : ℝ) ^ (m + 1) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by omega)
    refine (measure_mono fun x hx => ?_).trans
      ((h2 _ (zpow_pos two_pos _) hρ).trans (ENNReal.ofReal_le_ofReal ?_))
    · exact hx.2.le
    have habs : ((m.natAbs : ℝ)) = -(m : ℝ) := by
      rw [Nat.cast_natAbs, abs_of_neg hm]
      push_cast
      ring
    have e1 : ((2 : ℝ) ^ (m + 1)) ^ c₂ = 2 ^ c₂ * 2 ^ ((m : ℝ) * c₂) := by
      rw [hzp, ← Real.rpow_add two_pos]
      congr 1
      push_cast
      ring
    have e2 : (2 : ℝ) ^ ((m : ℝ) * c₂) ≤ q ^ m.natAbs := by
      rw [hqm, habs]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have h4 : (m : ℝ) ≤ 0 := by exact_mod_cast hm.le
      have h5 : c ≤ c₂ := min_le_left _ _
      nlinarith
    rw [e1, ← mul_assoc]
    exact mul_le_mul (le_max_left _ _) e2 (Real.rpow_nonneg zero_le_two _)
      (le_max_of_le_right hC₃.le)
  · have hR : (1 : ℝ) ≤ 2 ^ m := one_le_zpow₀ one_le_two hm
    refine (measure_mono fun x hx => ?_).trans
      ((h3 _ hR).trans (ENNReal.ofReal_le_ofReal ?_))
    · exact hx.1
    have habs : ((m.natAbs : ℝ)) = (m : ℝ) := by
      rw [Nat.cast_natAbs, abs_of_nonneg hm]
    have e2 : ((2 : ℝ) ^ m) ^ (-c₃) ≤ q ^ m.natAbs := by
      rw [hqm, habs, hzp]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have h4 : (0 : ℝ) ≤ m := by exact_mod_cast hm
      have h5 : c ≤ c₃ := min_le_right _ _
      nlinarith
    exact mul_le_mul (le_max_right _ _) e2 (Real.rpow_nonneg (zpow_nonneg zero_le_two _) _)
      (le_max_of_le_right hC₃.le)

/-- **23.2.** -/
theorem c4_sum_cubes (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (T : ℝ) (hT : 0 < T)
    (e : ℕ → ℝ) (he : DenseRange e) (N : ℕ → ℕ) (t : (n : ℕ) → Fin (N n + 1) → ℝ)
    (hmono : ∀ n, Monotone (t n)) (h0 : ∀ n, t n 0 = -T) (h1 : ∀ n, t n (Fin.last (N n)) = T)
    (hmesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i : Fin (N n), t n i.succ - t n i.castSucc ≤ ε) :
    let S : ℕ → Ω → ℝ := fun n x => ∑ i : Fin (N n),
      (Metric.diam ((quantumCurve γ (h x) (ξ x)).η '' Icc (t n i.castSucc) (t n i.succ)) /
        MoT.Sec23.capacity e T (quantumCurve γ (h x) (ξ x)).η) ^ 3
    (∀ n, AEMeasurable (S n) P) ∧ Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (S n x) ∂P) atTop (𝓝 0) := by
  intro S
  have := hC.prob
  obtain ⟨F, hFm, hF⟩ := aemeas_curve hγ hC
  have hκ : (0 : ℝ) < koebeCovConst := koebeCovConst_pos
  set κ : ℝ := koebeCovConst with hκdef
  have hstep : ∀ n (i : Fin (N n)), t n i.castSucc ≤ t n i.succ := fun n i =>
    hmono n i.castSucc_lt_succ.le
  -- measurability
  have hS : ∀ n, AEMeasurable (S n) P := by
    intro n
    refine ⟨fun x => ∑ i : Fin (N n), (diam (F x '' Icc (t n i.castSucc) (t n i.succ)) /
      ‖(normPair e T (F x)).1‖) ^ 3, ?_, ?_⟩
    · refine Finset.measurable_sum _ fun i _ => Measurable.pow_const (Measurable.div ?_ ?_) 3
      · exact (measurable_diam_image (hstep n i)).comp hFm
      · exact ((MoT.Pf.S23_T1.measurable_normPair e T).comp hFm).fst.norm
    · filter_upwards [hF] with x hx
      simp only [S, MoT.Sec23.capacity, hx]
  refine ⟨hS, ?_⟩
  -- the constants and the bins
  obtain ⟨Cm, hCmm, hCm1, hmom, hdisk⟩ := scaled γ hγ
  obtain ⟨K, hK, hKm⟩ := hmom 4 (by norm_num)
  obtain ⟨A, q, hA, hq0, hq1, hbin⟩ := prob_bin γ hγ P h ξ hC T hT
  have hξ : AEMeasurable ξ P := hC.curve.1
  set B : ℤ → Set Ω := fun m => (fun x => diam (F x '' Icc (-T) T)) ⁻¹' Ico ((2 : ℝ) ^ m) (2 ^ (m + 1))
    with hB
  have hBm : ∀ m, MeasurableSet (B m) := fun m =>
    ((measurable_diam_image (by linarith : -T ≤ T)).comp hFm) measurableSet_Ico
  set g : ℤ → Ω → ℝ≥0∞ := fun m x => ENNReal.ofReal (Cm m (ξ x) ^ 2) with hg
  have hgm : ∀ m, AEMeasurable (g m) P := fun m =>
    (((hCmm m).pow_const 2).ennreal_ofReal).comp_aemeasurable hξ
  set G : Ω → ℝ≥0∞ := fun x => ∑' m : ℤ, (B m).indicator (g m) x with hG
  have hGint : ∫⁻ x, G x ∂P < ⊤ := by
    refine lintegral_bins_lt_top hBm hgm hK (fun m => ?_) hA hq0 hq1 fun m => ?_
    · have h2 : ∀ x, g m x ^ (2 : ℝ) = ENNReal.ofReal (Cm m (ξ x) ^ (4 : ℝ)) := by
        intro x
        have h0' : 0 ≤ Cm m (ξ x) := zero_le_one.trans (hCm1 _ _)
        rw [hg]
        show ENNReal.ofReal (Cm m (ξ x) ^ 2) ^ (2 : ℝ) = _
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) zero_le_two, ← Real.rpow_natCast (Cm m (ξ x)) 2,
          ← Real.rpow_mul h0']
        norm_num
      have hmp : AEMeasurable (fun c : Contour => ENNReal.ofReal (Cm m c ^ (4 : ℝ))) (P.map ξ) := by
        have := hCmm m
        exact Measurable.aemeasurable (by fun_prop)
      rw [lintegral_congr h2, ← lintegral_map' hmp hξ, hC.curve.2, hKm m]
    · refine le_trans (measure_mono_ae ?_) (hbin m)
      filter_upwards [hF] with x hx hxB
      change diam (F x '' Icc (-T) T) ∈ Ico _ _ at hxB
      rwa [hx] at hxB
  -- one point of the space
  have hgood : ∀ᵐ x ∂P, (∀ n, ENNReal.ofReal (S n x) ≤ ENNReal.ofReal (4 / κ ^ 3) * G x) ∧
      (G x < ⊤ → Tendsto (fun n => S n x) atTop (𝓝 0)) := by
    have hdisk' : ∀ᵐ x ∂P, ∀ (m : ℤ) (σ τ : ℝ), σ < τ →
        (ξ x).interval σ τ ⊆ closedBall 0 (2 * (2 : ℝ) ^ m) → 0 < diam ((ξ x).interval σ τ) →
        ∃ w : ℂ, ball w ((2 : ℝ) ^ m * (diam ((ξ x).interval σ τ) / (2 : ℝ) ^ m) ^ (5 / 4 : ℝ) / Cm m (ξ x)) ⊆
          (ξ x).interval σ τ := by
      rw [← hC.curve.2] at hdisk
      exact ae_of_ae_map hξ hdisk
    filter_upwards [hF, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC,
      MoT.Pf.S17_N17_3.ae_coupled hγ hC, hdisk'] with x hFx hq hx hd
    set η : ℝ → ℂ := (quantumCurve γ (h x) (ξ x)).η with hη
    obtain ⟨-, hp, hsurj, -, hη0, τ, -, -, hξη⟩ := hq
    have hηc : Continuous η := hp.1
    have hat : (ξ x).atArea := hx.2.1
    have himg : ∀ a b : ℝ, η '' Icc a b = (ξ x).interval (τ.symm a) (τ.symm b) := by
      intro a b
      have h2 : (ξ x).η = η ∘ τ := congrArg Contour.η hξη
      show η '' Icc a b = (ξ x).η '' Icc (τ.symm a) (τ.symm b)
      rw [h2, image_comp, OrderIso.image_Icc, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
    set J := η '' Icc (-T) T with hJ
    have hJc : IsCompact J := isCompact_Icc.image hηc
    have hJn : J.Nontrivial := by
      rw [← not_subsingleton_iff]
      intro hs
      have h2 : volume J = 0 := hs.finite.measure_zero _
      have h3 : τ.symm (-T) < τ.symm T := τ.symm.strictMono (by linarith)
      rw [hJ, himg, hat.2.2 _ _ h3.le, ENNReal.ofReal_eq_zero] at h2
      linarith
    set D := diam J with hD
    have hD0 : 0 < D := diam_pos hJn hJc.isBounded
    set a : ℝ := MoT.Sec23.capacity e T η with ha
    obtain ⟨hDa, ha0⟩ := diam_le_capacity hηc hsurj he hJn
    change D ≤ a / κ at hDa
    change 0 < a at ha0
    obtain ⟨m, hm⟩ := exists_mem_Ico_zpow hD0 (one_lt_two (α := ℝ))
    set M : ℝ := (2 : ℝ) ^ m with hM
    have hM0 : 0 < M := zpow_pos two_pos _
    set Cx : ℝ := Cm m (ξ x) with hCx
    have hCx0 : 0 < Cx := one_pos.trans_le (hCm1 _ _)
    have hDM : D ≤ 2 * M := by
      refine hm.2.le.trans_eq ?_
      rw [zpow_add_one₀ two_ne_zero, mul_comm]
    have hJD : J ⊆ closedBall 0 D := by
      intro w hw
      have h00 : (0 : ℂ) ∈ J := ⟨0, ⟨by linarith, hT.le⟩, hη0⟩
      exact mem_closedBall.2 (dist_le_diam_of_mem hJc.isBounded hw h00)
    have hGx : ENNReal.ofReal (Cx ^ 2) ≤ G x := by
      have hxB : x ∈ B m := by
        show diam (F x '' Icc (-T) T) ∈ Ico _ _
        rw [hFx]
        exact hm
      refine le_trans ?_ (ENNReal.le_tsum m)
      rw [indicator_of_mem hxB]
    have haM : κ * M ≤ a := by
      have h2 := (le_div_iff₀ hκ).1 (hm.1.trans hDa)
      rwa [mul_comm]
    set r : (n : ℕ) → Fin (N n) → ℝ := fun n i => diam (η '' Icc (t n i.castSucc) (t n i.succ)) / a with hr
    have hr0 : ∀ n i, 0 ≤ r n i := fun n i => div_nonneg diam_nonneg ha0.le
    have h52 : ∀ n, ∑ i, r n i ^ (5 / 2 : ℝ) ≤ (1 / κ) ^ (5 / 2 : ℝ) * (4 * Cx ^ 2) := by
      intro n
      set s : Fin (N n + 1) → ℝ := fun i => τ.symm (t n i) with hs
      have hsm : Monotone s := τ.symm.monotone.comp (hmono n)
      have hsum := sum_rpow_le (c := ξ x) hat (N := N n) (s := s) hsm (D := D) (M := M) (Cm := Cx)
        hM0 hD0.le hDM hCx0
        (by
          rw [show (ξ x).interval (s 0) (s (Fin.last (N n))) = J by
            rw [hs, hJ, himg]
            simp only [h0, h1]]
          exact hJD)
        (fun σ τ' h2 h3 h4 => hd m σ τ' h2 h3 h4)
      have h2 : ∀ i : Fin (N n), r n i ^ (5 / 2 : ℝ) ≤ (1 / κ) ^ (5 / 2 : ℝ) *
          (diam ((ξ x).interval (s i.castSucc) (s i.succ)) / M) ^ (5 / 2 : ℝ) := by
        intro i
        rw [← Real.mul_rpow (by positivity) (div_nonneg diam_nonneg hM0.le)]
        refine Real.rpow_le_rpow (hr0 n i) ?_ (by norm_num)
        have h3 : (ξ x).interval (s i.castSucc) (s i.succ) = η '' Icc (t n i.castSucc) (t n i.succ) :=
          (himg _ _).symm
        rw [h3, hr, div_mul_div_comm, one_mul]
        exact div_le_div_of_nonneg_left diam_nonneg (mul_pos hκ hM0) haM
      refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (by positivity) _)
    have h3 : ∀ n (ρ : ℝ), 0 ≤ ρ → (∀ i, r n i ≤ ρ) →
        S n x ≤ ρ ^ (1 / 2 : ℝ) * ((1 / κ) ^ (5 / 2 : ℝ) * (4 * Cx ^ 2)) := by
      intro n ρ hρ hle
      have h4 : ∀ i, r n i ^ 3 ≤ ρ ^ (1 / 2 : ℝ) * r n i ^ (5 / 2 : ℝ) := by
        intro i
        have h5 : r n i ^ 3 = r n i ^ (1 / 2 : ℝ) * r n i ^ (5 / 2 : ℝ) := by
          rw [← Real.rpow_add_of_nonneg (hr0 n i) (by norm_num) (by norm_num), ← Real.rpow_natCast]
          norm_num
        rw [h5]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hr0 n i) (hle i) (by norm_num))
          (Real.rpow_nonneg (hr0 n i) _)
      calc S n x = ∑ i, r n i ^ 3 := rfl
        _ ≤ ∑ i, ρ ^ (1 / 2 : ℝ) * r n i ^ (5 / 2 : ℝ) := Finset.sum_le_sum fun i _ => h4 i
        _ = ρ ^ (1 / 2 : ℝ) * ∑ i, r n i ^ (5 / 2 : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (h52 n) (Real.rpow_nonneg hρ _)
    have hsubJ : ∀ n (i : Fin (N n)), η '' Icc (t n i.castSucc) (t n i.succ) ⊆ J := by
      intro n i
      refine image_mono (Icc_subset_Icc ?_ ?_)
      · exact (h0 n).symm.le.trans (hmono n (Fin.zero_le _))
      · exact (hmono n (Fin.le_last _)).trans (h1 n).le
    refine ⟨fun n => ?_, fun _ => ?_⟩
    · have h4 := h3 n (1 / κ) (by positivity) fun i => by
        have h5 : diam (η '' Icc (t n i.castSucc) (t n i.succ)) ≤ a / κ :=
          (diam_mono (hsubJ n i) hJc.isBounded).trans hDa
        show diam (η '' Icc (t n i.castSucc) (t n i.succ)) / a ≤ 1 / κ
        rw [div_le_iff₀ ha0, one_div_mul_eq_div]
        exact h5
      have h6 : (1 / κ) ^ (1 / 2 : ℝ) * ((1 / κ) ^ (5 / 2 : ℝ) * (4 * Cx ^ 2)) = 4 / κ ^ 3 * Cx ^ 2 := by
        have h7 : (1 / κ) ^ (1 / 2 : ℝ) * (1 / κ) ^ (5 / 2 : ℝ) = (1 / κ) ^ 3 := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast]
          norm_num
        rw [← mul_assoc, h7, one_div_pow]
        ring
      rw [h6] at h4
      refine (ENNReal.ofReal_le_ofReal h4).trans ?_
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_right hGx _
    · set M₀ : ℝ := (1 / κ) ^ (5 / 2 : ℝ) * (4 * Cx ^ 2) with hM₀
      have hM₀0 : 0 ≤ M₀ := mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)
      rw [Metric.tendsto_nhds]
      intro ε hε
      set β : ℝ := ε / (M₀ + 1) with hβ
      have hβ0 : 0 < β := div_pos hε (by linarith)
      obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff_le.1
        ((isCompact_Icc (a := -T) (b := T)).uniformContinuousOn_of_continuous hηc.continuousOn)
        (a * β ^ 2) (by positivity)
      filter_upwards [hmesh δ hδ] with n hn
      have h4 := h3 n (β ^ 2) (sq_nonneg _) fun i => by
        show diam (η '' Icc (t n i.castSucc) (t n i.succ)) / a ≤ β ^ 2
        rw [div_le_iff₀ ha0, mul_comm]
        refine diam_le_of_forall_dist_le (by positivity) ?_
        rintro _ ⟨u, hu', rfl⟩ _ ⟨v, hv', rfl⟩
        have hmemJ : ∀ w ∈ Icc (t n i.castSucc) (t n i.succ), w ∈ Icc (-T) T := fun w hw =>
          ⟨(h0 n).symm.le.trans ((hmono n (Fin.zero_le _)).trans hw.1),
            hw.2.trans ((hmono n (Fin.le_last _)).trans (h1 n).le)⟩
        refine hu u (hmemJ u hu') v (hmemJ v hv') ?_
        refine (Real.dist_le_of_mem_Icc hu' hv').trans (hn i)
      have h5 : (β ^ 2) ^ (1 / 2 : ℝ) = β := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hβ0.le]
      rw [h5] at h4
      have hSn : 0 ≤ S n x := Finset.sum_nonneg fun i _ => pow_nonneg (hr0 n i) 3
      rw [Real.dist_0_eq_abs, abs_of_nonneg hSn]
      refine h4.trans_lt ?_
      rw [hβ, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
  have hfin : ∫⁻ x, ENNReal.ofReal (4 / κ ^ 3) * G x ∂P ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGint.ne
  have hGm : AEMeasurable G P := AEMeasurable.ennreal_tsum fun m => (hgm m).indicator (hBm m)
  have hlim : ∀ᵐ x ∂P, Tendsto (fun n => ENNReal.ofReal (S n x)) atTop (𝓝 0) := by
    filter_upwards [hgood, ae_lt_top' hGm hGint.ne] with x hx hGx
    have := ENNReal.tendsto_ofReal (hx.2 hGx)
    rwa [ENNReal.ofReal_zero] at this
  have := tendsto_lintegral_of_dominated_convergence' (μ := P)
    (F := fun n x => ENNReal.ofReal (S n x)) (f := fun _ => 0)
    (fun x => ENNReal.ofReal (4 / κ ^ 3) * G x) (fun n => (hS n).ennreal_ofReal)
    (fun n => hgood.mono fun x hx => hx.1 n) hfin hlim
  simpa using this

end MoT.Pf.S23_C4
