import MoT.Num.N23_FarBDef
import QuantumZipper.Proofs.Thm11.ClockIntegrable
import QuantumZipper.Proofs.Thm18.LWRenew2HitAdapt
import QuantumZipper.Proofs.Zipper.ESMLMeas
import QuantumZipper.Proofs.RS.HullBasics

/-! # The first time at which the state of two points lies in a closed set

The flow of a point is defined until the point is swallowed. For two points `z`, `w` of the upper half-plane and a closed set `C` of
states, the first time at which neither point is swallowed and `farState` lies in `C` is a stopping time of the natural filtration of
the driving Brownian motion, for every sample point and without completing the filtration (`exists_first_time`). A limit of times at
which the imaginary parts stay above a positive level is a time at which the points are not swallowed, and so the event `τ ≤ t` is
given by countably many times. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped NNReal ENNReal Topology

namespace MoT.N23

open QuantumZipper QuantumZipper.FrozenMart QuantumZipper.Thm18Asm

/-! ## One path -/

/-- Neither of the two points is swallowed at time `t`. -/
def Alive (U : ℝ → ℝ) (z w : ℂ) (t : ℝ) : Prop := z ∉ fwdHull U t ∧ w ∉ fwdHull U t

theorem Alive.mono {U : ℝ → ℝ} {z w : ℂ} {s t : ℝ} (h : Alive U z w t) (hst : s ≤ t) : Alive U z w s :=
  ⟨fun h1 => h.1 (fwdHull_mono.1 hst h1), fun h1 => h.2 (fwdHull_mono.1 hst h1)⟩

/-- The state of one point is continuous a little beyond a time at which the point is not swallowed. -/
theorem state1_continuousOn {U : ℝ → ℝ} (hU : Continuous U) {z : ℂ} (hz : 0 < z.im) {T : ℝ} (hT : 0 ≤ T) (h : z ∉ fwdHull U T) :
    ∃ T' > T, (∀ t < T', 0 ≤ t → z ∉ fwdHull U t) ∧
      ContinuousOn (fun t => (fwdMap U t z, FwdClock.fwdLogCR U t z)) (Icc 0 T') := by
  obtain ⟨-, T', hT', u, hu⟩ := (FwdHolo.mem_compl_fwdHull_iff hT).1 ⟨hz, h⟩
  refine ⟨T', hT', fun t ht ht0 => LoewnerAlgebra.not_mem_fwdHull_of_sol ht0 ht ⟨u, hu⟩, ?_⟩
  exact (FwdClock.isForwardSol_fwdMap hU hz hu).1.prodMk
    fun t ht => (FwdClock.hasDerivWithinAt_fwdLogCR hU hz ⟨u, hu⟩ ht).continuousWithinAt

theorem state_continuousOn {U : ℝ → ℝ} (hU : Continuous U) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) {T : ℝ} (hT : 0 ≤ T)
    (h : Alive U z w T) : ∃ T' > T, (∀ t < T', 0 ≤ t → Alive U z w t) ∧ ContinuousOn (farState U z w) (Icc 0 T') := by
  obtain ⟨T₁, h1, h2, h3⟩ := state1_continuousOn hU hz hT h.1
  obtain ⟨T₂, h4, h5, h6⟩ := state1_continuousOn hU hw hT h.2
  refine ⟨min T₁ T₂, lt_min h1 h4, fun t ht ht0 => ⟨h2 t (ht.trans_le (min_le_left _ _)) ht0, h5 t (ht.trans_le (min_le_right _ _)) ht0⟩, ?_⟩
  exact (h3.mono (Icc_subset_Icc_right (min_le_left _ _))).prodMk (h6.mono (Icc_subset_Icc_right (min_le_right _ _)))

/-- A point whose imaginary part stays above a positive level is not swallowed in the limit. -/
theorem notMem_fwdHull_of_tendsto {U : ℝ → ℝ} (hU : Continuous U) {z : ℂ} (hz : 0 < z.im) {c : ℝ} (hc : 0 < c) {q : ℕ → ℝ}
    {s : ℝ} (hq : Tendsto q atTop (𝓝 s)) (hq0 : ∀ n, 0 ≤ q n) (h : ∀ n, z ∉ fwdHull U (q n))
    (him : ∀ n, c ≤ (fwdMap U (q n) z).im) : z ∉ fwdHull U s := by
  intro hs
  have hle : swallowTime U z ≤ ENNReal.ofReal s := hs.2
  have hfin : swallowTime U z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hσ : swallowTime U z = ENNReal.ofReal (swallowTime U z).toReal := (ENNReal.ofReal_toReal hfin).symm
  have hs0 : 0 ≤ s := ge_of_tendsto' hq hq0
  obtain ⟨t, ht0, htσ, htc⟩ := FwdClock.exists_im_fwdMap_lt_of_swallowTime hU hz hσ hc
  have hts : t < s := htσ.trans_le (by
    rw [hσ, ENNReal.ofReal_le_ofReal_iff hs0] at hle; exact hle)
  obtain ⟨n, hn⟩ := (hq.eventually_const_lt hts).exists
  have := (RS.im_fwdMap_le_of_le hU ht0 hn.le ⟨hz, h n⟩).1
  linarith [him n]

/-- The condition at one time that is tested at countably many times. -/
def NearC (U : ℝ → ℝ) (z w : ℂ) (C : Set E2) (c d r : ℝ) : Prop :=
  Alive U z w r ∧ c ≤ (farState U z w r).1.1.im ∧ c ≤ (farState U z w r).2.1.im ∧ infDist (farState U z w r) C < d

theorem exists_mem_iff_rat {U : ℝ → ℝ} (hU : Continuous U) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) {C : Set E2} (hC : IsClosed C)
    (hCn : C.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    (∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ Alive U z w s ∧ farState U z w s ∈ C) ↔
      ∃ n : ℕ, ∀ m : ℕ, ∃ q : ℚ, 0 ≤ q ∧ NearC U z w C (1 / ((n : ℝ) + 1)) (1 / ((m : ℝ) + 1)) (min (q : ℝ) t) := by
  constructor
  · rintro ⟨s, hs0, hst, hal, hsC⟩
    have h1 : 0 < (farState U z w s).1.1.im := FwdHolo.mapsTo_fwdMap hU hs0 ⟨hz, hal.1⟩
    have h2 : 0 < (farState U z w s).2.1.im := FwdHolo.mapsTo_fwdMap hU hs0 ⟨hw, hal.2⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min h1 h2)
    refine ⟨n, fun m => ?_⟩
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hd : infDist (farState U z w s) C = 0 := infDist_zero_of_mem hsC
    rcases hst.eq_or_lt with rfl | hlt
    · obtain ⟨q, hq⟩ := exists_rat_gt s
      refine ⟨q, by exact_mod_cast hs0.trans hq.le, ?_⟩
      rw [min_eq_right hq.le]
      exact ⟨hal, (hn.trans_le (min_le_left _ _)).le, (hn.trans_le (min_le_right _ _)).le, by rw [hd]; exact hm⟩
    · obtain ⟨T', hT', hal', hcont⟩ := state_continuousOn hU hz hw hs0 hal
      have hc := (hcont s ⟨hs0, hT'.le⟩).mono_of_mem_nhdsWithin
        (show Icc (0 : ℝ) T' ∈ 𝓝[>] s from mem_of_superset (Ioo_mem_nhdsGT hT') fun x hx => ⟨hs0.trans hx.1.le, hx.2.le⟩)
      have ho : IsOpen {x : E2 | 1 / ((n : ℝ) + 1) < x.1.1.im ∧ 1 / ((n : ℝ) + 1) < x.2.1.im ∧ infDist x C < 1 / ((m : ℝ) + 1)} := by
        have hi1 : Continuous fun x : E2 => x.1.1.im := Complex.continuous_im.comp (continuous_fst.comp continuous_fst)
        have hi2 : Continuous fun x : E2 => x.2.1.im := Complex.continuous_im.comp (continuous_fst.comp continuous_snd)
        have ho1 : IsOpen {x : E2 | 1 / ((n : ℝ) + 1) < x.1.1.im} := isOpen_lt continuous_const hi1
        have ho2 : IsOpen {x : E2 | 1 / ((n : ℝ) + 1) < x.2.1.im} := isOpen_lt continuous_const hi2
        have ho3 : IsOpen {x : E2 | infDist x C < 1 / ((m : ℝ) + 1)} := isOpen_lt (continuous_infDist_pt C) continuous_const
        exact ho1.and (ho2.and ho3)
      have hev := hc.eventually_mem (ho.mem_nhds ⟨hn.trans_le (min_le_left _ _), hn.trans_le (min_le_right _ _), by rw [hd]; exact hm⟩)
      obtain ⟨b, hb, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (hev.and (Ioo_mem_nhdsGT (lt_min hT' hlt)))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s < b from hb)
      obtain ⟨h3, h4⟩ := hsub ⟨hq1, hq2⟩
      refine ⟨q, by exact_mod_cast hs0.trans hq1.le, ?_⟩
      rw [min_eq_left (h4.2.le.trans (min_le_right _ _))]
      exact ⟨hal' _ (h4.2.trans_le (min_le_left _ _)) (hs0.trans hq1.le), h3.1.le, h3.2.1.le, h3.2.2⟩
  · rintro ⟨n, h⟩
    choose q hq0 hq using h
    have hc : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hmem : ∀ m, min (q m : ℝ) t ∈ Icc 0 t := fun m => ⟨le_min (by exact_mod_cast hq0 m) ht, min_le_right _ _⟩
    obtain ⟨s, hs, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
    have hal : Alive U z w s :=
      ⟨notMem_fwdHull_of_tendsto hU hz hc hlim (fun m => (hmem _).1) (fun m => (hq _).1.1) fun m => (hq _).2.1,
        notMem_fwdHull_of_tendsto hU hw hc hlim (fun m => (hmem _).1) (fun m => (hq _).1.2) fun m => (hq _).2.2.1⟩
    refine ⟨s, hs.1, hs.2, hal, ?_⟩
    obtain ⟨T', hT', -, hcont⟩ := state_continuousOn hU hz hw hs.1 hal
    have h1 : Tendsto (fun m => min (q (φ m) : ℝ) t) atTop (𝓝[Icc 0 T'] s) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩
      filter_upwards [hlim.eventually_lt_const hT'] with m hm
      exact ⟨(hmem _).1, hm.le⟩
    have h2 := ((continuous_infDist_pt C).tendsto _).comp ((hcont s ⟨hs.1, hT'.le⟩).tendsto.comp h1)
    have h3 : Tendsto (fun m : ℕ => 1 / ((φ m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have h4 : infDist (farState U z w s) C ≤ 0 := le_of_tendsto_of_tendsto' h2 h3 fun m => (hq (φ m)).2.2.2.le
    exact (hC.mem_iff_infDist_zero hCn).2 (le_antisymm h4 infDist_nonneg)

/-- The first time exists. -/
theorem exists_least_time {U : ℝ → ℝ} (hU : Continuous U) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) {C : Set E2} (hC : IsClosed C)
    {t : ℝ} (ht : 0 ≤ t) (hal : Alive U z w t) (htC : farState U z w t ∈ C) :
    ∃ s : ℝ, 0 ≤ s ∧ Alive U z w s ∧ farState U z w s ∈ C ∧ ∀ r : ℝ, 0 ≤ r → Alive U z w r → farState U z w r ∈ C → s ≤ r := by
  obtain ⟨T', hT', -, hcont⟩ := state_continuousOn hU hz hw ht hal
  have hS : IsCompact (Icc 0 t ∩ farState U z w ⁻¹' C) :=
    isCompact_Icc.of_isClosed_subset ((hcont.mono (Icc_subset_Icc_right hT'.le)).preimage_isClosed_of_isClosed isClosed_Icc hC)
      inter_subset_left
  obtain ⟨s, hs, hsl⟩ := hS.exists_isLeast ⟨t, ⟨ht, le_rfl⟩, htC⟩
  refine ⟨s, hs.1.1, hal.mono hs.1.2, hs.2, fun r hr _ hrC => ?_⟩
  rcases le_total r t with h1 | h1
  · exact hsl ⟨⟨hr, h1⟩, hrC⟩
  · exact hs.1.2.trans h1

/-! ## Measurability at a fixed time -/

/-- For a measurable family of continuous paths the state of one point at a fixed time is measurable where the point is not
swallowed. -/
theorem state1_measurable {Ω : Type} [MeasurableSpace Ω] {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ r, Measurable (X r))
    (hXc : ∀ ω, Continuous (X · ω)) (κ : ℝ) {z : ℂ} (hz : 0 < z.im) {r : ℝ} (hr : 0 ≤ r) :
    MeasurableSet {ω | z ∈ fwdHull (drive κ X ω) r} ∧ ∃ Y : Ω → ℂ × ℝ, Measurable Y ∧
      ∀ ω, z ∉ fwdHull (drive κ X ω) r → Y ω = (fwdMap (drive κ X ω) r z, FwdClock.fwdLogCR (drive κ X ω) r z) := by
  have hW : ∀ ω, Continuous (drive κ X ω) := fun ω => continuous_drive_path hXc ω
  have hsec : ∀ b : ℂ, Measurable fun ω : Ω => (b, ω) := fun b => measurable_const.prodMk measurable_id
  have hhull : ∀ b : ℂ, MeasurableSet {ω | b ∈ fwdHull (drive κ X ω) r} := fun b =>
    hsec b (NonSwallow.measurableSet_fwdHull_prod hXm hXc κ hr)
  set M : ℂ → Ω → ℂ := fun b ω =>
    {p : ℂ × Ω | p.1 ∈ H \ fwdHull (drive κ X p.2) r}.indicator (fun p => fwdMap (drive κ X p.2) r p.1) (b, ω) with hM
  have hMm : ∀ b, Measurable (M b) := fun b => (ClockInt.measurable_fwdMap_dom hXm hXc κ hr ⟨hr, le_rfl⟩).comp (hsec b)
  have hMe : ∀ b ω, b ∈ H \ fwdHull (drive κ X ω) r → M b ω = fwdMap (drive κ X ω) r b := fun b ω h =>
    indicator_of_mem (s := {p : ℂ × Ω | p.1 ∈ H \ fwdHull (drive κ X p.2) r}) (a := (b, ω)) h _
  set h : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) with hh
  have h0 : ∀ n, h n ≠ 0 := fun n => by rw [hh]; exact Complex.ofReal_ne_zero.2 (by positivity)
  have hlim0 : Tendsto h atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [hh, Function.comp_def, Complex.ofReal_zero] using this
  have hlim : Tendsto h atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨hlim0, Eventually.of_forall h0⟩
  set S : Set Ω := {ω | z ∈ fwdHull (drive κ X ω) r}ᶜ with hS
  have hSm : MeasurableSet S := (hhull z).compl
  set D : Ω → ℂ := S.indicator fun ω => deriv (fwdMap (drive κ X ω) r) z with hD
  have hDm : Measurable D := by
    have hq : ∀ n, Measurable fun ω => (h n)⁻¹ • (M (z + h n) ω - M z ω) := fun n => by
      have h5 : Measurable fun ω => M (z + h n) ω - M z ω := (hMm (z + h n)).sub (hMm z)
      exact h5.const_smul (h n)⁻¹
    refine measurable_of_tendsto_metrizable
      (f := fun n => S.indicator fun ω => (h n)⁻¹ • (M (z + h n) ω - M z ω))
      (fun n => (hq n).indicator hSm) (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases hω : ω ∈ S
    · simp only [hD, indicator_of_mem hω]
      have hzω : z ∈ H \ fwdHull (drive κ X ω) r := ⟨hz, hω⟩
      have h1 := FwdHolo.hasDerivAt_fwdMap (hW ω) hr hzω
      have h2 := (hasDerivAt_iff_tendsto_slope_zero.1 h1).comp hlim
      rw [h1.deriv]
      refine h2.congr' ?_
      have h3 : Tendsto (fun n => z + h n) atTop (𝓝 z) := by
        have h4 := hlim0.const_add z
        rwa [add_zero] at h4
      filter_upwards [h3.eventually_mem ((FwdHolo.isOpen_compl_fwdHull (hW ω) hr).mem_nhds hzω)] with n hn
      simp only [Function.comp_apply]
      rw [hMe _ ω hn, hMe _ ω hzω]
    · simp only [hD, indicator_of_notMem hω]
      exact tendsto_const_nhds
  refine ⟨hhull z, fun ω => (M z ω, Real.log (M z ω).im - Real.log ‖D ω‖), ?_, fun ω hω => ?_⟩
  · exact (hMm z).prodMk ((Real.measurable_log.comp (Complex.measurable_im.comp (hMm z))).sub (Real.measurable_log.comp hDm.norm))
  · have hzω : z ∈ H \ fwdHull (drive κ X ω) r := ⟨hz, hω⟩
    have h1 : D ω = deriv (fwdMap (drive κ X ω) r) z := indicator_of_mem (s := S) hω _
    simp only [h1, hMe z ω hzω, FwdClock.fwdLogCR]
    rw [FwdClock.norm_deriv_fwdMap (hW ω) hr hzω, Real.log_exp]

/-- The state of one point at time `r` depends on the path up to time `r` only. -/
theorem state1_congr {W W' : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : EqOn W W' (Icc 0 r)) (z : ℂ) :
    (fwdMap W r z, FwdClock.fwdLogCR W r z) = (fwdMap W' r z, FwdClock.fwdLogCR W' r z) := by
  have h1 : ∀ s ∈ Icc (0 : ℝ) r, fwdMap W s z = fwdMap W' s z := fun s hs =>
    ESM.fwdMap_congr_drive_ext hs.1 (fun u hu => h ⟨hu.1, hu.2.trans hs.2⟩) z
  have h2 : logDerivFwd W r z = logDerivFwd W' r z := by
    unfold logDerivFwd
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hr] at hs
    simp only [h1 s hs]
  rw [FwdClock.fwdLogCR, FwdClock.fwdLogCR, h1 r ⟨hr, le_rfl⟩, h2]

variable {κ : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- **The state is adapted** where the point is not swallowed. -/
theorem state1_adapted (hS : LWFar.SMSetup P B 𝓕) (κ : ℝ) {z : ℂ} (hz : 0 < z.im) (r : ℝ≥0) :
    MeasurableSet[𝓕 r] {ω | z ∈ fwdHull (drive κ B ω) r} ∧ ∃ Y : Ω → ℂ × ℝ, Measurable[𝓕 r] Y ∧
      ∀ ω, z ∉ fwdHull (drive κ B ω) r → Y ω = (fwdMap (drive κ B ω) r z, FwdClock.fwdLogCR (drive κ B ω) r z) := by
  have heq := fun ω => LWFar.drive_hitStopPath_eqOn (B := B) κ r ω
  have hhull : ∀ ω, z ∈ fwdHull (drive κ B ω) r ↔ z ∈ fwdHull (drive κ (LWFar.hitStopPath B r) ω) r := fun ω =>
    LWFar.lwc_mem_fwdHull_congr (continuous_drive_path hS.cont ω) (continuous_drive_path (LWFar.hitStopPath_cont hS r) ω)
      r.coe_nonneg (heq ω) z
  obtain ⟨h1, Y, h2, h3⟩ := @state1_measurable Ω (𝓕 r) (LWFar.hitStopPath B r) (LWFar.hitStopPath_coord_meas hS r)
    (LWFar.hitStopPath_cont hS r) κ z hz r r.coe_nonneg
  refine ⟨?_, Y, h2, fun ω hω => ?_⟩
  · have e : {ω | z ∈ fwdHull (drive κ B ω) r} = {ω | z ∈ fwdHull (drive κ (LWFar.hitStopPath B r) ω) r} := by
      ext ω; exact hhull ω
    rw [e]; exact h1
  · rw [h3 ω fun h => hω ((hhull ω).2 h)]
    exact (state1_congr r.coe_nonneg (heq ω) z).symm

/-- An event given by the state at time `r` belongs to the past of `r`. -/
theorem measurableSet_state (hS : LWFar.SMSetup P B 𝓕) (κ : ℝ) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (r : ℝ≥0) {O : Set E2}
    (hO : MeasurableSet O) : MeasurableSet[𝓕 r] {ω | Alive (drive κ B ω) z w r ∧ farState (drive κ B ω) z w r ∈ O} := by
  obtain ⟨h1, Y, h2, h3⟩ := state1_adapted hS κ hz r
  obtain ⟨h4, Y', h5, h6⟩ := state1_adapted hS κ hw r
  have e : {ω | Alive (drive κ B ω) z w r ∧ farState (drive κ B ω) z w r ∈ O} =
      ({ω | z ∈ fwdHull (drive κ B ω) r}ᶜ ∩ {ω | w ∈ fwdHull (drive κ B ω) r}ᶜ) ∩ (fun ω => (Y ω, Y' ω)) ⁻¹' O := by
    ext ω
    constructor
    · rintro ⟨h7, h8⟩
      refine ⟨h7, ?_⟩
      show (Y ω, Y' ω) ∈ O
      rw [h3 ω h7.1, h6 ω h7.2]; exact h8
    · rintro ⟨h7, h8⟩
      refine ⟨h7, ?_⟩
      have h9 : (Y ω, Y' ω) ∈ O := h8
      rw [h3 ω h7.1, h6 ω h7.2] at h9; exact h9
  rw [e]
  have h10 : Measurable[𝓕 r] fun ω => (Y ω, Y' ω) := Measurable.prodMk h2 h5
  exact (h1.compl.inter h4.compl).inter (h10 hO)

/-! ## The stopping time -/

/-- **The first time in a closed set.** `C` is a closed set of states of two points. There is a stopping time `τ` of the natural
filtration such that `τ ≤ t` if and only if at some time `s ≤ t` neither point is swallowed and the state lies in `C`; where `τ` is
finite, this holds at the time `τ`. -/
theorem exists_first_time (hS : LWFar.SMSetup P B 𝓕) (κ : ℝ) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) {C : Set E2}
    (hC : IsClosed C) : ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 τ ∧
      (∀ ω, ∀ t : ℝ≥0, τ ω ≤ t ↔
        ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ Alive (drive κ B ω) z w s ∧ farState (drive κ B ω) z w s ∈ C) ∧
      ∀ ω, ∀ t : ℝ≥0, τ ω = t → Alive (drive κ B ω) z w t ∧ farState (drive κ B ω) z w t ∈ C := by
  classical
  have hW : ∀ ω, Continuous (drive κ B ω) := fun ω => continuous_drive_path hS.cont ω
  have hex : ∀ ω, ∃ τ : WithTop ℝ≥0, (∀ t : ℝ≥0, τ ≤ t ↔
        ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ Alive (drive κ B ω) z w s ∧ farState (drive κ B ω) z w s ∈ C) ∧
      ∀ t : ℝ≥0, τ = t → Alive (drive κ B ω) z w t ∧ farState (drive κ B ω) z w t ∈ C := fun ω => by
    by_cases h : ∃ t : ℝ, 0 ≤ t ∧ Alive (drive κ B ω) z w t ∧ farState (drive κ B ω) z w t ∈ C
    · obtain ⟨t, h1, h2, h3⟩ := h
      obtain ⟨s, h4, h5, h6, h7⟩ := exists_least_time (hW ω) hz hw hC h1 h2 h3
      obtain ⟨s', rfl⟩ : ∃ s' : ℝ≥0, (s' : ℝ) = s := ⟨s.toNNReal, Real.coe_toNNReal s h4⟩
      refine ⟨(s' : WithTop ℝ≥0), fun r => ?_, fun r hr => ?_⟩
      · rw [WithTop.coe_le_coe, ← NNReal.coe_le_coe]
        exact ⟨fun h8 => ⟨s', h4, h8, h5, h6⟩, fun ⟨u, h8, h9, h10, h11⟩ => (h7 u h8 h10 h11).trans h9⟩
      · rw [← WithTop.coe_injective hr]
        exact ⟨h5, h6⟩
    · refine ⟨⊤, fun t => ⟨fun h1 => absurd (top_le_iff.1 h1) WithTop.coe_ne_top, fun ⟨s, h1, _, h2⟩ => absurd ⟨s, h1, h2⟩ h⟩,
        fun t ht => absurd ht.symm WithTop.coe_ne_top⟩
  choose τ hτ hτ' using hex
  refine ⟨τ, fun t => ?_, hτ, hτ'⟩
  have e : {ω | τ ω ≤ t} =
      {ω | ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ Alive (drive κ B ω) z w s ∧ farState (drive κ B ω) z w s ∈ C} := by
    ext ω; exact hτ ω t
  rw [e]
  rcases C.eq_empty_or_nonempty with rfl | hCn
  · simp
  have e' : {ω | ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ Alive (drive κ B ω) z w s ∧ farState (drive κ B ω) z w s ∈ C} =
      ⋃ n : ℕ, ⋂ m : ℕ, ⋃ q : ℚ, {ω | 0 ≤ q ∧
        NearC (drive κ B ω) z w C (1 / ((n : ℝ) + 1)) (1 / ((m : ℝ) + 1)) (min (q : ℝ) t)} := by
    ext ω
    simp only [mem_iUnion, mem_iInter, mem_ofPred_eq]
    exact exists_mem_iff_rat (hW ω) hz hw hC hCn t.coe_nonneg
  rw [e']
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q => ?_
  by_cases hq : 0 ≤ q
  · set r : ℝ≥0 := min (q : ℝ).toNNReal t with hr
    have hrr : (r : ℝ) = min (q : ℝ) t := by
      rw [hr, NNReal.coe_min, Real.coe_toNNReal _ (by exact_mod_cast hq)]
    have hO : MeasurableSet {x : E2 | 1 / ((n : ℝ) + 1) ≤ x.1.1.im ∧ 1 / ((n : ℝ) + 1) ≤ x.2.1.im ∧
        infDist x C < 1 / ((m : ℝ) + 1)} := by
      have hi1 : Continuous fun x : E2 => x.1.1.im := Complex.continuous_im.comp (continuous_fst.comp continuous_fst)
      have hi2 : Continuous fun x : E2 => x.2.1.im := Complex.continuous_im.comp (continuous_fst.comp continuous_snd)
      have hc1 : IsClosed {x : E2 | 1 / ((n : ℝ) + 1) ≤ x.1.1.im} := isClosed_le continuous_const hi1
      have hc2 : IsClosed {x : E2 | 1 / ((n : ℝ) + 1) ≤ x.2.1.im} := isClosed_le continuous_const hi2
      have ho3 : IsOpen {x : E2 | infDist x C < 1 / ((m : ℝ) + 1)} := isOpen_lt (continuous_infDist_pt C) continuous_const
      have h5 := hc1.measurableSet.inter (hc2.measurableSet.inter ho3.measurableSet)
      exact h5
    have h1 := 𝓕.mono (min_le_right _ _ : r ≤ t) _ (measurableSet_state hS κ hz hw r hO)
    simpa only [hq, true_and, NearC, ← hrr, mem_ofPred_eq] using h1
  · simp [hq]

end MoT.N23
