import MoT.Num.N23_C4Time
import MoT.Num.N23_C4Ext
import MoT.Num.N23_C4Const

/-! # Stopping times that may be infinite

Three general steps for the cases of the decorrelation estimate. An event given by the state of two points at a stopping time belongs
to the past of this time (`measurableSet_state_stop`). The far bound holds from a stopping time on that may be infinite
(`far_dist_top`). The mean of `(R_z R_w)^{-(λ-η)}` at a stopping time is at most of the order of `1 + |z-w|^{-λ}` (`weight_top`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped NNReal ENNReal Topology

namespace MoT.N23

open QuantumZipper QuantumZipper.FrozenMart QuantumZipper.Thm18Asm

/-! ## The state at a stopping time -/

/-- A limit from the right of measurable functions at a measurable time is measurable. -/
theorem measurable_indicator_of_right {Ω : Type} [MeasurableSpace Ω] {Y : ℝ≥0 → Ω → E2} {t : ℝ≥0} (hY : ∀ r ≤ t, Measurable (Y r))
    {v : Ω → ℝ≥0} (hv : Measurable v) {S : Set Ω} (hS : MeasurableSet S) {Φ : Ω → E2} (h1 : ∀ ω ∈ S, v ω ≤ t)
    (h2 : ∀ ω ∈ S, Tendsto (fun r => Y r ω) (𝓝[≥] v ω) (𝓝 (Φ ω))) : Measurable (S.indicator Φ) := by
  set k : ℕ → Ω → ℕ := fun n ω => ⌊((n : ℝ≥0) + 1) * v ω⌋₊ with hk
  set r : ℕ → ℕ → ℝ≥0 := fun n j => min (((j : ℝ≥0) + 1) / ((n : ℝ≥0) + 1)) t with hr
  have hkm : ∀ n, Measurable (k n) := fun n => Nat.measurable_floor.comp (hv.const_mul _)
  have hG : ∀ n, Measurable fun ω => Y (r n (k n ω)) ω := fun n U hU => by
    have e : (fun ω => Y (r n (k n ω)) ω) ⁻¹' U = ⋃ j : ℕ, (k n ⁻¹' {j} ∩ Y (r n j) ⁻¹' U) := by
      ext ω
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨j, h3, h4⟩ => by rw [h3]; exact h4⟩
    rw [e]
    exact MeasurableSet.iUnion fun j => ((hkm n) (measurableSet_singleton j)).inter (hY _ (min_le_right _ _) hU)
  refine measurable_of_tendsto_metrizable (f := fun n => S.indicator fun ω => Y (r n (k n ω)) ω)
    (fun n => (hG n).indicator hS) (tendsto_pi_nhds.2 fun ω => ?_)
  by_cases hω : ω ∈ S
  · simp only [indicator_of_mem hω]
    refine (h2 ω hω).comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩)
    · have hb : ∀ n : ℕ, r n (k n ω) ≤ v ω + 1 / ((n : ℝ≥0) + 1) := fun n => by
        refine (min_le_left _ _).trans ?_
        have hn : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
        rw [div_le_iff₀ hn, add_mul, one_div, inv_mul_cancel₀ hn.ne', mul_comm (v ω)]
        gcongr
        exact Nat.floor_le zero_le
      have ha : ∀ n : ℕ, v ω ≤ r n (k n ω) := fun n => by
        have hn : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
        refine le_min ?_ (h1 ω hω)
        rw [le_div_iff₀ hn, mul_comm]
        exact (Nat.lt_floor_add_one _).le
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ ha hb
      have h3 : Tendsto (fun n : ℕ => 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h3.const_add (v ω)
    · have hn : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
      refine le_min ?_ (h1 ω hω)
      rw [le_div_iff₀ hn, mul_comm]
      exact (Nat.lt_floor_add_one _).le
  · simp only [indicator_of_notMem hω]
    exact tendsto_const_nhds

variable {κ : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- `min τ t` as a finite number. -/
def cutT (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ≥0 := (min (τ ω) (t : WithTop ℝ≥0)).untopD 0

theorem coe_cutT (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) : ((cutT τ t ω : ℝ≥0) : WithTop ℝ≥0) = min (τ ω) t := by
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (min_le_right (τ ω) _))
  rw [cutT, ← ha]; rfl

theorem cutT_eq {τ : Ω → WithTop ℝ≥0} {t : ℝ≥0} {ω : Ω} (h : τ ω ≤ t) : cutT τ t ω = (τ ω).untopD 0 := by
  rw [cutT, min_eq_left h]

theorem isStoppingTime_cutT {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (t : ℝ≥0) :
    IsStoppingTime 𝓕 fun ω => ((cutT τ t ω : ℝ≥0) : WithTop ℝ≥0) := by
  simpa only [coe_cutT] using hτ.min_const t

theorem measurableSpace_congr {τ τ' : Ω → WithTop ℝ≥0} (h : τ = τ') (hτ : IsStoppingTime 𝓕 τ) (hτ' : IsStoppingTime 𝓕 τ') :
    hτ.measurableSpace = hτ'.measurableSpace := by
  subst h; rfl

theorem measurableSet_cutT {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (t : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A) :
    MeasurableSet[(isStoppingTime_cutT hτ t).measurableSpace] (A ∩ {ω | τ ω ≤ t}) := by
  rw [measurableSpace_congr (funext fun ω => coe_cutT τ t ω) (isStoppingTime_cutT hτ t) (hτ.min_const t)]
  exact (hτ.measurableSet_inter_le_const_iff A t).1 (hA.inter (hτ.measurableSet_le' t))

theorem measurable_cutT {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (t : ℝ≥0) : Measurable[𝓕 t] (cutT τ t) := by
  refine measurable_of_Iic (mδ := 𝓕 t) fun s => ?_
  rcases le_total t s with h | h
  · have e : cutT τ t ⁻¹' Iic s = univ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      rw [← WithTop.coe_le_coe, coe_cutT]
      exact (min_le_right _ _).trans (WithTop.coe_le_coe.2 h)
    rw [e]; exact @MeasurableSet.univ _ (𝓕 t)
  · have e : cutT τ t ⁻¹' Iic s = {ω | min (τ ω) t ≤ s} := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
      rw [← WithTop.coe_le_coe, coe_cutT]
    rw [e]
    exact 𝓕.mono h _ (hτ.min_const t s)

/-- **An event given by the state at a stopping time belongs to its past.** Where the stopping time is finite, neither point is
swallowed then. -/
theorem measurableSet_state_stop (hS : LWFar.SMSetup P B 𝓕) (κ : ℝ) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hal : ∀ ω, ∀ t : ℝ≥0, τ ω = t → Alive (drive κ B ω) z w t) {O : Set E2}
    (hO : MeasurableSet O) : MeasurableSet[hτ.measurableSpace]
      {ω | τ ω ≠ ⊤ ∧ farState (drive κ B ω) z w ((τ ω).untopD 0).toReal ∈ O} := by
  set s : Set Ω := {ω | τ ω ≠ ⊤ ∧ farState (drive κ B ω) z w ((τ ω).untopD 0).toReal ∈ O} with hs
  have key : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] (s ∩ {ω | τ ω ≤ t}) := by
    intro t
    choose hY0 Y hYm hY using fun r : ℝ≥0 => state1_adapted hS κ hz r
    choose hY0' Y' hYm' hY' using fun r : ℝ≥0 => state1_adapted hS κ hw r
    set S : Set Ω := {ω | τ ω ≤ t} with hSdef
    have hSm : MeasurableSet[𝓕 t] S := hτ t
    set Φ : Ω → E2 := fun ω => farState (drive κ B ω) z w ((τ ω).untopD 0).toReal with hΦ
    have h2 : ∀ ω ∈ S, Tendsto (fun r => (Y r ω, Y' r ω)) (𝓝[≥] cutT τ t ω) (𝓝 (Φ ω)) := fun ω hω => by
      have hv : cutT τ t ω = (τ ω).untopD 0 := cutT_eq hω
      have hv2 : τ ω = ((cutT τ t ω : ℝ≥0) : WithTop ℝ≥0) := by rw [coe_cutT, min_eq_left hω]
      have h3 := hal ω _ hv2
      obtain ⟨T', hT', h4, h5⟩ := state_continuousOn (continuous_drive_path hS.cont ω) hz hw (cutT τ t ω).coe_nonneg h3
      have h6 : Tendsto (fun r : ℝ≥0 => (r : ℝ)) (𝓝[≥] cutT τ t ω) (𝓝[Icc 0 T'] (cutT τ t ω : ℝ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(NNReal.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [nhdsWithin_le_nhds ((NNReal.continuous_coe.tendsto (cutT τ t ω)).eventually_lt_const hT')] with r hr
        exact ⟨r.coe_nonneg, hr.le⟩
      have h7 := (h5 _ ⟨(cutT τ t ω).coe_nonneg, hT'.le⟩).tendsto.comp h6
      rw [hΦ]
      simp only
      rw [← hv]
      refine h7.congr' ?_
      filter_upwards [nhdsWithin_le_nhds ((NNReal.continuous_coe.tendsto (cutT τ t ω)).eventually_lt_const hT')] with r hr
      have h8 := h4 r hr r.coe_nonneg
      simp only [Function.comp_apply, farState]
      rw [hY r ω h8.1, hY' r ω h8.2]
    have h3 : Measurable[𝓕 t] (S.indicator Φ) :=
      @measurable_indicator_of_right Ω (𝓕 t) (fun r ω => (Y r ω, Y' r ω)) t
        (fun r hr => ((hYm r).prodMk (hYm' r)).mono (𝓕.mono hr) le_rfl)
        (cutT τ t) (measurable_cutT hτ t) S hSm Φ
        (fun ω _ => WithTop.coe_le_coe.1 (by rw [coe_cutT]; exact min_le_right _ _)) h2
    have e : s ∩ S = S ∩ S.indicator Φ ⁻¹' O := by
      ext ω
      constructor
      · rintro ⟨h4, h5⟩
        refine ⟨h5, ?_⟩
        rw [mem_preimage, indicator_of_mem h5]; exact h4.2
      · rintro ⟨h4, h5⟩
        rw [mem_preimage, indicator_of_mem h4] at h5
        exact ⟨⟨ne_top_of_le_ne_top WithTop.coe_ne_top h4, h5⟩, h4⟩
    rw [e]
    exact hSm.inter (h3 hO)
  refine (hτ.measurableSet s).2 ⟨?_, key⟩
  have e : s = ⋃ n : ℕ, (s ∩ {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}) := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun h => ?_, fun ⟨_, h, _⟩ => h⟩
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 h.1
    obtain ⟨n, hn⟩ := exists_nat_ge a
    exact ⟨n, h, by rw [← ha]; exact WithTop.coe_le_coe.2 hn⟩
  rw [e]
  exact MeasurableSet.iUnion fun n => (le_iSup (fun t => (𝓕 t : MeasurableSpace Ω)) (n : ℝ≥0)) _ (key n)

/-! ## The two bounds -/

theorem iUnion_le_nat (τ : Ω → WithTop ℝ≥0) (A : Set Ω) :
    A ∩ {ω | τ ω ≠ ⊤} = ⋃ n : ℕ, (A ∩ {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}) := by
  ext ω
  simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
  refine ⟨fun h => ?_, fun ⟨_, h, h2⟩ => ⟨h, ne_top_of_le_ne_top WithTop.coe_ne_top h2⟩⟩
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 h.2
  obtain ⟨n, hn⟩ := exists_nat_ge a
  exact ⟨n, h.1, by rw [← ha]; exact WithTop.coe_le_coe.2 hn⟩

theorem monotone_le_nat (τ : Ω → WithTop ℝ≥0) (A : Set Ω) :
    Monotone fun n : ℕ => A ∩ {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := fun n m hnm =>
  inter_subset_inter_right _ fun ω (h : τ ω ≤ _) => h.trans (WithTop.coe_le_coe.2 (by exact_mod_cast hnm))

/-- **The far bound from a stopping time on that may be infinite.** -/
theorem far_dist_top {κ η : ℝ} (h : FarRange κ η) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ), Thm18Asm.LWFar.SMSetup P B 𝓕 →
    ∀ (D : Set ℂ) (f : ℂ → ℂ), IsOpen D → DifferentiableOn ℂ f D → BijOn f D {u | 0 < u.im} → ∀ z ∈ D, ∀ w ∈ D, z ≠ w →
    ∀ (ρ : Ω → WithTop ℝ≥0) (hρ : IsStoppingTime 𝓕 ρ) (A : Set Ω), MeasurableSet[hρ.measurableSpace] A →
    ∀ e e' : ℝ, 0 < e → 0 < e' →
      P (A ∩ {ω | ρ ω ≠ ⊤} ∩ {ω | Hits D f (drive κ B ω) z e ∧ Hits D f (drive κ B ω) w e'}) ≤
        ∫⁻ ω in A ∩ {ω | ρ ω ≠ ⊤}, ENNReal.ofReal (C * farBound κ η (slitRad f (drive κ B ω) z ((ρ ω).untopD 0).toReal)
          (slitRad f (drive κ B ω) w ((ρ ω).untopD 0).toReal) e e' ‖z - w‖) ∂P := by
  obtain ⟨C, hC, hfar⟩ := far_dist h
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ P _ B 𝓕 hS D f hD hf hfb z hz w hw hzw ρ hρ A hA e e' he he'
  have hAm : MeasurableSet A := hρ.measurableSpace_le _ hA
  have hρm : ∀ n : ℕ, MeasurableSet {ω | ρ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := fun n => 𝓕.le _ _ (hρ n)
  rw [iUnion_le_nat ρ A, iUnion_inter]
  have hmono : Monotone fun n : ℕ => A ∩ {ω | ρ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} ∩
      {ω | Hits D f (drive κ B ω) z e ∧ Hits D f (drive κ B ω) w e'} := fun n m hnm =>
    inter_subset_inter_left _ (monotone_le_nat ρ A hnm)
  rw [hmono.measure_iUnion]
  refine iSup_le fun n => ?_
  refine (hfar P B 𝓕 hS D f hD hf hfb z hz w hw hzw (cutT ρ n) (isStoppingTime_cutT hρ n) _ (measurableSet_cutT hρ n hA)
    e e' he he').trans ?_
  calc _ = ∫⁻ ω in A ∩ {ω | ρ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}, ENNReal.ofReal (C * farBound κ η
          (slitRad f (drive κ B ω) z ((ρ ω).untopD 0).toReal) (slitRad f (drive κ B ω) w ((ρ ω).untopD 0).toReal) e e' ‖z - w‖) ∂P :=
        setLIntegral_congr_fun (hAm.inter (hρm n)) fun ω hω => by
          simp only [cutT_eq (τ := ρ) (t := (n : ℝ≥0)) (ω := ω) hω.2]
    _ ≤ _ := lintegral_mono_set (subset_iUnion (fun n : ℕ => A ∩ {ω | ρ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}) n)

/-- Almost surely a given point is never swallowed. -/
theorem ae_alive (hS : LWFar.SMSetup P B 𝓕) [IsProbabilityMeasure P] (h0 : 0 < κ) (h4 : κ < 4) {z w : ℂ} (hz : 0 < z.im)
    (hw : 0 < w.im) : ∀ᵐ ω ∂P, ∀ t : ℝ, Alive (drive κ B ω) z w t := by
  have hae : ∀ u : ℂ, 0 < u.im → ∀ᵐ ω ∂P, ∀ t : ℝ, u ∉ fwdHull (drive κ B ω) t := by
    intro u hu
    have : ∀ n : ℕ, ∀ᵐ ω ∂P, u ∉ fwdHull (drive κ B ω) n := fun n => by
      have := NonSwallow.prob_mem_fwdHull_eq_zero hS.brownian.toIsPreBrownianReal hS.meas hS.cont h0 h4.le hu n
      rw [ae_iff]; simpa using this
    filter_upwards [ae_all_iff.2 this] with ω hω t ht
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact hω n (fwdHull_mono.1 hn ht)
  filter_upwards [hae z hz, hae w hw] with ω h1 h2 t
  exact ⟨h1 t, h2 t⟩

/-- The mean of the weight at a stopping time that may be infinite, in the upper half-plane. -/
theorem weight_top_half {κ η : ℝ} (h : FarRange κ η) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hS : LWFar.SMSetup P B 𝓕) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (hzw : z ≠ w) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, ENNReal.ofReal (Real.exp (-(1 - κ / 8 - η) *
        (FwdClock.fwdLogCR (drive κ B ω) ((τ ω).untopD 0).toReal z + FwdClock.fwdLogCR (drive κ B ω) ((τ ω).untopD 0).toReal w))) ∂P ≤
      ENNReal.ofReal (farF κ η ((z, Real.log z.im), (w, Real.log w.im))) := by
  have hτm : ∀ n : ℕ, MeasurableSet {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := fun n => 𝓕.le _ _ (hτ n)
  have e := iUnion_le_nat τ univ
  simp only [univ_inter] at e
  have hm := monotone_le_nat τ univ
  simp only [univ_inter] at hm
  rw [e, setLIntegral_iUnion_of_directed _ hm.directed_le]
  refine iSup_le fun n => ?_
  refine le_trans ?_ (farF_le h hS hz hw hzw (isStoppingTime_cutT hτ n))
  refine le_trans ?_ (setLIntegral_le_lintegral {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} _)
  refine setLIntegral_mono_ae' (hτm n) ?_
  filter_upwards [ae_alive hS h.1 h.2.1 hz hw] with ω hal hω
  refine ENNReal.ofReal_le_ofReal ?_
  rw [cutT_eq (τ := τ) (t := (n : ℝ≥0)) (ω := ω) hω]
  set t : ℝ≥0 := (τ ω).untopD 0
  have hU : Continuous (drive κ B ω) := continuous_drive_path hS.cont ω
  exact le_mul_of_one_le_right (Real.exp_pos _).le
    (one_le_farH h (FwdHolo.mapsTo_fwdMap hU t.coe_nonneg ⟨hz, (hal t).1⟩) (FwdHolo.mapsTo_fwdMap hU t.coe_nonneg ⟨hw, (hal t).2⟩))

/-- The far bound at the start, where both radii are at least `1/2`. -/
theorem farBound_start {κ η : ℝ} (hη : FarRange κ η) (hη2 : 2 * η ≤ 1 - κ / 8) {L L' e e' d : ℝ} (hL : 1 / 2 ≤ L) (hL' : 1 / 2 ≤ L')
    (he : 0 < e) (he' : 0 < e') (hd0 : 0 < d) :
    farBound κ η L L' e e' d ≤ 8 * ((e * e') ^ (1 - κ / 8 - η) * (1 + d ^ (-(1 - κ / 8)))) := by
  set l := 1 - κ / 8 with hl
  set μ := 1 - κ / 8 - η with hμ
  have hη0 : 0 < η := hη.2.2.1
  have hκ0 : 0 < κ := hη.1
  have hl1 : l ≤ 1 := by rw [hl]; linarith
  have hμ0 : 0 ≤ μ := by linarith
  have hμ1 : μ ≤ 1 := by linarith
  have hlμ : l ≤ 2 * μ := by linarith
  have key : ∀ a b : ℝ, 1 / 2 ≤ a → a ≤ b →
      (e * e' / (a * b)) ^ μ * (1 + (a / d) ^ l) ≤ 8 * ((e * e') ^ μ * (1 + d ^ (-l))) := by
    intro a b ha hab
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    have h1 : (e * e' / (a * b)) ^ μ ≤ (e * e') ^ μ / (a ^ μ * a ^ μ) := by
      rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow ha0.le hb0.le]
      gcongr
    have h2 : (a / d) ^ l = a ^ l * d ^ (-l) := by
      rw [Real.div_rpow ha0.le hd0.le, Real.rpow_neg hd0.le, div_eq_mul_inv]
    have h3 : (1 / 4 : ℝ) ≤ a ^ μ * a ^ μ := by
      have : (1 / 2 : ℝ) ≤ a ^ μ := by
        calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 2 : ℝ) ^ μ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hμ1
          _ ≤ a ^ μ := Real.rpow_le_rpow (by norm_num) ha hμ0
      nlinarith
    have h4 : a ^ l ≤ 2 * (a ^ μ * a ^ μ) := by
      have e1 : a ^ l = a ^ (μ + μ) * a ^ (l - 2 * μ) := by
        rw [← Real.rpow_add ha0]; congr 1; ring
      have e2 : a ^ (l - 2 * μ) ≤ 2 := by
        calc a ^ (l - 2 * μ) ≤ (1 / 2 : ℝ) ^ (l - 2 * μ) := Real.rpow_le_rpow_of_nonpos (by norm_num) ha (by linarith)
          _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
          _ = 2 := by rw [Real.rpow_neg_one]; norm_num
      have e3 : 0 ≤ a ^ μ * a ^ μ := by positivity
      rw [e1, Real.rpow_add ha0]
      exact (mul_le_mul_of_nonneg_left e2 e3).trans_eq (mul_comm _ _)
    set m := a ^ μ * a ^ μ with hm
    have hm0 : 0 < m := by positivity
    have h5 : 1 + (a / d) ^ l ≤ m * (4 + 2 * d ^ (-l)) := by
      rw [h2]
      have h6 := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hd0.le (-l))
      nlinarith
    calc (e * e' / (a * b)) ^ μ * (1 + (a / d) ^ l) ≤ (e * e') ^ μ / m * (m * (4 + 2 * d ^ (-l))) :=
          mul_le_mul h1 h5 (by positivity) (by positivity)
      _ = (e * e') ^ μ * (4 + 2 * d ^ (-l)) := by field_simp
      _ ≤ 8 * ((e * e') ^ μ * (1 + d ^ (-l))) := by
          have h7 : 0 ≤ (e * e') ^ μ := by positivity
          have h8 : 0 ≤ (e * e') ^ μ * d ^ (-l) := by positivity
          nlinarith
  unfold farBound
  rw [← hl, ← hμ]
  rcases le_total L L' with hLL | hLL
  · rw [min_eq_left hLL]
    exact key L L' hL hLL
  · rw [min_eq_right hLL, mul_comm L L']
    exact key L' L hL' hLL

/-- **The mean of the weight at a stopping time**, in a domain that contains the unit discs about both points. -/
theorem weight_top {κ η : ℝ} (hη : FarRange κ η) (hη2 : 2 * η ≤ 1 - κ / 8) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hS : LWFar.SMSetup P B 𝓕) {D : Set ℂ} {f : ℂ → ℂ}
    {z w : ℂ} (h : TwoPoints D f z w) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, ENNReal.ofReal ((slitRad f (drive κ B ω) z ((τ ω).untopD 0).toReal *
        slitRad f (drive κ B ω) w ((τ ω).untopD 0).toReal) ^ (-(1 - κ / 8 - η))) ∂P ≤
      ENNReal.ofReal (8 * farC κ η * (1 + ‖z - w‖ ^ (-(1 - κ / 8)))) := by
  have hzD : z ∈ D := h.left (mem_ball_self one_pos)
  have hwD : w ∈ D := h.right (mem_ball_self one_pos)
  have hfz : 0 < (f z).im := h.bij.mapsTo hzD
  have hfw : 0 < (f w).im := h.bij.mapsTo hwD
  have hne : f z ≠ f w := fun e1 => h.ne (h.bij.injOn hzD hwD e1)
  have hd : ∀ u ∈ D, 0 < ‖deriv f u‖ := fun u hu =>
    norm_pos_iff.2 (CA.Koebe.deriv_ne_zero_of_injOn h.isOpen h.holo h.bij.injOn hu)
  have hN := hd z hzD
  have hN' := hd w hwD
  set N := ‖deriv f z‖ with hNdef
  set N' := ‖deriv f w‖ with hNdef'
  have hd0 : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 h.ne)
  set μ := 1 - κ / 8 - η with hμ
  have hμ0 : 0 < μ := by have := hη.2.2.2.1; linarith
  have hL : 1 / 2 ≤ (f z).im / N := half_le_slitRad_zero h.holo h.bij h.left
  have hL' : 1 / 2 ≤ (f w).im / N' := half_le_slitRad_zero h.holo h.bij h.right
  -- the lower bounds of `ρ` at the start, read off from one path
  obtain ⟨ω₀, hω₀⟩ := (ae_alive hS hη.1 hη.2.1 hfz hfw).exists
  have hU : Continuous (drive κ B ω₀) := continuous_drive_path hS.cont ω₀
  have hU0 : drive κ B ω₀ 0 = 0 := by simp [drive, hS.zero ω₀]
  have hf0 : ∀ u : ℂ, 0 < u.im → fwdMap (drive κ B ω₀) 0 u = u := fun u hu => by
    have hu' : u ≠ (drive κ B ω₀ 0 : ℂ) := fun e => by rw [e, Complex.ofReal_im] at hu; exact lt_irrefl _ hu
    rw [B5.fwdMap_zero_time _ hu', hU0]; simp
  have r1 := pairRho_flow_ge h.isOpen h.holo h.bij hU hU0 le_rfl hzD hwD (hω₀ 0).1 (hω₀ 0).2
  have r2 := pairRho_flow_ge h.isOpen h.holo h.bij hU hU0 le_rfl hwD hzD (hω₀ 0).2 (hω₀ 0).1
  rw [slitRad_zero f hU0 hfz, hf0 _ hfz, hf0 _ hfw] at r1
  rw [slitRad_zero f hU0 hfw, hf0 _ hfz, hf0 _ hfw, pairRho_comm, norm_sub_rev] at r2
  have key := far_arith hη hfz hfw hne (L := (f z).im / N) (L' := (f w).im / N') (by positivity) (by positivity) hN hN' hd0
    one_pos one_pos r1 r2
  rw [div_mul_cancel₀ _ hN.ne', div_mul_cancel₀ _ hN'.ne'] at key
  have hstart := farBound_start hη hη2 hL hL' one_pos one_pos hd0
  rw [mul_one, Real.one_rpow, one_mul] at hstart
  -- the weight in terms of `fwdLogCR`
  have hw1 : ∀ ω : Ω, ∀ t : ℝ, (slitRad f (drive κ B ω) z t * slitRad f (drive κ B ω) w t) ^ (-μ) =
      (N * N') ^ μ * Real.exp (-μ * (FwdClock.fwdLogCR (drive κ B ω) t (f z) + FwdClock.fwdLogCR (drive κ B ω) t (f w))) :=
      fun ω t => by
    rw [slitRad, slitRad, ← hNdef, ← hNdef', div_mul_div_comm, ← Real.exp_add, Real.div_rpow (Real.exp_pos _).le (by positivity),
      ← Real.exp_mul, Real.rpow_neg (by positivity) μ, div_inv_eq_mul, mul_comm]
    congr 2; ring
  simp only [hw1]
  calc _ = ENNReal.ofReal ((N * N') ^ μ) * ∫⁻ ω in {ω | τ ω ≠ ⊤}, ENNReal.ofReal (Real.exp (-μ *
          (FwdClock.fwdLogCR (drive κ B ω) ((τ ω).untopD 0).toReal (f z) +
            FwdClock.fwdLogCR (drive κ B ω) ((τ ω).untopD 0).toReal (f w)))) ∂P := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ω => ?_
        rw [ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal ((N * N') ^ μ) * ENNReal.ofReal (farF κ η ((f z, Real.log (f z).im), (f w, Real.log (f w).im))) :=
        mul_le_mul_right (weight_top_half hη hS hfz hfw hne hτ) _
    _ = ENNReal.ofReal ((N * N') ^ μ * farF κ η ((f z, Real.log (f z).im), (f w, Real.log (f w).im))) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hF : 0 ≤ farF κ η ((f z, Real.log (f z).im), (f w, Real.log (f w).im)) :=
          mul_nonneg (Real.exp_pos _).le (zero_le_one.trans (one_le_farH hη hfz hfw))
        have h1 : (N * N') ^ μ ≤ (96 * 1 * N * (96 * 1 * N')) ^ μ :=
          Real.rpow_le_rpow (by positivity) (by nlinarith [mul_pos hN hN']) hμ0.le
        calc _ ≤ (96 * 1 * N * (96 * 1 * N')) ^ μ * farF κ η ((f z, Real.log (f z).im), (f w, Real.log (f w).im)) :=
              mul_le_mul_of_nonneg_right h1 hF
          _ ≤ farC κ η * farBound κ η ((f z).im / N) ((f w).im / N') 1 1 ‖z - w‖ := key
          _ ≤ farC κ η * (8 * (1 + ‖z - w‖ ^ (-(1 - κ / 8)))) := mul_le_mul_of_nonneg_left hstart (farC_pos hη).le
          _ = _ := by ring

end MoT.N23
