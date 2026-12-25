import MoT.Num.N30_FarPoint
import MoT.S04B2
import InteractingSLE.Spec.Exist.StagedLaw2Flow

/-!
# The chord comes near a point: the bound for the whole chord

`all_time`: Beffara's one-point bound, which is proved in the library, for the chord of the driver `√K w`. `drv_tail`: the maximum of the driver before time one has a
Gaussian tail.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint InteractingSLE
open scoped NNReal ENNReal Real

namespace MoT.N30

open MoT.S29N0 MoT.S04B2

variable {K : ℝ}

/-- The law of the driver of the chord. -/
abbrev PK (K : ℝ) : Measure HalfPath := Lev.driftLaw K 0 0

theorem PK_eq (K : ℝ) : PK K = Lev.wiener.map (scl K) := by
  unfold PK
  rw [S04L1.driftLaw_eq]
  congr 1
  funext w
  ext t
  show 0 + √K * w t + 0 * t = √K * w t
  ring

instance : IsProbabilityMeasure (PK K) := by
  rw [PK_eq]; exact (Measure.isProbabilityMeasure_map_iff (measurable_scl K).aemeasurable).2 inferInstance

theorem ae_Dr (hK : 4 < K) : ∀ᵐ w ∂PK K, w ∈ Dr := by
  rw [PK_eq]; exact (ae_map_iff (measurable_scl K).aemeasurable measurableSet_Dr).2 (chord_law hK).1

theorem eta_continuous (w : HalfPath) : Continuous (ofW w).η := Lib.StageLaw.continuous_creg _

/-- The set of `(z, w)` with the trace of `w` near `z` is Borel. -/
theorem meas_near (r : ℝ) : MeasurableSet {q : ℂ × HalfPath | ∃ s : ℝ≥0, dist q.1 ((ofW q.2).η s) < r} := by
  have e : {q : ℂ × HalfPath | ∃ s : ℝ≥0, dist q.1 ((ofW q.2).η s) < r} =
      ⋃ n, {q : ℂ × HalfPath | dist q.1 ((ofW q.2).η (TopologicalSpace.denseSeq ℝ≥0 n)) < r} := by
    ext q
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨s, hs⟩
      have ho : IsOpen {s : ℝ≥0 | dist q.1 ((ofW q.2).η s) < r} := isOpen_lt (continuous_const.dist (eta_continuous q.2)) continuous_const
      obtain ⟨_, h1, n, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty _ ho ⟨s, hs⟩
      exact ⟨n, h1⟩
    · rintro ⟨n, hn⟩; exact ⟨_, hn⟩
  rw [e]
  refine MeasurableSet.iUnion fun n => measurableSet_lt (measurable_fst.dist ?_) measurable_const
  exact ((measurable_pi_apply _).comp measurable_ofW_eta).comp measurable_snd

theorem trace_eta {w : HalfPath} (hw : w ∈ Dr) (t : ℝ≥0) : QuantumZipper.trace (drv (ofW w)) t = (ofW w).η t := by
  have h := drives_crv hw
  have h1 := (trc h).tendsto_fwdMapInv_mul_I (drv_cont h) (drv_zero h) t.coe_nonneg
  rw [Real.toNNReal_coe] at h1
  exact h1.limUnder_eq

/-- The bound for the whole chord. -/
theorem all_time (h4 : 4 < K) (h8 : K < 8) : ∃ C c₁ : ℝ, 0 ≤ C ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ z : ℂ, 0 < z.im → ∀ r, 0 < r → r ≤ c₁ * z.im →
    PK K {w | ∃ s : ℝ≥0, dist z ((ofW w).η s) < r} ≤ ENNReal.ofReal (C * (r / z.im) ^ (1 - K / 8) * (z.im / ‖z‖) ^ (8 / K - 1)) := by
  obtain ⟨C, c₁, hC, hc, hc1, H⟩ := Lib.ExtBeffara.prob_infDist_small (show 0 < K by linarith) h8
  refine ⟨C, c₁, hC, hc, hc1, fun z hz r hr hrz => ?_⟩
  have hm : MeasurableSet {w : HalfPath | ∃ s : ℝ≥0, dist z ((ofW w).η s) < r} := (measurable_const.prodMk measurable_id) (meas_near r)
  rw [PK_eq, Measure.map_apply (measurable_scl K) hm]
  refine le_trans (measure_mono_ae ?_) (H Lev.wiener (fun t w => w t) S04L2.isBrownianReal_wienerP z hz r hr hrz)
  filter_upwards [(chord_law h4).1] with w hw
  rintro ⟨s, hs⟩
  refine lt_of_le_of_lt (Metric.infDist_le_dist_of_mem ⟨(s : ℝ), s.coe_nonneg, ?_⟩) hs
  exact trace_eta hw s

/-- The driver is large before time one. -/
theorem drv_tail (hK : 0 < K) {A : ℝ} (hA : 0 < A) : PK K {w | ∃ s : ℝ≥0, s ≤ 1 ∧ A < |w s|} ≤ ENNReal.ofReal (2 * Real.exp (-(A ^ 2) / (2 * K))) := by
  set g : ℕ → ℕ → ℝ≥0 := fun n k => (min k (2 ^ n) : ℕ) / 2 ^ n with hg
  have h1 : {w : HalfPath | ∃ s : ℝ≥0, s ≤ 1 ∧ A < |w s|} = ⋃ n, {w | ∃ k ≤ 2 ^ n, A < |w (g n k)|} := by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨s, hs, hw⟩
      have ht : Tendsto (fun n : ℕ => ((⌊(s : ℝ) * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n)) atTop (𝓝 s) := by
        refine NNReal.tendsto_coe.1 ?_
        push_cast
        exact (tendsto_nat_floor_mul_div_atTop s.coe_nonneg).comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
      have h2 : ∀ᶠ n : ℕ in atTop, A < |w ((⌊(s : ℝ) * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n)| :=
        ((w.continuous.abs.tendsto s).comp ht).eventually_const_lt hw
      obtain ⟨n, hn⟩ := h2.exists
      have h3 : ⌊(s : ℝ) * 2 ^ n⌋₊ ≤ 2 ^ n := by
        refine Nat.floor_le_of_le ?_
        push_cast
        exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hs)
      refine ⟨n, _, h3, ?_⟩
      simpa only [hg, min_eq_left h3] using hn
    · rintro ⟨n, k, hk, hw⟩
      refine ⟨g n k, ?_, hw⟩
      simp only [hg, min_eq_left hk]
      rw [div_le_one (by positivity)]
      exact_mod_cast hk
  have mono : Monotone fun n => {w : HalfPath | ∃ k ≤ 2 ^ n, A < |w (g n k)|} := monotone_nat_of_le_succ fun n w => by
    rintro ⟨k, hk, hw⟩
    have h2 : 2 * k ≤ 2 ^ (n + 1) := by rw [pow_succ]; omega
    refine ⟨2 * k, h2, ?_⟩
    have e : g (n + 1) (2 * k) = g n k := by
      simp only [hg, min_eq_left hk, min_eq_left h2]
      push_cast
      rw [pow_succ, mul_comm (2 : ℝ≥0) k, mul_div_mul_right _ _ two_ne_zero]
    rwa [e]
  rw [h1, mono.measure_iUnion]
  refine iSup_le fun n => ?_
  have hev : ∀ s : ℝ≥0, Measurable fun w : HalfPath => w s := fun s => ContinuousMap.measurable_eval s
  have hm : MeasurableSet {w : HalfPath | ∃ k ≤ 2 ^ n, A < |w (g n k)|} := by
    have e : {w : HalfPath | ∃ k ≤ 2 ^ n, A < |w (g n k)|} = ⋃ k ∈ Finset.range (2 ^ n + 1), {w | A < |w (g n k)|} := by
      ext w; simp
    rw [e]
    exact Finset.measurableSet_biUnion _ fun k _ => measurableSet_lt measurable_const (hev _).norm
  rw [PK_eq, Measure.map_apply (measurable_scl K) hm]
  have hs : 0 < √K := Real.sqrt_pos.2 hK
  have hmono : Monotone (g n) := fun k l hkl => by
    simp only [hg]
    gcongr
  have key := QuantumZipper.BMOsc.tail_abs (P := Lev.wiener) (B := fun t (w : HalfPath) => w t) S04L1.isPreBrownianReal_wiener hev (t := 0) hmono zero_le
    (2 ^ n) (a := A / √K) (s := 1) (div_pos hA hs) one_pos (by simp [hg])
  refine le_trans (measure_mono_ae ?_) (key.trans_eq ?_)
  · filter_upwards [S04L1.ae_wiener_zero] with w hw
    rintro ⟨k, hk, h2⟩
    refine ⟨k, hk, ?_⟩
    have h3 : A < |√K * w (g n k)| := h2
    rw [abs_mul, abs_of_pos hs] at h3
    show A / √K < |w (g n k) - w 0|
    rw [hw, sub_zero, div_lt_iff₀ hs]; linarith
  · congr 3
    rw [div_pow, Real.sq_sqrt hK.le]; field_simp

end MoT.N30
