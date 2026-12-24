import QuantumZipper.Proofs.Probability.Williams.MarkovHit
import QuantumZipper.Proofs.Probability.CameronMartin
import QuantumZipper.Proofs.Probability.BMLLN
import MoT.LevDriftDef

/-!
# 22.G5, tools on the Wiener space

The coordinate process is a Brownian motion, the Cameron–Martin formula for a drift up to a fixed time, measurability of the
first zero of a path, and the strong Markov property at the first hit of a level, for paths in `C(ℝ≥0, ℝ)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open MoT.Lev
open scoped NNReal ENNReal

namespace MoT.Pf.S22_G5a

abbrev HalfPath := C(ℝ≥0, ℝ)

/-! ## The coordinate process -/

/-- The values at countably many dense times. -/
def coords (x : HalfPath) : ℕ → ℝ := fun k => x (denseSeq ℝ≥0 k)

theorem measurable_coords : Measurable coords :=
  measurable_pi_iff.2 fun _ => ContinuousMap.measurable_eval _

theorem coords_emb : MeasurableEmbedding coords := by
  refine measurable_coords.measurableEmbedding fun x y h => DFunLike.coe_injective ?_
  refine Continuous.ext_on (denseRange_denseSeq ℝ≥0) x.continuous y.continuous ?_
  rintro _ ⟨k, rfl⟩
  exact congrFun h k

theorem isProbabilityMeasure_stdP : IsProbabilityMeasure LQGDimension.ExistAsm.stdP :=
  isBrownianReal_stdBM.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure

theorem coe_toC_path {ω : ℕ → ℝ} (h : Continuous fun t => stdBM t ω) (t : ℝ≥0) :
    toC (path stdBM ω) t = stdBM t ω := by
  have h' : Continuous (path stdBM ω) := h
  simp only [toC, dif_pos h', ContinuousMap.coe_mk]
  rfl

theorem aemeasurable_wienerMap :
    AEMeasurable (fun ω => toC (path stdBM ω)) LQGDimension.ExistAsm.stdP := by
  have hB := isBrownianReal_stdBM
  rw [← coords_emb.aemeasurable_comp_iff]
  have h1 : AEMeasurable (fun (ω : ℕ → ℝ) (k : ℕ) => stdBM (denseSeq ℝ≥0 k) ω)
      LQGDimension.ExistAsm.stdP :=
    aemeasurable_pi_iff.2 fun k => hB.toIsPreBrownianReal.aemeasurable (denseSeq ℝ≥0 k)
  refine h1.congr ?_
  filter_upwards [hB.cont] with ω h
  funext k
  exact (coe_toC_path h _).symm

instance : IsProbabilityMeasure wiener := by
  have := isProbabilityMeasure_stdP
  exact (Measure.isProbabilityMeasure_map_iff aemeasurable_wienerMap).2 this

theorem brownian : IsBrownianReal (fun t (w : HalfPath) => w t) wiener := by
  have hB := isBrownianReal_stdBM
  refine ⟨⟨fun I => ?_⟩, ae_of_all _ fun w => w.continuous⟩
  have hm : Measurable fun w : HalfPath => I.restrict fun t => w t :=
    measurable_pi_iff.2 fun _ => ContinuousMap.measurable_eval _
  refine ⟨hm.aemeasurable, ?_⟩
  rw [wiener, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable aemeasurable_wienerMap,
    ← (hB.toIsPreBrownianReal.hasLaw I).map_eq]
  refine Measure.map_congr ?_
  filter_upwards [hB.cont] with ω h
  funext t
  exact coe_toC_path h _

theorem ae_zero : ∀ᵐ w ∂wiener, w 0 = 0 := brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero

theorem ae_lln : ∀ᵐ w ∂wiener, Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ * w t) atTop (𝓝 0) :=
  QuantumZipper.BMLLN.ae_tendsto_div_atTop (B := fun t (w : HalfPath) => w t) brownian

/-! ## A drift up to a fixed time -/

/-- `w_t + a min(t, z)`. -/
def shift (a : ℝ) (z : ℝ≥0) (w : HalfPath) : HalfPath :=
  ⟨fun t => w t + a * (min t z : ℝ≥0), by fun_prop⟩

theorem measurable_shift (a : ℝ) (z : ℝ≥0) : Measurable (shift a z) :=
  ContinuousMap.measurable_iff_eval.2 fun t => (ContinuousMap.measurable_eval t).add_const _

/-- **Cameron–Martin** for the drift `a` up to time `z`. -/
theorem cm (a : ℝ) (z : ℝ≥0) :
    wiener.withDensity (fun w => ENNReal.ofReal (Real.exp (a * w z - a ^ 2 * z / 2))) =
      wiener.map (shift a z) := by
  have hp := brownian.toIsPreBrownianReal
  set X : ℝ≥0 → HalfPath → ℝ := fun t w => w t with hX
  have hXm (t : ℝ≥0) : Measurable (X t) := ContinuousMap.measurable_eval t
  have hcm := QuantumZipper.CameronMartin.map_tiltMeasure_path hp.isGaussianProcess hXm
    hp.integral_eval (Finsupp.single z a)
  have hcs : ∀ t, QuantumZipper.CameronMartin.covShift X wiener (Finsupp.single z a) t =
      a * (min t z : ℝ≥0) := fun t => by
    unfold QuantumZipper.CameronMartin.covShift QuantumZipper.CameronMartin.covK
    by_cases ha : a = 0
    · simp [ha]
    · rw [Finsupp.support_single _ ha, Finset.sum_singleton, Finsupp.single_eq_same,
        hp.covariance_eval]
  have hcn : QuantumZipper.CameronMartin.covNorm X wiener (Finsupp.single z a) = a ^ 2 * z := by
    unfold QuantumZipper.CameronMartin.covNorm
    by_cases ha : a = 0
    · simp [ha]
    · rw [Finsupp.support_single _ ha, Finset.sum_singleton, Finsupp.single_eq_same, hcs, min_self]
      ring
  have hden : (fun w => ENNReal.ofReal (Real.exp (a * w z - a ^ 2 * z / 2))) =
      fun w => ((QuantumZipper.CameronMartin.tiltDensity X wiener (Finsupp.single z a) w).toNNReal :
        ℝ≥0∞) := by
    funext w
    have : QuantumZipper.CameronMartin.comb X (Finsupp.single z a) w = a * w z := by
      unfold QuantumZipper.CameronMartin.comb
      by_cases ha : a = 0
      · simp [ha]
      · rw [Finsupp.support_single _ ha, Finset.sum_singleton, Finsupp.single_eq_same]
    unfold QuantumZipper.CameronMartin.tiltDensity
    rw [this, hcn]
    rfl
  refine coords_emb.map_injective ?_
  have hr : Measurable fun (f : ℝ≥0 → ℝ) (k : ℕ) => f (denseSeq ℝ≥0 k) :=
    measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have h := congrArg (Measure.map fun (f : ℝ≥0 → ℝ) (k : ℕ) => f (denseSeq ℝ≥0 k)) hcm
  have h1 : Measurable fun (w : HalfPath) (t : ℝ≥0) => X t w := measurable_pi_iff.2 hXm
  have h2 : Measurable fun (w : HalfPath) (t : ℝ≥0) => X t w +
      QuantumZipper.CameronMartin.covShift X wiener (Finsupp.single z a) t :=
    measurable_pi_iff.2 fun t => (hXm t).add_const _
  rw [Measure.map_map hr h1, Measure.map_map hr h2] at h
  rw [hden, Measure.map_map measurable_coords (measurable_shift a z)]
  refine Eq.trans h (congrArg (fun g => Measure.map g wiener) ?_)
  funext w k
  simp only [Function.comp_apply, coords, shift, ContinuousMap.coe_mk, hcs]
  rfl

theorem lintegral_mgf (a : ℝ) (z : ℝ≥0) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (a * w z - a ^ 2 * z / 2)) ∂wiener = 1 := by
  have h := congrArg (fun μ : Measure HalfPath => μ univ) (cm a z)
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [h, Measure.map_apply (measurable_shift a z) MeasurableSet.univ, preimage_univ, measure_univ]

/-! ## The first zero -/

theorem exists_zero_le_iff (x : HalfPath) (s : ℝ≥0) :
    (∃ t ≤ s, x t = 0) ↔ ∀ n : ℕ, ∃ k, |x (min (denseSeq ℝ≥0 k) s)| < 1 / (n + 1) := by
  have hg : Continuous fun t => |x (min t s)| := (x.continuous.comp (by fun_prop)).abs
  constructor
  · rintro ⟨t, hts, ht⟩ n
    refine (denseRange_denseSeq ℝ≥0).exists_mem_open
      (isOpen_lt hg (continuous_const (y := 1 / ((n : ℝ) + 1)))) ⟨t, ?_⟩
    show |x (min t s)| < 1 / ((n : ℝ) + 1)
    rw [min_eq_left hts, ht, abs_zero]
    positivity
  · intro h
    obtain ⟨t, ht, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := s)).exists_isMinOn
      ⟨0, le_rfl, zero_le⟩ x.continuous.abs.continuousOn
    refine ⟨t, ht.2, ?_⟩
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hne)
    obtain ⟨k, hk⟩ := h n
    exact absurd (isMinOn_iff.1 hmin _ ⟨zero_le, min_le_right _ _⟩) (not_le.2 (hk.trans hn))

def Hits (x : HalfPath) : Prop := ∃ t, x t = 0

theorem zero_at_hitZero {x : HalfPath} (h : Hits x) : x (hitZero x) = 0 :=
  (isClosed_eq x.continuous continuous_const).csInf_mem h (OrderBot.bddBelow _)

theorem hitZero_le {x : HalfPath} {t : ℝ≥0} (h : x t = 0) : hitZero x ≤ t :=
  csInf_le (OrderBot.bddBelow _) h

theorem hitZero_le_iff {x : HalfPath} (h : Hits x) (s : ℝ≥0) :
    hitZero x ≤ s ↔ ∃ t ≤ s, x t = 0 :=
  ⟨fun hs => ⟨_, hs, zero_at_hitZero h⟩, fun ⟨_, hts, ht⟩ => (hitZero_le ht).trans hts⟩

theorem measurableSet_zero_le (s : ℝ≥0) : MeasurableSet {x : HalfPath | ∃ t ≤ s, x t = 0} := by
  have h : {x : HalfPath | ∃ t ≤ s, x t = 0} =
      ⋂ n : ℕ, ⋃ k, {x : HalfPath | |x (min (denseSeq ℝ≥0 k) s)| < 1 / (n + 1)} := by
    ext x
    rw [mem_ofPred_eq, exists_zero_le_iff]
    simp
  rw [h]
  exact .iInter fun n => .iUnion fun k =>
    measurableSet_lt (ContinuousMap.measurable_eval _).abs measurable_const

theorem measurableSet_hits : MeasurableSet {x : HalfPath | Hits x} := by
  have h : {x : HalfPath | Hits x} = ⋃ n : ℕ, {x | ∃ t ≤ (n : ℝ≥0), x t = 0} := by
    ext x
    refine ⟨fun ⟨t, ht⟩ => ?_, fun h => ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_ge t
      exact mem_iUnion.2 ⟨n, t, hn, ht⟩
    · obtain ⟨n, t, _, ht⟩ := mem_iUnion.1 h
      exact ⟨t, ht⟩
  rw [h]
  exact .iUnion fun n => measurableSet_zero_le _

theorem measurable_hitZero : Measurable fun x : HalfPath => hitZero x := by
  refine measurable_of_Iic fun s => ?_
  have h : (fun x : HalfPath => hitZero x) ⁻¹' Iic s =
      {x | ∃ t ≤ s, x t = 0} ∪ {x | Hits x}ᶜ := by
    ext x
    by_cases hx : Hits x
    · simp [hitZero_le_iff hx, hx]
    · have : {t | x t = 0} = ∅ := eq_empty_of_forall_notMem fun t ht => hx ⟨t, ht⟩
      simp [hitZero, this, hx]
  rw [h]
  exact (measurableSet_zero_le s).union measurableSet_hits.compl

/-! ## The strong Markov property -/

theorem goodBM :
    QuantumZipper.Williams.GoodBM (fun t (w : HalfPath) => w t - w 0) wiener where
  pre := brownian.toIsPreBrownianReal.congr fun t => by
    filter_upwards [ae_zero] with w h
    simp [h]
  meas := fun t => (ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval 0)
  cont := fun w => w.continuous.sub continuous_const
  zero := fun w => sub_self _

/-- **Strong Markov property**: if `T` is the first time at which `w_t + μ t = a`, and `S`, `Q` are the path stopped at `T` and
the increments of `w` after `T`, then `Q` is a Brownian motion independent of `S`. -/
theorem strong_markov (μ a : ℝ) {H : Set HalfPath} (hHm : MeasurableSet H)
    (T : HalfPath → ℝ≥0) (S Q : HalfPath → HalfPath) (hS : Measurable S) (hQ : Measurable Q)
    (hH : ∀ᵐ w ∂wiener, w ∈ H ↔ ∃ t : ℝ≥0, w t + μ * t = a)
    (hT : ∀ᵐ w ∂wiener, T w = sInf {t : ℝ≥0 | w t + μ * t = a})
    (hSe : ∀ᵐ w ∂wiener, ∀ t, S w t = w (min t (T w)) + μ * (min t (T w) : ℝ≥0))
    (hQe : ∀ᵐ w ∂wiener, ∀ u, Q w u = w (T w + u) - w (T w)) :
    (wiener.restrict H).map (fun w => (S w, Q w)) = ((wiener.restrict H).map S).prod wiener := by
  refine (Measure.prod_eq fun I J hI hJ => ?_).symm
  obtain ⟨I', hI', rfl⟩ : ∃ I' : Set (ℕ → ℝ), MeasurableSet I' ∧ coords ⁻¹' I' = I :=
    ⟨coords '' I, coords_emb.measurableSet_image.2 hI, coords_emb.injective.preimage_image _⟩
  obtain ⟨J', hJ', rfl⟩ : ∃ J' : Set (ℕ → ℝ), MeasurableSet J' ∧ coords ⁻¹' J' = J :=
    ⟨coords '' J, coords_emb.measurableSet_image.2 hJ, coords_emb.injective.preimage_image _⟩
  rw [Measure.map_apply (hS.prodMk hQ) (hI.prod hJ), Measure.map_apply hS hI]
  set A : (ℝ≥0 → ℝ) → ℝ≥0∞ := fun f => I'.indicator 1 (fun k => f (denseSeq ℝ≥0 k)) with hAdef
  set G : (ℝ≥0 → ℝ) → ℝ≥0∞ := fun f =>
    J'.indicator 1 (fun k => f (denseSeq ℝ≥0 k) - μ * (denseSeq ℝ≥0 k : ℝ≥0)) with hGdef
  have hA : Measurable A := (measurable_one.indicator hI').comp
    (measurable_pi_iff.2 fun _ => measurable_pi_apply _)
  have hG : Measurable G := (measurable_one.indicator hJ').comp
    (measurable_pi_iff.2 fun _ => (measurable_pi_apply _).sub_const _)
  have key := QuantumZipper.Williams.strongMarkov_hit goodBM 1 μ a hA hG
  have e : ∀ᵐ w ∂wiener, QuantumZipper.Williams.dpath 1 μ (fun t (w : HalfPath) => w t - w 0) w
      = fun t => w t + μ * t := by
    filter_upwards [ae_zero] with w h
    funext t
    simp [QuantumZipper.Williams.dpath, h]
  have hset : ({w : HalfPath | ∃ t : ℝ≥0, QuantumZipper.Williams.dpath 1 μ
      (fun t (w : HalfPath) => w t - w 0) w t = a} : Set HalfPath) =ᵐ[wiener] H := by
    filter_upwards [e, hH] with w hw h
    show (∃ t : ℝ≥0, _) = (w ∈ H)
    rw [hw]
    exact propext h.symm
  have hD : ∫⁻ w, G (QuantumZipper.Williams.dpath 1 μ (fun t (w : HalfPath) => w t - w 0) w)
      ∂wiener = wiener (coords ⁻¹' J') := by
    rw [← lintegral_indicator_one hJ]
    refine lintegral_congr_ae ?_
    filter_upwards [e] with w hw
    have : (fun k => (w (denseSeq ℝ≥0 k) + μ * (denseSeq ℝ≥0 k : ℝ≥0)) -
        μ * (denseSeq ℝ≥0 k : ℝ≥0)) = coords w := funext fun k => add_sub_cancel_right _ _
    rw [hw]
    simp only [hGdef, this]
    rfl
  rw [hD, setLIntegral_congr hset, setLIntegral_congr hset] at key
  have eA : ∀ᵐ w ∂wiener.restrict H,
      (A fun t => QuantumZipper.Williams.dpath 1 μ (fun t (w : HalfPath) => w t - w 0) w
        (min t (QuantumZipper.Williams.hitLevel
          (QuantumZipper.Williams.dpath 1 μ (fun t (w : HalfPath) => w t - w 0) w) a)))
      = (S ⁻¹' (coords ⁻¹' I')).indicator 1 w := by
    filter_upwards [ae_restrict_of_ae e, ae_restrict_of_ae hT, ae_restrict_of_ae hSe]
      with w hw h1 h2
    have h3 : QuantumZipper.Williams.hitLevel (fun t : ℝ≥0 => w t + μ * t) a = T w := h1.symm
    have h4 : (fun k => w (min (denseSeq ℝ≥0 k) (T w)) +
        μ * (min (denseSeq ℝ≥0 k) (T w) : ℝ≥0)) = coords (S w) := funext fun k => (h2 _).symm
    rw [hw, h3]
    simp only [hAdef, h4]
    rfl
  have eG : ∀ᵐ w ∂wiener.restrict H,
      (G fun u => QuantumZipper.Williams.dpath 1 μ (fun t (w : HalfPath) => w t - w 0) w
          (QuantumZipper.Williams.hitLevel
            (QuantumZipper.Williams.dpath 1 μ (fun t (w : HalfPath) => w t - w 0) w) a + u) - a)
      = (Q ⁻¹' (coords ⁻¹' J')).indicator 1 w := by
    filter_upwards [ae_restrict_of_ae e, ae_restrict_of_ae hT, ae_restrict_of_ae hQe,
      ae_restrict_mem hHm, ae_restrict_of_ae hH] with w hw h1 h2 hmem hH'
    have h3 : QuantumZipper.Williams.hitLevel (fun t : ℝ≥0 => w t + μ * t) a = T w := h1.symm
    have h5 : w (T w) + μ * (T w : ℝ≥0) = a := by
      rw [h1]
      exact (isClosed_eq (w.continuous.add (by fun_prop)) continuous_const).csInf_mem (hH'.1 hmem)
        (OrderBot.bddBelow _)
    have h4 : (fun k => (w (T w + denseSeq ℝ≥0 k) +
        μ * ((T w + denseSeq ℝ≥0 k : ℝ≥0) : ℝ) - a) - μ * (denseSeq ℝ≥0 k : ℝ≥0)) =
        coords (Q w) := by
      funext k
      rw [coords, h2, NNReal.coe_add]
      linear_combination h5
    rw [hw, h3]
    simp only [hGdef, h4]
    rfl
  rw [lintegral_congr_ae (eA.mp (eG.mono fun w h2 h1 => by rw [h1, h2])),
    lintegral_congr_ae eA] at key
  have h1 : ∫⁻ w in H, (S ⁻¹' (coords ⁻¹' I')).indicator 1 w *
      (Q ⁻¹' (coords ⁻¹' J')).indicator 1 w ∂wiener
      = (wiener.restrict H) ((fun w => (S w, Q w)) ⁻¹' (coords ⁻¹' I') ×ˢ (coords ⁻¹' J')) := by
    rw [← lintegral_indicator_one ((hS.prodMk hQ) (hI.prod hJ))]
    refine lintegral_congr fun w => ?_
    rw [mk_preimage_prod, inter_indicator_one]
    rfl
  have h2 : ∫⁻ w in H, (S ⁻¹' (coords ⁻¹' I')).indicator 1 w ∂wiener
      = (wiener.restrict H) (S ⁻¹' (coords ⁻¹' I')) := lintegral_indicator_one (hS hI)
  rw [h1, h2] at key
  exact key

end MoT.Pf.S22_G5a
