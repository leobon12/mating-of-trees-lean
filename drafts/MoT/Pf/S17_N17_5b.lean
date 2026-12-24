import MoT.Pf.S17_N17_5a
import MoT.LevDrift
import QuantumZipper.Proofs.Probability.Williams.MarkovHit

/-!
# N17.5, part 2: the path `β_x + d x` from a hitting time

Measurability of hitting and last times, the strong Markov property at the first hit of a level,
the part after the
last zero (Lemma 4.1), and the mean increment of the future minimum.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.Pf.S17_N17_5b

open MoT.Pf.S17_N17_5a MoT.Lev

variable {d : ℝ}

/-- `w_t + d t`. -/
def driftP (d : ℝ) (w : HalfPath) : HalfPath := ⟨fun t => w t + d * t, by fun_prop⟩

theorem measurable_driftP (d : ℝ) : Measurable (driftP d) :=
  ContinuousMap.measurable_iff_eval.2 fun t => (ContinuousMap.measurable_eval t).add_const _

/-- The law of Brownian motion with drift `d`. -/
def D (d : ℝ) : Measure HalfPath := wiener.map (driftP d)

instance : IsProbabilityMeasure (D d) :=
  ⟨by rw [D, Measure.map_apply (measurable_driftP d) .univ, preimage_univ, measure_univ]⟩

theorem driftLaw_eq (d : ℝ) : driftLaw 1 d 0 = D d := by
  unfold driftLaw D
  rw [lev_wiener_eq]
  congr 1
  funext w
  have hc : Continuous fun t : ℝ≥0 => 0 + √1 * w t + d * t := by fun_prop
  unfold toC
  rw [dif_pos hc]
  ext t
  simp [driftP]

/-- Zero at zero, and tending to infinity. -/
def Up (d : ℝ) (w : HalfPath) : Prop := w 0 = 0 ∧ Tendsto (fun t : ℝ≥0 => w t + d * t) atTop atTop

theorem tendsto_drift {f : ℝ≥0 → ℝ} (hd : 0 < d) (c : ℝ)
    (hf : Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ * f t) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ≥0 => f t + d * t + c) atTop atTop := by
  have h1 : Tendsto (fun t : ℝ≥0 => (t : ℝ) * ((t : ℝ)⁻¹ * f t + d)) atTop atTop := by
    refine Tendsto.atTop_mul_pos (C := d) hd (NNReal.tendsto_coe_atTop.2 tendsto_id) ?_
    simpa using hf.add_const d
  refine (tendsto_atTop_add_const_right _ c h1).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  have : (t : ℝ) ≠ 0 := (NNReal.coe_pos.2 ht).ne'
  field_simp

theorem ae_up (hd : 0 < d) : ∀ᵐ w ∂wiener, Up d w := by
  filter_upwards [ae_good_half] with w h
  exact ⟨h.1, by simpa using tendsto_drift hd 0 h.2⟩

theorem rat_btwn_nnreal {a b : ℝ≥0} (h : a < b) : ∃ r : ℚ≥0, a < (r : ℝ≥0) ∧ (r : ℝ≥0) < b := by
  obtain ⟨q, hq0, hq1, hq2⟩ := NNReal.lt_iff_exists_rat_btwn a b |>.1 h
  have e : ((q.toNNRat : ℚ≥0) : ℝ≥0) = Real.toNNReal q := by
    refine NNReal.coe_injective ?_
    rw [Real.coe_toNNReal _ (by exact_mod_cast hq0)]
    have h1 : ((q.toNNRat : ℚ≥0) : ℚ) = q := Rat.coe_toNNRat q hq0
    rw [show ((q.toNNRat : ℝ≥0) : ℝ) = (q.toNNRat : ℝ) from map_nnratCast NNReal.toRealHom _,
      ← Rat.cast_nnratCast, h1]
  exact ⟨q.toNNRat, by rw [e]; exact hq1, by rw [e]; exact hq2⟩

/-- The same below an extended bound. -/
theorem rat_btwn_ennreal {a : ℝ≥0} {y : ℝ≥0∞} (h : (a : ℝ≥0∞) < y) :
    ∃ r : ℚ≥0, a < (r : ℝ≥0) ∧ ((r : ℝ≥0) : ℝ≥0∞) < y := by
  obtain ⟨c, hac, hcy⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  obtain ⟨r, h1, h2⟩ := rat_btwn_nnreal (ENNReal.coe_lt_coe.1 hac)
  exact ⟨r, h1, (ENNReal.coe_lt_coe.2 h2).trans hcy⟩

/-! ## Hitting a level -/

theorem exists_le_iff (f : HalfPath) (a : ℝ) (s : ℝ≥0) :
    (∃ t ≤ s, f t = a) ↔ ∀ n : ℕ, ∃ r : ℚ≥0, (r : ℝ≥0) ≤ s ∧ |f r - a| < 1 / (n + 1) := by
  have hg : Continuous fun t => |f t - a| := (f.continuous.sub continuous_const).abs
  constructor
  · rintro ⟨t, hts, ht⟩ n
    have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
    rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with h0 | h0
    · refine ⟨0, by simp, ?_⟩
      simpa [h0, ht] using hn
    have hU : IsOpen {u | |f u - a| < 1 / ((n : ℝ) + 1)} := isOpen_lt hg continuous_const
    have htU : t ∈ {u | |f u - a| < 1 / ((n : ℝ) + 1)} := by simpa [ht] using hn
    obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds (hU.mem_nhds htU) ⟨0, h0⟩
    obtain ⟨r, hr1, hr2⟩ := rat_btwn_nnreal hl
    exact ⟨r, hr2.le.trans hts, hsub ⟨hr1, hr2.le⟩⟩
  · intro h
    obtain ⟨t, ht, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := s)).exists_isMinOn
      ⟨0, le_rfl, zero_le⟩ hg.continuousOn
    refine ⟨t, ht.2, ?_⟩
    by_contra hne
    have hpos : 0 < |f t - a| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    obtain ⟨r, hr, hr'⟩ := h n
    exact absurd (isMinOn_iff.1 hmin r ⟨zero_le, hr⟩) (not_le.2 (hr'.trans hn))

/-- The first hit of `a` by `w + d·`; `0` if there is none. -/
def hit (d a : ℝ) (w : HalfPath) : ℝ≥0 := sInf {t | driftP d w t = a}

def hits (d a : ℝ) : Set HalfPath := {w | ∃ t, driftP d w t = a}

theorem hit_mem {a : ℝ} {w : HalfPath} (h : w ∈ hits d a) : driftP d w (hit d a w) = a :=
  (isClosed_eq (driftP d w).continuous continuous_const).csInf_mem h (OrderBot.bddBelow _)

theorem hit_le_iff {a : ℝ} {w : HalfPath} (h : w ∈ hits d a) (s : ℝ≥0) :
    hit d a w ≤ s ↔ ∃ t ≤ s, driftP d w t = a :=
  ⟨fun hs => ⟨_, hs, hit_mem h⟩,
    fun ⟨t, hts, ht⟩ =>
      (csInf_le (OrderBot.bddBelow _) (show t ∈ {t | driftP d w t = a} from ht)).trans hts⟩

theorem measurableSet_le_hit (d a : ℝ) (s : ℝ≥0) :
    MeasurableSet {w | ∃ t ≤ s, driftP d w t = a} := by
  have h : {w | ∃ t ≤ s, driftP d w t = a} = ⋂ n : ℕ, ⋃ r : ℚ≥0, ⋃ _ : (r : ℝ≥0) ≤ s,
      {w | |driftP d w r - a| < 1 / (n + 1)} := by
    ext w
    rw [mem_ofPred_eq, exists_le_iff]
    simp
  rw [h]
  refine .iInter fun n => .iUnion fun r => .iUnion fun _ => measurableSet_lt ?_ measurable_const
  exact (((ContinuousMap.measurable_eval _).comp (measurable_driftP d)).sub_const a).abs

theorem measurableSet_hits (d a : ℝ) : MeasurableSet (hits d a) := by
  have h : hits d a = ⋃ n : ℕ, {w | ∃ t ≤ (n : ℝ≥0), driftP d w t = a} := by
    ext w
    refine ⟨fun ⟨t, ht⟩ => ?_, fun h => ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_ge t
      exact mem_iUnion.2 ⟨n, t, hn, ht⟩
    · obtain ⟨n, t, _, ht⟩ := mem_iUnion.1 h
      exact ⟨t, ht⟩
  rw [h]
  exact .iUnion fun n => measurableSet_le_hit d a _

theorem measurable_hit (d a : ℝ) : Measurable (hit d a) := by
  refine measurable_of_Iic fun s => ?_
  have h : hit d a ⁻¹' Iic s = {w | ∃ t ≤ s, driftP d w t = a} ∪ (hits d a)ᶜ := by
    ext w
    by_cases hw : w ∈ hits d a
    · simp [hit_le_iff hw, hw]
    · have : {t | driftP d w t = a} = ∅ :=
        eq_empty_of_forall_notMem fun t ht => hw ⟨t, ht⟩
      simp [hit, this, hw]
  rw [h]
  exact (measurableSet_le_hit d a s).union (measurableSet_hits d a).compl

/-- The path after the hit, from level `a`. -/
def post (d a : ℝ) (w : HalfPath) : HalfPath :=
  ⟨fun u => driftP d w (hit d a w + u) - a, by
    exact ((driftP d w).continuous.comp (by fun_prop)).sub continuous_const⟩

theorem measurable_post (d a : ℝ) : Measurable (post d a) := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  refine Measurable.sub_const ?_ a
  exact measurable_eval_path.comp
    ((measurable_driftP d).prodMk ((measurable_hit d a).add_const u))

/-- The stopped path, as a bare function. -/
def stop (d a : ℝ) (w : HalfPath) : ℝ≥0 → ℝ := fun t => driftP d w (min t (hit d a w))

/-- The hitting time read from the stopped path by countably many of its values. -/
def tauQ (a : ℝ) (u : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ⨅ (r : ℚ≥0) (_ : ∀ r' : ℚ≥0, r ≤ r' → u r' = a), ((r : ℝ≥0) : ℝ≥0∞)

theorem measurable_tauQ (a : ℝ) : Measurable (tauQ a) := by
  refine .iInf fun r => ?_
  have hm : MeasurableSet {u : ℝ≥0 → ℝ | ∀ r' : ℚ≥0, r ≤ r' → u r' = a} := by
    rw [setOf_forall]
    refine .iInter fun r' => ?_
    by_cases h : r ≤ r'
    · simp only [h, forall_const]
      exact measurableSet_eq_fun (measurable_pi_apply _) measurable_const
    · simp [h]
  classical
  have e : (fun u : ℝ≥0 → ℝ => ⨅ _ : ∀ r' : ℚ≥0, r ≤ r' → u r' = a, ((r : ℝ≥0) : ℝ≥0∞)) =
      {u : ℝ≥0 → ℝ | ∀ r' : ℚ≥0, r ≤ r' → u r' = a}.piecewise
        (fun _ => ((r : ℝ≥0) : ℝ≥0∞)) (fun _ => ⊤) := by
    funext u
    rw [piecewise, iInf_eq_if]
    rfl
  rw [e]
  exact measurable_const.piecewise hm measurable_const

theorem tauQ_stop {a : ℝ} {w : HalfPath} (h : w ∈ hits d a) :
    tauQ a (stop d a w) = hit d a w := by
  have mono : ∀ r r' : ℚ≥0, r ≤ r' → (r : ℝ≥0) ≤ r' := fun r r' h => by exact_mod_cast h
  refine le_antisymm ?_ (le_iInf₂ fun r hr => ?_)
  · refine le_of_forall_gt_imp_ge_of_dense fun x hx => ?_
    obtain ⟨q, hlt, hq⟩ := rat_btwn_ennreal hx
    refine le_trans (iInf₂_le q fun r' hr' => ?_) hq.le
    show driftP d w (min (r' : ℝ≥0) (hit d a w)) = a
    rw [min_eq_right (hlt.le.trans (mono _ _ hr'))]
    exact hit_mem h
  · refine ENNReal.coe_le_coe.2 (not_lt.1 fun hlt => ?_)
    have h1 : driftP d w (min (r : ℝ≥0) (hit d a w)) = a := hr r le_rfl
    rw [min_eq_left hlt.le] at h1
    exact absurd (csInf_le (OrderBot.bddBelow _) h1 : hit d a w ≤ r) (not_le.2 hlt)

/-- **Strong Markov property** at the first hit of `a`. -/
theorem strong_markov (d a : ℝ) {A : (ℝ≥0 → ℝ) → ℝ≥0∞} (hA : Measurable A)
    {H : Set HalfPath} (hH : MeasurableSet H) :
    ∫⁻ w in hits d a, A (stop d a w) * H.indicator 1 (post d a w) ∂wiener =
      (∫⁻ w in hits d a, A (stop d a w) ∂wiener) * D d H := by
  have h0 : ∀ᵐ w ∂wiener, w 0 = 0 := pre_wiener.eval_zero_ae_eq_zero
  have hB : QuantumZipper.Williams.GoodBM (fun t (w : HalfPath) => w t - w 0) wiener :=
    { pre := pre_wiener.congr fun t => by
        filter_upwards [h0] with w h
        simp [h]
      meas := fun t => (ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval 0)
      cont := fun w => w.continuous.sub continuous_const
      zero := fun w => sub_self _ }
  have hH' : MeasurableSet[MeasurableSpace.comap (fun (f : HalfPath) (t : ℝ≥0) => f t)
      MeasurableSpace.pi] H := by
    rw [← comap_coe_halfPath]; exact hH
  obtain ⟨H', hH'm, rfl⟩ := hH'
  have key := QuantumZipper.Williams.strongMarkov_hit hB 1 d a (A := A)
    (G := H'.indicator 1) hA (measurable_one.indicator hH'm)
  have e : ∀ᵐ w ∂wiener, QuantumZipper.Williams.dpath 1 d (fun t (w : HalfPath) => w t - w 0) w
      = fun t => driftP d w t := by
    filter_upwards [h0] with w h
    funext t
    simp [QuantumZipper.Williams.dpath, driftP, h]
  have hD : ∫⁻ w, H'.indicator (1 : (ℝ≥0 → ℝ) → ℝ≥0∞)
      (QuantumZipper.Williams.dpath 1 d (fun t (w : HalfPath) => w t - w 0) w) ∂wiener
      = D d ((fun (f : HalfPath) (t : ℝ≥0) => f t) ⁻¹' H') := by
    unfold D
    rw [Measure.map_apply (measurable_driftP d) hH, ← lintegral_indicator_one
      (measurable_driftP d hH)]
    refine lintegral_congr_ae ?_
    filter_upwards [e] with w hw
    rw [hw]
    rfl
  have hset : ({w : HalfPath | ∃ t : ℝ≥0, QuantumZipper.Williams.dpath 1 d
      (fun t (w : HalfPath) => w t - w 0) w t = a} : Set HalfPath) =ᵐ[wiener] hits d a := by
    filter_upwards [e] with w hw
    show (∃ t : ℝ≥0, _) = (∃ t, driftP d w t = a)
    rw [hw]
  rw [hD, setLIntegral_congr hset, setLIntegral_congr hset] at key
  have e1 : ∀ᵐ w ∂wiener.restrict (hits d a),
      (A fun t => QuantumZipper.Williams.dpath 1 d (fun t (w : HalfPath) => w t - w 0) w
        (min t (QuantumZipper.Williams.hitLevel
          (QuantumZipper.Williams.dpath 1 d (fun t (w : HalfPath) => w t - w 0) w) a)))
      = A (stop d a w) := by
    filter_upwards [ae_restrict_of_ae e] with w hw
    rw [hw]
    rfl
  have e2 : ∀ᵐ w ∂wiener.restrict (hits d a),
      (H'.indicator (1 : (ℝ≥0 → ℝ) → ℝ≥0∞) fun u =>
        QuantumZipper.Williams.dpath 1 d (fun t (w : HalfPath) => w t - w 0) w
          (QuantumZipper.Williams.hitLevel
            (QuantumZipper.Williams.dpath 1 d (fun t (w : HalfPath) => w t - w 0) w) a + u) - a)
      = ((fun (f : HalfPath) (t : ℝ≥0) => f t) ⁻¹' H').indicator 1 (post d a w) := by
    filter_upwards [ae_restrict_of_ae e] with w hw
    rw [hw]
    rfl
  rw [lintegral_congr_ae (e1.mp (e2.mono fun w h2 h1 => by rw [h1, h2])),
    lintegral_congr_ae e1] at key
  exact key

/-- The hitting time and the path after it are independent, the latter Brownian with drift. -/
theorem map_hit_post (d a : ℝ) :
    (wiener.restrict (hits d a)).map (fun w => (hit d a w, post d a w)) =
      ((wiener.restrict (hits d a)).map (hit d a)).prod (D d) := by
  refine (Measure.prod_eq fun I H hI hH => ?_).symm
  have hm := (measurable_hit d a).prodMk (measurable_post d a)
  rw [Measure.map_apply hm (hI.prod hH), Measure.map_apply (measurable_hit d a) hI]
  set A : (ℝ≥0 → ℝ) → ℝ≥0∞ := fun u => I.indicator 1 (tauQ a u).toNNReal with hAdef
  have hA : Measurable A := (measurable_one.indicator hI).comp (measurable_tauQ a).ennreal_toNNReal
  have e : ∀ᵐ w ∂wiener.restrict (hits d a), A (stop d a w) = (hit d a ⁻¹' I).indicator 1 w := by
    filter_upwards [ae_restrict_mem (measurableSet_hits d a)] with w hw
    simp only [hAdef, tauQ_stop hw, ENNReal.toNNReal_coe]
    rfl
  have key := strong_markov d a hA hH
  rw [lintegral_congr_ae e, lintegral_indicator_one (measurable_hit d a hI)] at key
  rw [← key, ← lintegral_indicator_one (hm (hI.prod hH))]
  refine lintegral_congr_ae (e.mono fun w h => ?_)
  change _ = A (stop d a w) * H.indicator 1 (post d a w)
  rw [h]
  by_cases h1 : hit d a w ∈ I <;> by_cases h2 : post d a w ∈ H <;>
    simp [indicator, h1, h2]

/-! ## The last zero -/

/-- The last zero of a path that tends to infinity is measurable. -/
def lastQ (x : HalfPath) : ℝ≥0∞ :=
  ⨅ (s : ℚ≥0) (_ : ∃ n : ℕ, ∀ r : ℚ≥0, s ≤ r → 1 / ((n : ℝ) + 1) ≤ x r), ((s : ℝ≥0) : ℝ≥0∞)

theorem measurable_lastQ : Measurable lastQ := by
  refine .iInf fun s => ?_
  set M : Set HalfPath := {x | ∃ n : ℕ, ∀ r : ℚ≥0, s ≤ r → 1 / ((n : ℝ) + 1) ≤ x r}
  have hm : MeasurableSet M := by
    have : M = ⋃ n : ℕ, ⋂ r : ℚ≥0, ⋂ _ : s ≤ r, {x : HalfPath | 1 / ((n : ℝ) + 1) ≤ x r} := by
      ext x
      simp [M]
    rw [this]
    exact .iUnion fun n => .iInter fun r => .iInter fun _ =>
      measurableSet_le measurable_const (ContinuousMap.measurable_eval _)
  classical
  have e : (fun x : HalfPath => ⨅ _ : ∃ n : ℕ, ∀ r : ℚ≥0, s ≤ r → 1 / ((n : ℝ) + 1) ≤ x r,
      ((s : ℝ≥0) : ℝ≥0∞)) = M.piecewise (fun _ => ((s : ℝ≥0) : ℝ≥0∞)) (fun _ => ⊤) := by
    funext x
    rw [piecewise, iInf_eq_if]
    rfl
  rw [e]
  exact measurable_const.piecewise hm measurable_const

/-- A path with a zero, tending to infinity, has a last zero. -/
theorem last_spec {x : HalfPath} (h0 : ∃ t, x t = 0) (ht : Tendsto (fun t => x t) atTop atTop) :
    x (lastVisit x 0) = 0 ∧ ∀ t, lastVisit x 0 < t → 0 < x t := by
  have hb : BddAbove {t | x t = 0} := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually_gt_atTop 0)
    exact ⟨N, fun t h => le_of_not_gt fun h' => (hN t h'.le).ne' h⟩
  have hm : x (lastVisit x 0) = 0 :=
    (isClosed_eq x.continuous continuous_const).csSup_mem h0 hb
  refine ⟨hm, fun t h => ?_⟩
  by_contra hle
  push Not at hle
  obtain ⟨u, hu1, hu2⟩ := (ht.eventually_gt_atTop 0 |>.and (eventually_gt_atTop t)).exists
  obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc hu2.le x.continuous.continuousOn
    (show (0 : ℝ) ∈ Icc (x t) (x u) from ⟨hle, hu1.le⟩)
  exact absurd (le_csSup hb hv0) (not_le.2 (h.trans_le hv.1))

theorem lastQ_eq {x : HalfPath} (h0 : ∃ t, x t = 0) (ht : Tendsto (fun t => x t) atTop atTop) :
    lastQ x = lastVisit x 0 := by
  obtain ⟨hz, hpos⟩ := last_spec h0 ht
  have mono : ∀ r r' : ℚ≥0, r ≤ r' → (r : ℝ≥0) ≤ r' := fun r r' h => by exact_mod_cast h
  refine le_antisymm ?_ (le_iInf₂ fun s ⟨n, hn⟩ => ?_)
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
    obtain ⟨q, hlt, hq⟩ := rat_btwn_ennreal hy
    refine le_trans (iInf₂_le q ?_) hq.le
    -- the minimum of `x` after a time past the last zero is positive
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually_ge_atTop (x q))
    obtain ⟨m, hm, hmin⟩ := (isCompact_Icc (a := (q : ℝ≥0))
      (b := max N (q : ℝ≥0))).exists_isMinOn ⟨_, le_rfl, le_max_right _ _⟩
      x.continuous.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hpos m (hlt.trans_le hm.1))
    refine ⟨n, fun r hr => hn.le.trans ?_⟩
    rcases le_total (r : ℝ≥0) (max N (q : ℝ≥0)) with h | h
    · exact isMinOn_iff.1 hmin r ⟨mono _ _ hr, h⟩
    · exact (isMinOn_iff.1 hmin _ ⟨le_rfl, le_max_right _ _⟩).trans
        (hN _ ((le_max_left _ _).trans h))
  · refine ENNReal.coe_le_coe.2 (not_lt.1 fun hlt => ?_)
    have hn' : (0 : ℝ) < 1 / (n + 1) := by positivity
    have hU : IsOpen {u | x u < 1 / ((n : ℝ) + 1)} := isOpen_lt x.continuous continuous_const
    have hzU : lastVisit x 0 ∈ {u | x u < 1 / ((n : ℝ) + 1)} := by
      rw [mem_ofPred_eq, hz]; exact hn'
    obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds (hU.mem_nhds hzU) (exists_gt _)
    obtain ⟨r, hr1, hr2⟩ := rat_btwn_nnreal hu
    have hsr : s ≤ r := by exact_mod_cast (hlt.trans hr1).le
    have h1 := hn r hsr
    have h2 : x r < 1 / ((n : ℝ) + 1) := hsub ⟨hr1.le, hr2⟩
    linarith

theorem measurable_toC_shift {f : HalfPath → ℝ≥0 → ℝ} (hc : ∀ x, Continuous (f x))
    (hm : ∀ t, Measurable fun x => f x t) : Measurable fun x => toC (f x) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  simp only [toC, dif_pos (hc _), ContinuousMap.coe_mk]
  exact hm t

/-- The law of the conditioned motion. -/
def R (d : ℝ) : Measure HalfPath := condPosLaw 1 d

instance : IsProbabilityMeasure (R d) := by
  have : IsProbabilityMeasure MoT.Lev.wiener := by rw [lev_wiener_eq]; infer_instance
  unfold R condPosLaw
  refine ⟨?_⟩
  rw [Measure.map_apply ?_ .univ, preimage_univ, measure_univ]
  have h (w : HalfPath × HalfPath × HalfPath) : Continuous fun t : ℝ≥0 =>
      √((√1 * w.1 t + d * t) ^ 2 + 1 * w.2.1 t ^ 2 + 1 * w.2.2 t ^ 2) := by fun_prop
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  simp only [toC, dif_pos (h _), ContinuousMap.coe_mk]
  have h1 := (ContinuousMap.measurable_eval t).comp
    (measurable_fst : Measurable fun w : HalfPath × HalfPath × HalfPath => w.1)
  have h2 := (ContinuousMap.measurable_eval t).comp
    (measurable_fst.comp measurable_snd : Measurable fun w : HalfPath × HalfPath × HalfPath =>
        w.2.1)
  have h3 := (ContinuousMap.measurable_eval t).comp
    (measurable_snd.comp measurable_snd : Measurable fun w : HalfPath × HalfPath × HalfPath =>
        w.2.2)
  exact ((((h1.const_mul _).add_const _).pow_const 2).add ((h2.pow_const 2).const_mul _)
    |>.add ((h3.pow_const 2).const_mul _)).sqrt

/-- The path after the time `l`. -/
def after (l : ℝ≥0) (x : HalfPath) : HalfPath :=
  ⟨fun s => x (l + s), x.continuous.comp (by fun_prop)⟩

theorem measurable_after : Measurable fun p : ℝ≥0 × HalfPath => after p.1 p.2 :=
  ContinuousMap.measurable_iff_eval.2 fun s =>
    measurable_eval_path.comp (measurable_snd.prodMk (measurable_fst.add_const s))

theorem ae_D (hd : 0 < d) : ∀ᵐ x ∂D d, x 0 = 0 ∧ Tendsto (fun t => x t) atTop atTop := by
  have h3 : MeasurableSet {x : HalfPath | ∀ n : ℕ, ∃ s : ℚ≥0, ∀ r : ℚ≥0, s ≤ r →
      (n : ℝ) ≤ x r} := by
    have e : {x : HalfPath | ∀ n : ℕ, ∃ s : ℚ≥0, ∀ r : ℚ≥0, s ≤ r → (n : ℝ) ≤ x r} =
        ⋂ n : ℕ, ⋃ s : ℚ≥0, ⋂ r : ℚ≥0, ⋂ _ : s ≤ r, {x : HalfPath | (n : ℝ) ≤ x r} := by
      ext x
      simp
    rw [e]
    exact .iInter fun n => .iUnion fun s => .iInter fun r => .iInter fun _ =>
      measurableSet_le measurable_const (ContinuousMap.measurable_eval _)
  have hm : MeasurableSet {x : HalfPath | x 0 = 0 ∧ ∀ n : ℕ, ∃ s : ℚ≥0, ∀ r : ℚ≥0, s ≤ r →
      (n : ℝ) ≤ x r} :=
    (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const).inter h3
  have mono : ∀ r r' : ℚ≥0, r ≤ r' → (r : ℝ≥0) ≤ r' := fun r r' h => by exact_mod_cast h
  have h1 : ∀ᵐ x ∂D d, x 0 = 0 ∧ ∀ n : ℕ, ∃ s : ℚ≥0, ∀ r : ℚ≥0, s ≤ r → (n : ℝ) ≤ x r := by
    unfold D
    rw [ae_map_iff (measurable_driftP d).aemeasurable hm]
    filter_upwards [ae_up hd] with w hw
    refine ⟨by simp [driftP, hw.1], fun n => ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hw.2.eventually_ge_atTop (n : ℝ))
    obtain ⟨s, hs, _⟩ := rat_btwn_nnreal (lt_add_one N)
    exact ⟨s, fun r hr => hN _ (hs.le.trans (mono _ _ hr))⟩
  refine h1.mono fun x hx => ⟨hx.1, tendsto_atTop.2 fun b => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge b
  obtain ⟨s, hs⟩ := hx.2 n
  refine eventually_atTop.2 ⟨(s : ℝ≥0) + 1, fun t ht => hn.trans ?_⟩
  -- rationals are dense in `[s, ∞)`
  have hcl : IsClosed {u : ℝ≥0 | (n : ℝ) ≤ x u} := isClosed_le continuous_const x.continuous
  have h2 : closure {u | ∃ r : ℚ≥0, s ≤ r ∧ (r : ℝ≥0) = u} ⊆ {u : ℝ≥0 | (n : ℝ) ≤ x u} := by
    refine hcl.closure_subset_iff.2 ?_
    rintro _ ⟨r, hr, rfl⟩
    exact hs r hr
  refine h2 ?_
  have hst : (s : ℝ≥0) < t := (lt_add_one _).trans_le ht
  refine mem_closure_iff_nhds.2 fun U hU => ?_
  obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds hU ⟨_, hst⟩
  obtain ⟨r, hr1, hr2⟩ := rat_btwn_nnreal (max_lt hl hst)
  refine ⟨r, hsub ⟨(max_lt_iff.1 hr1).1, hr2.le⟩, r, ?_, rfl⟩
  have := (max_lt_iff.1 hr1).2.le
  exact_mod_cast this

/-- **Lemma 4.1**, as used here: the last zero and the path after it are independent. -/
theorem last_after (hd : 0 < d) {I : Set ℝ≥0} (hI : MeasurableSet I) {A : Set HalfPath}
    (hA : MeasurableSet A) :
    D d {x : HalfPath | lastVisit x 0 ∈ I ∧ after (lastVisit x 0) x ∈ A} =
      D d {x : HalfPath | lastVisit x 0 ∈ I} * R d A := by
  set L : HalfPath → ℝ≥0 := fun x => (lastQ x).toNNReal with hL
  have hLm : Measurable L := measurable_lastQ.ennreal_toNNReal
  have eL : ∀ᵐ x : HalfPath ∂D d, lastVisit x 0 = L x := by
    filter_upwards [ae_D hd] with x h
    simp [hL, lastQ_eq ⟨0, h.1⟩ h.2]
  set F : HalfPath → (ℝ≥0 × HalfPath) × HalfPath := fun x =>
    ((L x, toC fun u => x (min u (L x))), toC fun u => x (L x + u)) with hF
  have hFm : Measurable F := by
    refine (hLm.prodMk ?_).prodMk ?_
    · refine measurable_toC_shift (fun x => x.continuous.comp (by fun_prop)) fun u => ?_
      exact measurable_eval_path.comp (measurable_id.prodMk (measurable_const.min hLm))
    · refine measurable_toC_shift (fun x => x.continuous.comp (by fun_prop)) fun u => ?_
      exact measurable_eval_path.comp (measurable_id.prodMk (hLm.add_const u))
  have key : (D d).map F = (bridgeLaw 1 d).prod (R d) := by
    have h := (lemma_4_1_zero one_pos hd).2
    rw [driftLaw_eq] at h
    refine Eq.trans (Measure.map_congr ?_) h
    filter_upwards [eL] with x hx
    simp only [hF, hx]
  have eF (x : HalfPath) : (F x).2 = after (L x) x := by
    have hc : Continuous fun u => x (L x + u) := x.continuous.comp (by fun_prop)
    simp only [hF, toC, dif_pos hc]
    rfl
  have main (B : Set HalfPath) (hB : MeasurableSet B) :
      D d {x : HalfPath | lastVisit x 0 ∈ I ∧ after (lastVisit x 0) x ∈ B} =
        bridgeLaw 1 d (I ×ˢ univ) * R d B := by
    rw [← Measure.prod_prod, ← key, Measure.map_apply hFm ((hI.prod .univ).prod hB)]
    refine measure_congr ?_
    filter_upwards [eL] with x hx
    show (lastVisit x 0 ∈ I ∧ after (lastVisit x 0) x ∈ B) = (((L x ∈ I) ∧ True) ∧ (F x).2 ∈ B)
    rw [hx, eF, and_true]
  have h1 := main univ .univ
  simp only [mem_univ, and_true, measure_univ, mul_one] at h1
  rw [main A hA, h1]

end MoT.Pf.S17_N17_5b
