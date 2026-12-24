import MoT.Pf.S04_L2h

/-!
# 4.L2 at drift zero, the limit of the grid

The last visit of a level is finite, and the grid identity gives in the limit the law of the values at fixed times before
and after it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.Pf.S04_L2

/-! ## The last visit -/

lemma ae_far {b : ℝ} (hb : 0 < b) : ∀ᵐ ω ∂W3, ∃ N : ℕ, b < ‖(0:E3) + W ω ((N:ℝ≥0) + 1)‖ := by
  rw [ae_iff]
  have h : ∀ N : ℕ, W3 {ω | ¬ ∃ N : ℕ, b < ‖(0:E3) + W ω ((N:ℝ≥0) + 1)‖}
      ≤ W3 {ω | ‖(0:E3) + W ω ((N:ℝ≥0) + 1)‖ ≤ b} := fun N =>
    measure_mono fun ω hω => not_lt.1 fun hlt => hω ⟨N, hlt⟩
  exact le_antisymm (ge_of_tendsto' (far 0 hb) h) zero_le

lemma hits_after {a : E3} {b : ℝ} (hb : 0 < b) (hab : b < ‖a‖) :
    W3 {ω | rpath a ω ∈ hits b 0} ≤ ENNReal.ofReal (b / ‖a‖) := by
  have h := never_above (a := a) hb hab (n := 0) (fun i => Fin.elim0 i) (Ψ := fun _ => 1) measurable_const
    (fun _ => le_rfl)
  have hm : MeasurableSet {ω | rpath a ω ∈ hits b 0} := (meas_hits b 0).preimage (meas_rpath a)
  have e : ∫⁻ ω, (hits b 0)ᶜ.indicator (fun _ : Path => (1:ℝ≥0∞)) (rpath a ω) ∂W3
      = W3 {ω | rpath a ω ∈ hits b 0}ᶜ := by
    rw [← lintegral_indicator_one hm.compl]
    rfl
  rw [e, lintegral_const, measure_univ, mul_one, mul_one] at h
  have ha0 : 0 < ‖a‖ := hb.trans hab
  have h1 := prob_compl_eq_one_sub (μ := W3) hm.compl
  rw [compl_compl, h] at h1
  have e2 : b / ‖a‖ = 1 - (‖a‖ - b) / ‖a‖ := by
    have := ha0.ne'
    field_simp
    ring
  rw [h1, e2, ENNReal.ofReal_sub _ (div_nonneg (sub_nonneg.2 hab.le) ha0.le), ENNReal.ofReal_one]

lemma hits_tail {b K : ℝ} (hb : 0 < b) (hK : b < K) (s : ℝ≥0) :
    W3 {ω | rpath 0 ω ∈ hits b s} ≤ W3 {ω | ‖(0:E3) + W ω s‖ ≤ K} + ENNReal.ofReal (b / K) := by
  set F : Om × Om → ℝ≥0∞ := fun q => (hits b 0).indicator (fun _ => 1) (rpath (0 + W q.1 s) q.2) with hF
  have hr2 : Measurable fun q : Om × Om => rpath (0 + W q.1 s) q.2 :=
    meas_path fun _ => ((measurable_const.add ((meas_W _).comp measurable_fst)).add
      ((meas_W _).comp measurable_snd)).norm
  have hFm : Measurable F := (measurable_const.indicator (meas_hits b 0)).comp hr2
  have hsplit : ∀ ω, {ω | rpath 0 ω ∈ hits b s}.indicator (1 : Om → ℝ≥0∞) ω = F (stp3 s ω, shf3 s ω) := by
    intro ω
    have hpath : ∀ v, rpath 0 ω (s + v) = rpath (0 + W (stp3 s ω) s) (shf3 s ω) v := fun v => by
      simp only [rpath_apply, W_stp, W_split s]
    have hiff : rpath 0 ω ∈ hits b s ↔ rpath (0 + W (stp3 s ω) s) (shf3 s ω) ∈ hits b 0 := by
      constructor
      · rintro ⟨v, hv, ev⟩
        refine ⟨v - s, tsub_pos_of_lt hv, ?_⟩
        rwa [← hpath, add_tsub_cancel_of_le hv.le]
      · rintro ⟨v, hv, ev⟩
        exact ⟨s + v, lt_add_of_pos_right s hv, by rwa [hpath]⟩
    simp only [hF]
    by_cases hω : rpath 0 ω ∈ hits b s
    · rw [indicator_of_mem (s := {ω | rpath 0 ω ∈ hits b s}) hω, indicator_of_mem (hiff.1 hω)]
      rfl
    · rw [indicator_of_notMem (s := {ω | rpath 0 ω ∈ hits b s}) hω, indicator_of_notMem (mt hiff.2 hω)]
  have hm : MeasurableSet {ω | rpath 0 ω ∈ hits b s} := (meas_hits b s).preimage (meas_rpath 0)
  have hmK : MeasurableSet {ω : Om | ‖(0:E3) + W ω s‖ ≤ K} :=
    measurableSet_le (measurable_const.add (meas_W _)).norm measurable_const
  rw [← lintegral_indicator_one hm]
  simp only [hsplit]
  rw [markov3 s hFm]
  calc ∫⁻ ω, ∫⁻ ω', F (stp3 s ω, ω') ∂W3 ∂W3
      ≤ ∫⁻ ω, ({ω : Om | ‖(0:E3) + W ω s‖ ≤ K}.indicator 1 ω + ENNReal.ofReal (b / K)) ∂W3 := by
        refine lintegral_mono fun ω => ?_
        have e : ∫⁻ ω', F (stp3 s ω, ω') ∂W3 = W3 {ω' | rpath (0 + W ω s) ω' ∈ hits b 0} := by
          have hm' : MeasurableSet {ω' | rpath (0 + W ω s) ω' ∈ hits b 0} :=
            (meas_hits b 0).preimage (meas_rpath _)
          rw [← lintegral_indicator_one hm']
          simp only [hF, W_stp]
          rfl
        rw [e]
        by_cases h : ‖(0:E3) + W ω s‖ ≤ K
        · rw [indicator_of_mem (s := {ω : Om | ‖(0:E3) + W ω s‖ ≤ K}) h]
          exact prob_le_one.trans (le_add_right le_rfl)
        · have h' : K < ‖(0:E3) + W ω s‖ := not_le.1 h
          refine ((hits_after hb (hK.trans h')).trans (ENNReal.ofReal_le_ofReal ?_)).trans (le_add_left le_rfl)
          exact div_le_div_of_nonneg_left hb.le (hb.trans hK) h'.le
    _ = W3 {ω | ‖(0:E3) + W ω s‖ ≤ K} + ENNReal.ofReal (b / K) := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hmK, lintegral_const, measure_univ,
          mul_one]

lemma ae_not_all_hits {b : ℝ} (hb : 0 < b) : ∀ᵐ ω ∂W3, ¬ ∀ s, rpath 0 ω ∈ hits b s := by
  rw [ae_iff]
  simp only [not_not]
  set P := W3 {ω | ∀ s, rpath 0 ω ∈ hits b s} with hP
  have h1 : ∀ K, b < K → P ≤ ENNReal.ofReal (b / K) := by
    intro K hK
    have h : ∀ N : ℕ, P ≤ W3 {ω | ‖(0:E3) + W ω ((N:ℝ≥0) + 1)‖ ≤ K} + ENNReal.ofReal (b / K) := fun N =>
      (measure_mono fun ω hω => by exact hω _).trans (hits_tail hb hK _)
    have ht := (far 0 (hb.trans hK)).add_const (ENNReal.ofReal (b / K))
    rw [zero_add] at ht
    exact ge_of_tendsto' ht h
  have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (b / (b + 1 + n))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop ?_)
    exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  refine le_antisymm (ge_of_tendsto' h2 fun n => h1 _ ?_) zero_le
  have := n.cast_nonneg (α := ℝ)
  linarith

/-- The level `b` is visited, and for the last time at a finite time. -/
lemma ae_visits {b : ℝ} (hb : 0 < b) :
    ∀ᵐ ω ∂W3, {t | rpath 0 ω t = b}.Nonempty ∧ BddAbove {t | rpath 0 ω t = b} := by
  filter_upwards [ae_far hb, ae_not_all_hits hb, W_zero_ae] with ω h1 h2 h0
  obtain ⟨N, hN⟩ := h1
  constructor
  · have h00 : rpath 0 ω 0 = 0 := by simp [h0]
    have := intermediate_value_Icc (zero_le : (0:ℝ≥0) ≤ (N:ℝ≥0) + 1) (rpath 0 ω).continuous.continuousOn
    obtain ⟨t, _, ht⟩ := this ⟨h00 ▸ hb.le, hN.le⟩
    exact ⟨t, ht⟩
  · by_contra hc
    exact h2 fun s => by
      obtain ⟨u, hu, hsu⟩ := not_bddAbove_iff.1 hc s
      exact ⟨u, hsu, hu⟩

lemma mem_hits_iff {b : ℝ} {x : Path} (hne : {t | x t = b}.Nonempty) (hbd : BddAbove {t | x t = b}) (s : ℝ≥0) :
    x ∈ hits b s ↔ s < lastVisit x b := by
  have hcl : IsClosed {t | x t = b} := isClosed_eq x.continuous continuous_const
  constructor
  · rintro ⟨v, hv, ev⟩
    exact hv.trans_le (le_csSup hbd ev)
  · intro h
    exact ⟨lastVisit x b, h, hcl.csSup_mem hne hbd⟩

lemma mem_lastIn_iff {b : ℝ} {x : Path} (hne : {t | x t = b}.Nonempty) (hbd : BddAbove {t | x t = b}) (s1 s2 : ℝ≥0) :
    x ∈ lastIn b s1 s2 ↔ s1 < lastVisit x b ∧ lastVisit x b ≤ s2 := by
  unfold lastIn
  rw [Set.mem_sdiff, mem_hits_iff hne hbd, mem_hits_iff hne hbd, not_lt]

lemma lastVisit_pos {b : ℝ} (hb : 0 < b) {x : Path} (hx0 : x 0 = 0) (hne : {t | x t = b}.Nonempty)
    (hbd : BddAbove {t | x t = b}) : 0 < lastVisit x b := by
  have hcl : IsClosed {t | x t = b} := isClosed_eq x.continuous continuous_const
  have hm : x (lastVisit x b) = b := hcl.csSup_mem hne hbd
  refine pos_iff_ne_zero.2 fun h => hb.ne ?_
  rw [← hm, h, hx0]

/-! ## First hitting time of zero on the line -/

lemma zeros_closed (a : ℝ≥0) : IsClosed {x : Path | ∃ t ∈ Icc (0:ℝ≥0) a, x t = 0} := by
  have h := (ContinuousMap.isOpen_setOfPred_mapsTo (X := ℝ≥0) (Y := ℝ) (isCompact_Icc (a := (0:ℝ≥0)) (b := a))
    (isOpen_compl_singleton (x := (0:ℝ)))).isClosed_compl
  convert h using 1
  ext x
  simp [MapsTo]

lemma hitZero_le_iff {x : Path} (hne : {t | x t = 0}.Nonempty) (a : ℝ≥0) :
    hitZero x ≤ a ↔ ∃ t ∈ Icc (0:ℝ≥0) a, x t = 0 := by
  have hcl : IsClosed {t | x t = 0} := isClosed_eq x.continuous continuous_const
  constructor
  · intro h
    exact ⟨hitZero x, ⟨zero_le, h⟩, hcl.csInf_mem hne (OrderBot.bddBelow _)⟩
  · rintro ⟨t, ht, e⟩
    exact (csInf_le (OrderBot.bddBelow _) (show t ∈ {t | x t = 0} from e)).trans ht.2

lemma meas_hitZero : Measurable fun x : Path => hitZero x := by
  refine measurable_of_Iic fun a => ?_
  have e : (fun x : Path => hitZero x) ⁻¹' Iic a
      = (⋃ n : ℕ, {x : Path | ∃ t ∈ Icc (0:ℝ≥0) n, x t = 0})ᶜ ∪ {x : Path | ∃ t ∈ Icc (0:ℝ≥0) a, x t = 0} := by
    ext x
    by_cases hne : {t | x t = 0}.Nonempty
    · have h1 : x ∈ ⋃ n : ℕ, {x : Path | ∃ t ∈ Icc (0:ℝ≥0) n, x t = 0} := by
        obtain ⟨t, ht⟩ := hne
        obtain ⟨n, hn⟩ := exists_nat_ge t
        exact mem_iUnion.2 ⟨n, t, ⟨zero_le, hn⟩, ht⟩
      simp only [mem_preimage, mem_Iic, mem_union, mem_compl_iff, h1, not_true_eq_false, false_or]
      exact hitZero_le_iff hne a
    · have h1 : x ∉ ⋃ n : ℕ, {x : Path | ∃ t ∈ Icc (0:ℝ≥0) n, x t = 0} := by
        intro h
        obtain ⟨n, t, _, ht⟩ := mem_iUnion.1 h
        exact hne ⟨t, ht⟩
      have h2 : hitZero x = 0 := by
        unfold hitZero
        rw [not_nonempty_iff_eq_empty.1 hne]
        simp
      simp only [mem_preimage, mem_Iic, mem_union, mem_compl_iff, h1, not_false_eq_true, true_or, h2, zero_le]
  rw [e]
  exact (MeasurableSet.iUnion fun n : ℕ => (zeros_closed n).measurableSet).compl.union (zeros_closed a).measurableSet

/-- A path from a positive point without zero up to time `t` stays positive up to `t`, and conversely. -/
lemma alive_iff_no_zero {x : ℝ} (hx : 0 < x) {ω : Path} (h0 : ω 0 = 0) (t : ℝ≥0) :
    ω ∈ alive x t ↔ ¬ ∃ s ∈ Icc (0:ℝ≥0) t, shiftp x ω s = 0 := by
  constructor
  · rintro h ⟨s, hs, e⟩
    exact (h s hs).ne' e
  · intro h s hs
    refine lt_of_not_ge fun hle => h ?_
    have := intermediate_value_Icc' (zero_le : (0:ℝ≥0) ≤ s) (shiftp x ω).continuous.continuousOn
    obtain ⟨r, hr, er⟩ := this ⟨show shiftp x ω s ≤ 0 from hle, by simp [h0, hx.le]⟩
    exact ⟨r, ⟨hr.1, hr.2.trans hs.2⟩, er⟩

lemma ae_hits_zero {x : ℝ} (hx : 0 < x) : ∀ᵐ ω ∂wiener, {t | shiftp x ω t = 0}.Nonempty := by
  have h : ∀ᵐ ω ∂wiener, ¬ ∀ n : ℕ, ω ∈ alive x ((n:ℝ≥0) + 1) := by
    rw [ae_iff]
    simp only [not_not]
    refine le_antisymm (ge_of_tendsto' (tendsto_sqrt_inv (2 * x)) fun n => ?_) zero_le
    have hn : ((n:ℝ≥0) + 1) ≠ 0 := by positivity
    exact (measure_mono fun ω hω => by exact hω n).trans (alive_le hx hn)
  filter_upwards [h, zero_ae] with ω hω h0
  rw [not_forall] at hω
  obtain ⟨n, hn⟩ := hω
  rw [alive_iff_no_zero hx h0, not_not] at hn
  obtain ⟨s, _, e⟩ := hn
  exact ⟨s, e⟩

lemma hit_law {x : ℝ} (hx : 0 < x) {H : ℝ≥0 → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω, H (hitZero (shiftp x ω)) ∂wiener
      = ∫⁻ q in Ioi (0:ℝ), ENNReal.ofReal (u q.toNNReal x) * H q.toNNReal := by
  have hhm : Measurable fun ω : Path => ((hitZero (shiftp x ω) : ℝ≥0) : ℝ) :=
    measurable_coe_nnreal_real.comp (meas_hitZero.comp (meas_shiftp x))
  have hum : Measurable fun q : ℝ => ENNReal.ofReal (u q.toNNReal x) :=
    ENNReal.measurable_ofReal.comp (measurable_u.comp (f := fun q : ℝ => (q.toNNReal, x))
      (measurable_real_toNNReal.prodMk measurable_const))
  have e : wiener.map (fun ω : Path => ((hitZero (shiftp x ω) : ℝ≥0) : ℝ))
      = (volume.restrict (Ioi (0:ℝ))).withDensity fun q => ENNReal.ofReal (u q.toNNReal x) := by
    have : IsFiniteMeasure (wiener.map fun ω : Path => ((hitZero (shiftp x ω) : ℝ≥0) : ℝ)) := by
      infer_instance
    refine Measure.ext_of_Iic _ _ fun a => ?_
    rw [Measure.map_apply hhm measurableSet_Iic, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
    by_cases ha : 0 ≤ a
    · have hset : (fun ω : Path => ((hitZero (shiftp x ω) : ℝ≥0) : ℝ)) ⁻¹' Iic a
          =ᵐ[wiener] ((alive x a.toNNReal)ᶜ : Set Path) := by
        refine Filter.eventuallyEq_set.2 ?_
        filter_upwards [ae_hits_zero hx, zero_ae] with ω hne h0
        rw [mem_preimage, mem_Iic, mem_compl_iff, alive_iff_no_zero hx h0, not_not, ← hitZero_le_iff hne,
          Real.le_toNNReal_iff_coe_le ha]
      rw [measure_congr hset, hit_mass hx, Real.coe_toNNReal a ha]
    · have ha' : a < 0 := not_le.1 ha
      have hset : (fun ω : Path => ((hitZero (shiftp x ω) : ℝ≥0) : ℝ)) ⁻¹' Iic a = ∅ := by
        refine eq_empty_of_forall_notMem fun ω hω => ?_
        exact ha ((NNReal.coe_nonneg _).trans hω)
      rw [hset, measure_empty, Ioc_eq_empty (not_lt.2 ha'.le), Measure.restrict_empty, lintegral_zero_measure]
  have hH' : Measurable fun q : ℝ => H q.toNNReal := hH.comp measurable_real_toNNReal
  have h1 : ∫⁻ ω, H (hitZero (shiftp x ω)) ∂wiener
      = ∫⁻ q, H q.toNNReal ∂wiener.map (fun ω : Path => ((hitZero (shiftp x ω) : ℝ≥0) : ℝ)) := by
    rw [lintegral_map hH' hhm]
    simp only [Real.toNNReal_coe]
  rw [h1, e, lintegral_withDensity_eq_lintegral_mul _ hum hH']
  rfl

/-! ## Openness of survival -/

lemma isOpen_alive (b : ℝ) : IsOpen {p : ℝ≥0 × Path | p.2 ∈ alive b p.1} := by
  have e : {p : ℝ≥0 × Path | p.2 ∈ alive b p.1} = {p | ∀ θ ∈ Icc (0:ℝ≥0) 1, 0 < b + p.2 (θ * p.1)} := by
    ext p
    constructor
    · intro h θ hθ
      exact h _ ⟨zero_le, mul_le_of_le_one_left zero_le hθ.2⟩
    · intro h s hs
      by_cases h0 : p.1 = 0
      · have hs0 : s = 0 := le_antisymm (h0 ▸ hs.2) zero_le
        have := h 0 ⟨le_rfl, zero_le_one⟩
        rwa [zero_mul, ← hs0] at this
      · have := h (s / p.1) ⟨zero_le, div_le_one_of_le₀ hs.2 zero_le⟩
        rwa [div_mul_cancel₀ s h0] at this
  rw [e, isOpen_iff_mem_nhds]
  intro p hp
  have hc : Continuous fun q : (ℝ≥0 × Path) × ℝ≥0 => b + q.1.2 (q.2 * q.1.1) :=
    continuous_const.add (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_snd.mul (continuous_fst.comp continuous_fst))))
  refine (isCompact_Icc (a := (0:ℝ≥0)) (b := 1)).eventually_forall_of_forall_eventually
    (x₀ := p) (P := fun q θ => 0 < b + q.2 (θ * q.1)) fun θ hθ => ?_
  exact continuousAt_const.eventually_lt hc.continuousAt (hp θ hθ)

/-! ## The grid -/

def lo_ (N k : ℕ) : ℝ≥0 := k / 2 ^ N

def hi_ (N k : ℕ) : ℝ≥0 := (k + 1) / 2 ^ N

def cidx (N : ℕ) (r : ℝ≥0) : ℕ := ⌈r * 2 ^ N⌉₊ - 1

lemma cell_iff (N k : ℕ) (r : ℝ≥0) (hr : 0 < r) : (lo_ N k < r ∧ r ≤ hi_ N k) ↔ cidx N r = k := by
  have h2 : (0:ℝ≥0) < 2 ^ N := by positivity
  have hc : ⌈r * 2 ^ N⌉₊ ≠ 0 := (Nat.ceil_pos.2 (mul_pos hr h2)).ne'
  have e : ⌈r * 2 ^ N⌉₊ = k + 1 ↔ (k:ℝ≥0) < r * 2 ^ N ∧ r * 2 ^ N ≤ (k:ℝ≥0) + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k)]
    simp
  unfold lo_ hi_ cidx
  rw [div_lt_iff₀ h2, le_div_iff₀ h2, ← e]
  omega

lemma cell (N : ℕ) {r : ℝ≥0} (hr : 0 < r) : lo_ N (cidx N r) < r ∧ r ≤ hi_ N (cidx N r) :=
  (cell_iff N _ r hr).2 rfl

lemma hi_eq (N k : ℕ) : hi_ N k = lo_ N k + (1 / 2) ^ N := by
  unfold hi_ lo_
  rw [add_div, one_div_pow]

lemma tendsto_half : Tendsto (fun N : ℕ => ((1:ℝ≥0) / 2) ^ N) atTop (𝓝 0) :=
  NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)

lemma tendsto_hi {r : ℝ≥0} (hr : 0 < r) : Tendsto (fun N => hi_ N (cidx N r)) atTop (𝓝 r) := by
  have h : Tendsto (fun N : ℕ => r + ((1:ℝ≥0) / 2) ^ N) atTop (𝓝 r) := by
    simpa using tendsto_half.const_add r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun N => (cell N hr).2) fun N => ?_
  show hi_ N (cidx N r) ≤ r + (1 / 2) ^ N
  rw [hi_eq]
  gcongr
  exact (cell N hr).1.le

lemma tendsto_lo {r : ℝ≥0} (hr : 0 < r) : Tendsto (fun N => lo_ N (cidx N r)) atTop (𝓝 r) := by
  have h := (tendsto_hi hr).sub tendsto_half
  rw [tsub_zero] at h
  refine h.congr fun N => ?_
  rw [hi_eq, add_tsub_cancel_right]

/-! ## The limit -/

lemma u_le_inv {t : ℝ≥0} (ht : t ≠ 0) {x : ℝ} (hx : 0 ≤ x) : u t x ≤ (t:ℝ)⁻¹ := by
  have ht0 : (0:ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
  have h1 : x * g t x ≤ 1 := by
    have hst : 0 < √(t:ℝ) := Real.sqrt_pos.2 ht0
    have h2 : x / √t ≤ Real.exp (x ^ 2 / (2 * t)) := by
      have h3 := Real.add_one_le_exp (x ^ 2 / (2 * (t:ℝ)))
      have h4 : (x / √t) ^ 2 = x ^ 2 / t := by rw [div_pow, Real.sq_sqrt ht0.le]
      have h5 : x ^ 2 / (2 * (t:ℝ)) = (x / √t) ^ 2 / 2 := by rw [h4]; field_simp
      nlinarith [sq_nonneg (x / √t - 1)]
    have h6 : x * Real.exp (-x ^ 2 / (2 * t)) ≤ √t := by
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      rw [div_le_iff₀ hst] at h2
      linarith
    have h7 : √(t:ℝ) ≤ √(2 * π * t) := by
      refine Real.sqrt_le_sqrt (le_mul_of_one_le_left ht0.le ?_)
      have := Real.two_le_pi
      linarith
    have h8 : 0 < √(2 * π * t) := hst.trans_le h7
    rw [g_eq, mul_left_comm, inv_mul_le_iff₀ h8, mul_one]
    exact h6.trans h7
  unfold u
  rw [div_mul_eq_mul_div, div_le_iff₀ ht0, inv_mul_cancel₀ ht0.ne']
  exact h1

lemma continuousAt_u {t : ℝ≥0} (ht : t ≠ 0) (x : ℝ) : ContinuousAt (fun p : ℝ≥0 × ℝ => u p.1 p.2) (t, x) := by
  have ht0 : (0:ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
  have e : (fun p : ℝ≥0 × ℝ => u p.1 p.2)
      = fun p => p.2 / (p.1:ℝ) * ((√(2 * π * p.1))⁻¹ * Real.exp (-p.2 ^ 2 / (2 * p.1))) := by
    funext p
    unfold u
    rw [g_eq]
  rw [e]
  have h1 : ContinuousAt (fun p : ℝ≥0 × ℝ => (p.1:ℝ)) (t, x) :=
    (NNReal.continuous_coe.comp continuous_fst).continuousAt
  have h2 : ContinuousAt (fun p : ℝ≥0 × ℝ => p.2) (t, x) := continuous_snd.continuousAt
  refine (h2.div h1 ht0.ne').mul (((h1.const_mul _).sqrt.inv₀ ?_).mul ((h2.pow 2).neg.div (h1.const_mul 2) ?_).rexp)
  · exact (Real.sqrt_pos.2 (mul_pos Real.two_pi_pos ht0)).ne'
  · exact (mul_pos two_pos ht0).ne'

/-- The expectation over the motion after the last visit. -/
def Ha {m n : ℕ} (s : Fin n → ℝ≥0) (F : ℝ≥0 × (Fin (m + 1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞) (l : ℝ≥0)
    (x : Fin (m + 1) → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, F (l, x, fun j => ‖W ω (s j)‖) ∂W3

lemma meas_Ha {α : Type*} [MeasurableSpace α] {m n : ℕ} (s : Fin n → ℝ≥0)
    {F : ℝ≥0 × (Fin (m + 1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) {l : α → ℝ≥0}
    {x : α → Fin (m + 1) → ℝ} (hl : Measurable l) (hx : Measurable x) : Measurable fun a => Ha s F (l a) (x a) := by
  have h : Measurable fun q : α × Om => F (l q.1, x q.1, fun j => ‖W q.2 (s j)‖) :=
    hF.comp ((hl.comp measurable_fst).prodMk ((hx.comp measurable_fst).prodMk
      (measurable_pi_iff.2 fun j => ((meas_W _).comp measurable_snd).norm)))
  exact Measurable.lintegral_prod_right' (ν := W3) h

lemma tau_le {m : ℕ} (e : Fin (m + 1) → ℝ≥0) (i : Fin (m + 1)) : ∑ j ∈ Finset.Iic i, e j ≤ ∑ j, e j :=
  Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The limit side of the grid, as the motion on the line killed at zero up to its hitting time. -/
lemma limit_side {m n : ℕ} (e : Fin (m + 1) → ℝ≥0) {b : ℝ} (hb : 0 < b) (s : Fin n → ℝ≥0)
    {F : ℝ≥0 × (Fin (m + 1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (hF0 : ∀ z, F z ≠ 0 → ∑ i, e i < z.1) :
    ∫⁻ r in Ioi (0:ℝ), (Ioi (∑ i, e i)).indicator (fun l => ∫⁻ ω, (alive b (∑ i, e i)).indicator (fun ω =>
        ENNReal.ofReal (u (l - ∑ i, e i) (b + ω (∑ i, e i)))
          * Ha s F l (fun i => b + ω (∑ j ∈ Finset.Iic i, e j))) ω ∂wiener) r.toNNReal
      = ∫⁻ ω, Ha s F (hitZero (shiftp b ω)) (fun i => b + ω (∑ j ∈ Finset.Iic i, e j)) ∂wiener := by
  set M := ∑ i, e i with hM
  set X : Path → Fin (m + 1) → ℝ := fun ω i => b + ω (∑ j ∈ Finset.Iic i, e j) with hX
  have hXm : Measurable X := measurable_pi_iff.2 fun i => (meas_ev _).const_add b
  have hH0 : ∀ l x, l ≤ M → Ha s F l x = 0 := by
    intro l x hl
    unfold Ha
    refine (lintegral_congr fun ω => ?_).trans lintegral_zero
    by_contra h
    exact (not_lt.2 hl) (hF0 _ h)
  have htau : ∀ i, ∑ j ∈ Finset.Iic i, e j ≤ M := fun i => tau_le e i
  have hMr : ∀ r : ℝ, M < r.toNNReal ↔ (M:ℝ) < r := fun r => Real.lt_toNNReal_iff_coe_lt
  -- the right side, by the Markov property at time `M`
  set G : Path × Path → ℝ≥0∞ := fun q => (alive b M).indicator (fun a =>
    Ha s F (M + hitZero (shiftp (b + a M) q.2)) (X a)) q.1 with hG
  have hGm : Measurable G := by
    have h1 : Measurable fun q : Path × Path => shiftp (b + q.1 M) q.2 :=
      meas_path fun t => (((meas_ev M).comp measurable_fst).const_add b).add ((meas_ev t).comp measurable_snd)
    have h2 : Measurable fun q : Path × Path => Ha s F (M + hitZero (shiftp (b + q.1 M) q.2)) (X q.1) :=
      meas_Ha s hF (measurable_const.add (meas_hitZero.comp h1)) (hXm.comp measurable_fst)
    have e' : G = (Prod.fst ⁻¹' alive b M).indicator
        (fun q : Path × Path => Ha s F (M + hitZero (shiftp (b + q.1 M) q.2)) (X q.1)) := by
      funext q
      rfl
    rw [e']
    exact h2.indicator ((meas_alive b M).preimage measurable_fst)
  have hsplit : ∀ᵐ ω ∂wiener, Ha s F (hitZero (shiftp b ω)) (X ω) = G (stp M ω, shf M ω) := by
    filter_upwards [ae_hits_zero hb, zero_ae] with ω hne h0
    have hXs : X (stp M ω) = X ω := funext fun i => by
      simp only [hX, stp_apply, min_eq_left (htau i)]
    have hal : stp M ω ∈ alive b M ↔ ω ∈ alive b M := by
      constructor <;> intro h t ht <;> have := h t ht <;> simpa [stp_apply, min_eq_left ht.2] using this
    simp only [hG]
    by_cases ha : ω ∈ alive b M
    · rw [indicator_of_mem (hal.2 ha), hXs]
      have hsM : (stp M ω) M = ω M := by rw [stp_apply, min_self]
      rw [hsM]
      congr 1
      have hgt : ∀ t, shiftp b ω t = 0 → M < t := fun t ht =>
        lt_of_not_ge fun hle => (ha t ⟨zero_le, hle⟩).ne' ht
      have hsh : ∀ v, shiftp (b + ω M) (shf M ω) v = shiftp b ω (M + v) := fun v => by
        simp only [shiftp_apply, shf_apply]; ring
      have hne' : {v | shiftp (b + ω M) (shf M ω) v = 0}.Nonempty := by
        obtain ⟨t, ht⟩ := hne
        refine ⟨t - M, ?_⟩
        show shiftp (b + ω M) (shf M ω) (t - M) = 0
        rw [hsh, add_tsub_cancel_of_le (hgt t ht).le]
        exact ht
      have hcl : ∀ y : Path, IsClosed {t | y t = 0} := fun y => isClosed_eq y.continuous continuous_const
      have h1 : shiftp b ω (hitZero (shiftp b ω)) = 0 := (hcl _).csInf_mem hne (OrderBot.bddBelow _)
      have h2 : shiftp (b + ω M) (shf M ω) (hitZero (shiftp (b + ω M) (shf M ω))) = 0 :=
        (hcl _).csInf_mem hne' (OrderBot.bddBelow _)
      refine le_antisymm ?_ ?_
      · rw [hsh] at h2
        exact csInf_le (OrderBot.bddBelow _) h2
      · have h3 := hgt _ h1
        have h4 : hitZero (shiftp (b + ω M) (shf M ω)) ≤ hitZero (shiftp b ω) - M := by
          refine csInf_le (OrderBot.bddBelow _) ?_
          show shiftp (b + ω M) (shf M ω) (hitZero (shiftp b ω) - M) = 0
          rw [hsh, add_tsub_cancel_of_le h3.le]
          exact h1
        calc M + hitZero (shiftp (b + ω M) (shf M ω)) ≤ M + (hitZero (shiftp b ω) - M) := by gcongr
          _ = hitZero (shiftp b ω) := add_tsub_cancel_of_le h3.le
    · rw [indicator_of_notMem (mt hal.1 ha)]
      refine hH0 _ _ ?_
      rw [alive_iff_no_zero hb h0, not_not] at ha
      exact (hitZero_le_iff hne M).2 ha
  have hR : ∫⁻ ω, Ha s F (hitZero (shiftp b ω)) (X ω) ∂wiener
      = ∫⁻ ω, (alive b M).indicator (fun ω => ∫⁻ r in Ioi (0:ℝ), (Ioi M).indicator (fun l =>
          ENNReal.ofReal (u (l - M) (b + ω M)) * Ha s F l (X ω)) r.toNNReal) ω ∂wiener := by
    rw [lintegral_congr_ae hsplit, markov M hGm]
    refine lintegral_congr fun ω => ?_
    have hXs : X (stp M ω) = X ω := funext fun i => by
      simp only [hX, stp_apply, min_eq_left (htau i)]
    have hal : stp M ω ∈ alive b M ↔ ω ∈ alive b M := by
      constructor <;> intro h t ht <;> have := h t ht <;> simpa [stp_apply, min_eq_left ht.2] using this
    have hsM : (stp M ω) M = ω M := by rw [stp_apply, min_self]
    simp only [hG]
    by_cases ha : ω ∈ alive b M
    swap
    · simp only [indicator_of_notMem (mt hal.1 ha), indicator_of_notMem ha, lintegral_zero]
    simp only [indicator_of_mem (hal.2 ha), indicator_of_mem ha, hXs, hsM]
    have hpos : 0 < b + ω M := ha M ⟨zero_le, le_rfl⟩
    have hHm : Measurable fun q : ℝ≥0 => Ha s F (M + q) (X ω) :=
      meas_Ha s hF (measurable_const.add measurable_id) measurable_const
    rw [hit_law hpos hHm]
    -- shift the time variable
    have hshift := (measurePreserving_sub_right (volume : Measure ℝ) (M:ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.subRight (M:ℝ)).measurableEmbedding
      (fun q => ENNReal.ofReal (u q.toNNReal (b + ω M)) * Ha s F (M + q.toNNReal) (X ω)) (Ioi (0:ℝ))
    have hpre : (fun r => r - (M:ℝ)) ⁻¹' Ioi (0:ℝ) = Ioi (M:ℝ) := by
      ext r
      simp only [mem_preimage, mem_Ioi, sub_pos]
    rw [← hshift, hpre]
    have hsub : Ioi (M:ℝ) ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi M.coe_nonneg
    have hind : ∀ r : ℝ, (Ioi M).indicator (fun l => ENNReal.ofReal (u (l - M) (b + ω M)) * Ha s F l (X ω)) r.toNNReal
        = (Ioi (M:ℝ)).indicator (fun r => ENNReal.ofReal (u (r.toNNReal - M) (b + ω M)) * Ha s F r.toNNReal (X ω)) r := by
      intro r
      by_cases hr : (M:ℝ) < r
      · rw [indicator_of_mem (s := Ioi M) ((hMr r).2 hr), indicator_of_mem (s := Ioi (M:ℝ)) hr]
      · rw [indicator_of_notMem (s := Ioi M) (mt (hMr r).1 hr), indicator_of_notMem (s := Ioi (M:ℝ)) hr]
    simp only [hind]
    rw [setLIntegral_indicator measurableSet_Ioi, inter_eq_left.2 hsub]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : 0 ≤ r := M.coe_nonneg.trans (le_of_lt hr)
    have hMr' : M ≤ r.toNNReal := ((hMr r).2 hr).le
    have e1 : (r - (M:ℝ)).toNNReal = r.toNNReal - M := by
      have h : r - (M:ℝ) = ((r.toNNReal - M : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_sub hMr', Real.coe_toNNReal r hr0]
      rw [h, Real.toNNReal_coe]
    simp only [e1, add_tsub_cancel_of_le hMr']
  rw [hR]
  -- swap the two integrals
  set Φ : ℝ × Path → ℝ≥0∞ := fun q => (alive b M).indicator (fun ω => (Ioi M).indicator (fun l =>
    ENNReal.ofReal (u (l - M) (b + ω M)) * Ha s F l (X ω)) q.1.toNNReal) q.2 with hΦ
  have hΦm : Measurable Φ := by
    have h1 : Measurable fun q : ℝ × Path =>
        ENNReal.ofReal (u (q.1.toNNReal - M) (b + q.2 M)) * Ha s F q.1.toNNReal (X q.2) := by
      refine (ENNReal.measurable_ofReal.comp ?_).mul
        (meas_Ha s hF (measurable_real_toNNReal.comp measurable_fst) (hXm.comp measurable_snd))
      exact measurable_u.comp (f := fun q : ℝ × Path => (q.1.toNNReal - M, b + q.2 M))
        (((measurable_real_toNNReal.comp measurable_fst).sub_const M).prodMk
          (((meas_ev M).comp measurable_snd).const_add b))
    have e' : Φ = (Prod.snd ⁻¹' alive b M).indicator (((fun q : ℝ × Path => q.1.toNNReal) ⁻¹' Ioi M).indicator
        fun q => ENNReal.ofReal (u (q.1.toNNReal - M) (b + q.2 M)) * Ha s F q.1.toNNReal (X q.2)) := by
      funext q
      rfl
    rw [e']
    exact (h1.indicator (measurableSet_Ioi.preimage (measurable_real_toNNReal.comp measurable_fst))).indicator
      ((meas_alive b M).preimage measurable_snd)
  have hL : ∀ r : ℝ, (Ioi M).indicator (fun l => ∫⁻ ω, (alive b M).indicator (fun ω =>
        ENNReal.ofReal (u (l - M) (b + ω M)) * Ha s F l (X ω)) ω ∂wiener) r.toNNReal
      = ∫⁻ ω, Φ (r, ω) ∂wiener := by
    intro r
    by_cases hr : r.toNNReal ∈ Ioi M
    · rw [indicator_of_mem hr]
      refine lintegral_congr fun ω => ?_
      simp only [hΦ]
      by_cases ha : ω ∈ alive b M
      · rw [indicator_of_mem ha, indicator_of_mem ha, indicator_of_mem hr]
      · rw [indicator_of_notMem ha, indicator_of_notMem ha]
    · rw [indicator_of_notMem hr]
      refine (lintegral_zero.symm).trans (lintegral_congr fun ω => ?_)
      simp only [hΦ]
      by_cases ha : ω ∈ alive b M
      · rw [indicator_of_mem ha, indicator_of_notMem hr]
      · rw [indicator_of_notMem ha]
  have hR' : ∀ ω : Path, (alive b M).indicator (fun ω => ∫⁻ r in Ioi (0:ℝ), (Ioi M).indicator (fun l =>
        ENNReal.ofReal (u (l - M) (b + ω M)) * Ha s F l (X ω)) r.toNNReal) ω
      = ∫⁻ r in Ioi (0:ℝ), Φ (r, ω) := by
    intro ω
    by_cases ha : ω ∈ alive b M
    · rw [indicator_of_mem ha]
      refine lintegral_congr fun r => ?_
      simp only [hΦ, indicator_of_mem ha]
    · simp only [hΦ, indicator_of_notMem ha, lintegral_zero]
  show ∫⁻ r in Ioi (0:ℝ), (Ioi M).indicator (fun l => ∫⁻ ω, (alive b M).indicator (fun ω =>
      ENNReal.ofReal (u (l - M) (b + ω M)) * Ha s F l (X ω)) ω ∂wiener) r.toNNReal = _
  simp only [hL, hR']
  exact lintegral_lintegral_swap (f := fun r ω => Φ (r, ω)) hΦm.aemeasurable

/-- The law of the values at fixed times before and after the last visit of `b`, for test functions vanishing when the
last visit is near the times before it or far away. -/
theorem grid_limit {m n : ℕ} (e : Fin (m + 1) → ℝ≥0) (he : ∀ i, e i ≠ 0) {b : ℝ} (hb : 0 < b)
    (s : Fin n → ℝ≥0) (hs : StrictMono s) (hs0 : ∀ i, 0 < s i) {ε T : ℝ≥0} (hε : 0 < ε)
    (F : ℝ≥0 × (Fin (m + 1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞) (hF : Continuous F) (hF1 : ∀ z, F z ≤ 1)
    (hF0 : ∀ z, F z ≠ 0 → ∑ i, e i + ε < z.1 ∧ z.1 < T) :
    ∫⁻ ω, F (lastVisit (rpath 0 ω) b, fun i => rpath 0 ω (lastVisit (rpath 0 ω) b - ∑ j ∈ Finset.Iic i, e j),
        fun j => rpath 0 ω (lastVisit (rpath 0 ω) b + s j) - b) ∂W3
      = ∫⁻ ω, Ha s F (hitZero (shiftp b ω)) (fun i => b + ω (∑ j ∈ Finset.Iic i, e j)) ∂wiener := by
  set M := ∑ i, e i with hM
  have hFm : Measurable F := hF.measurable
  -- times after the last visit
  obtain ⟨δ0, hδ0, hδs⟩ : ∃ δ0 : ℝ≥0, 0 < δ0 ∧ ∀ j, δ0 < s j := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact ⟨1, one_pos, fun j => absurd j.2 (by omega)⟩
    · refine ⟨s ⟨0, h⟩ / 2, half_pos (hs0 _), fun j => ?_⟩
      exact (NNReal.half_lt_self (hs0 _).ne').trans_le (hs.monotone (Fin.le_def.2 (Nat.zero_le _)))
  set p : Fin n → ℝ≥0 := fun j => s j - δ0 with hp
  obtain ⟨dp, hdp, hsum⟩ := increments n p (fun i j hij => tsub_lt_tsub_right_of_le (hδs i).le (hs hij))
    (fun j => tsub_pos_of_lt (hδs j))
  set Fk : ℕ → ℕ → (Fin (m + 1) → ℝ) × (Fin n → ℝ) → ℝ≥0∞ := fun N k z => F (hi_ N k, z) with hFk
  set I : ℕ → Finset ℕ := fun N => (Finset.range (⌈T * 2 ^ N⌉₊ + 1)).filter fun k => M < lo_ N k with hI
  -- outside the index set the value at the right end vanishes
  have houtside : ∀ N k, ((1:ℝ≥0) / 2) ^ N < ε → k ∉ I N → ∀ z, F (hi_ N k, z) = 0 := by
    intro N k hN hk z
    by_contra h
    obtain ⟨h1, h2⟩ := hF0 _ h
    simp only at h1 h2
    refine hk (Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ?_⟩)
    · have h3 : lo_ N k < T := lt_of_le_of_lt (by rw [hi_eq]; exact le_self_add) h2
      unfold lo_ at h3
      rw [div_lt_iff₀ (by positivity)] at h3
      have h4 : (k:ℝ≥0) < (⌈T * 2 ^ N⌉₊ : ℝ≥0) := h3.trans_le (Nat.le_ceil _)
      exact (Nat.cast_lt.1 h4).trans (Nat.lt_succ_self _)
    · rw [hi_eq] at h1
      exact lt_of_add_lt_add_right (lt_of_le_of_lt (by gcongr : M + (1 / 2) ^ N ≤ M + ε) h1)
  set L : Om → ℝ≥0 := fun ω => lastVisit (rpath 0 ω) b with hL
  set FN : ℕ → Om → ℝ≥0∞ := fun N ω => F (hi_ N (cidx N (L ω)),
    fun i => rpath 0 ω (lo_ N (cidx N (L ω)) - ∑ j ∈ Finset.Iic i, e j),
    fun j => rpath 0 ω (hi_ N (cidx N (L ω)) + s j) - b) with hFN
  set Sm : ℕ → ℕ → Om → ℝ≥0∞ := fun N k ω => (lastIn b (lo_ N k) (hi_ N k)).indicator (fun y : Path =>
    Fk N k (fun i => y (lo_ N k - ∑ j ∈ Finset.Iic i, e j), fun j => y (hi_ N k + δ0 + p j) - b)) (rpath 0 ω) with hSm
  have hSmm : ∀ N k, Measurable (Sm N k) := by
    intro N k
    have h1 : Measurable fun y : Path => Fk N k
        (fun i => y (lo_ N k - ∑ j ∈ Finset.Iic i, e j), fun j => y (hi_ N k + δ0 + p j) - b) :=
      hFm.comp (measurable_const.prodMk ((measurable_pi_iff.2 fun i => meas_ev _).prodMk
        (measurable_pi_iff.2 fun j => (meas_ev _).sub_const b)))
    exact (h1.indicator (meas_lastIn _ _ _)).comp (meas_rpath 0)
  have hsmall : ∀ᶠ N : ℕ in atTop, ((1:ℝ≥0) / 2) ^ N < ε := tendsto_half.eventually_lt_const hε
  have htime : ∀ N k j, hi_ N k + δ0 + p j = hi_ N k + s j := fun N k j => by
    rw [hp, add_assoc, add_tsub_cancel_of_le (hδs j).le]
  have hsumI : ∀ N, ((1:ℝ≥0) / 2) ^ N < ε → ∀ᵐ ω ∂W3, FN N ω = ∑ k ∈ I N, Sm N k ω := by
    intro N hN
    filter_upwards [ae_visits hb, W_zero_ae] with ω hv h0
    have h00 : rpath 0 ω 0 = 0 := by simp [h0]
    have hLpos : 0 < L ω := lastVisit_pos hb h00 hv.1 hv.2
    have hterm : ∀ k, Sm N k ω = if k = cidx N (L ω) then FN N ω else 0 := by
      intro k
      have hmem : rpath 0 ω ∈ lastIn b (lo_ N k) (hi_ N k) ↔ k = cidx N (L ω) := by
        rw [mem_lastIn_iff hv.1 hv.2, cell_iff N k _ hLpos, eq_comm]
      simp only [hSm]
      split_ifs with h
      · rw [indicator_of_mem (hmem.2 h)]
        simp only [hFN, hFk, htime, ← h]
      · rw [indicator_of_notMem (mt hmem.1 h)]
    simp only [hterm, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact houtside N _ hN h _
  -- the grid identity on each cell
  set Jk : ℕ → ℕ → ℝ → ℝ≥0∞ := fun N k r => Jg m n e p b (Fk N k) (lo_ N k) (hi_ N k + δ0) r.toNNReal with hJk
  have hJm : ∀ N k, Measurable (Jk N k) := by
    intro N k
    have h1 : Measurable fun q : ℝ × Path => Qv p (fun z => Fk N k
        (fun i => b + q.2 (∑ j ∈ Finset.Iic i, e j + (q.1.toNNReal - lo_ N k)), z))
        (hi_ N k + δ0 - q.1.toNNReal) := by
      have h2 : Measurable fun q : ℝ × Path => fun i : Fin (m + 1) =>
          b + q.2 (∑ j ∈ Finset.Iic i, e j + (q.1.toNNReal - lo_ N k)) := by
        refine measurable_pi_iff.2 fun i => Measurable.const_add ?_ b
        have ht : Measurable fun q : ℝ × Path => ∑ j ∈ Finset.Iic i, e j + (q.1.toNNReal - lo_ N k) :=
          measurable_const.add ((measurable_real_toNNReal.comp measurable_fst).sub_const _)
        exact (continuous_eval.measurable : Measurable fun z : Path × ℝ≥0 => z.1 z.2).comp
          (measurable_snd.prodMk ht)
      exact meas_Qv p (α := ℝ × Path)
        (Φ := fun a => Fk N k (fun i => b + a.1.2 (∑ j ∈ Finset.Iic i, e j + (a.1.1.toNNReal - lo_ N k)), a.2))
        (hFm.comp (measurable_const.prodMk ((h2.comp measurable_fst).prodMk measurable_snd)))
        (measurable_const.sub (measurable_real_toNNReal.comp measurable_fst))
    have h3 : Measurable fun q : ℝ × Path => (alive b (M + (q.1.toNNReal - lo_ N k))).indicator (fun ω =>
        ENNReal.ofReal (u (lo_ N k - M) (b + ω (M + (q.1.toNNReal - lo_ N k))))
          * Qv p (fun z => Fk N k (fun i => b + ω (∑ j ∈ Finset.Iic i, e j + (q.1.toNNReal - lo_ N k)), z))
            (hi_ N k + δ0 - q.1.toNNReal)) q.2 := by
      have ht : Measurable fun q : ℝ × Path => M + (q.1.toNNReal - lo_ N k) :=
        measurable_const.add ((measurable_real_toNNReal.comp measurable_fst).sub_const _)
      have hev : Measurable fun q : ℝ × Path => q.2 (M + (q.1.toNNReal - lo_ N k)) :=
        (continuous_eval.measurable : Measurable fun z : Path × ℝ≥0 => z.1 z.2).comp (measurable_snd.prodMk ht)
      have hset : MeasurableSet {q : ℝ × Path | q.2 ∈ alive b (M + (q.1.toNNReal - lo_ N k))} :=
        (isOpen_alive b).measurableSet.preimage (ht.prodMk measurable_snd)
      have h4 : Measurable fun q : ℝ × Path =>
          ENNReal.ofReal (u (lo_ N k - M) (b + q.2 (M + (q.1.toNNReal - lo_ N k)))) :=
        ENNReal.measurable_ofReal.comp (measurable_u.comp
          (f := fun q : ℝ × Path => (lo_ N k - M, b + q.2 (M + (q.1.toNNReal - lo_ N k))))
          (measurable_const.prodMk (hev.const_add b)))
      exact (h4.mul h1).indicator hset
    exact Measurable.lintegral_prod_right' (ν := wiener) h3
  have hgrid : ∀ N, ∀ k ∈ I N, ∫⁻ ω, Sm N k ω ∂W3 = ∫⁻ r in Ioc (lo_ N k : ℝ) (hi_ N k), Jk N k r := by
    intro N k hk
    have hMk : M < lo_ N k := (Finset.mem_filter.1 hk).2
    have hlh : lo_ N k ≤ hi_ N k := by rw [hi_eq]; exact le_self_add
    exact grid e he hb hMk hlh (lt_add_of_pos_right _ hδ0) dp hdp p hsum
      (Φ := Fk N k) (hFm.comp measurable_prodMk_left) (fun z => hF1 _)
  set JN : ℕ → ℝ → ℝ≥0∞ := fun N r => ∑ k ∈ I N, (Ioc (lo_ N k : ℝ) (hi_ N k)).indicator (Jk N k) r with hJN
  have hJNm : ∀ N, Measurable (JN N) := fun N =>
    Finset.measurable_sum _ fun k _ => (hJm N k).indicator measurableSet_Ioc
  have hFNint : ∀ N, ((1:ℝ≥0) / 2) ^ N < ε → ∫⁻ ω, FN N ω ∂W3 = ∫⁻ r in Ioi (0:ℝ), JN N r := by
    intro N hN
    rw [lintegral_congr_ae (hsumI N hN), lintegral_finsetSum _ fun k _ => hSmm N k]
    simp only [hJN]
    rw [lintegral_finsetSum _ fun k _ => (hJm N k).indicator measurableSet_Ioc]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hsub : Ioc (lo_ N k : ℝ) (hi_ N k) ⊆ Ioi (0:ℝ) := fun r hr =>
      lt_of_le_of_lt (lo_ N k).coe_nonneg hr.1
    rw [hgrid N k hk, setLIntegral_indicator measurableSet_Ioc, inter_eq_left.2 hsub]
  -- the value of `JN` is that of the cell of `r`
  have hJNval : ∀ N, ((1:ℝ≥0) / 2) ^ N < ε → ∀ r : ℝ, 0 < r →
      JN N r = if cidx N r.toNNReal ∈ I N then Jk N (cidx N r.toNNReal) r else 0 := by
    intro N _ r hr
    have hr' : 0 < r.toNNReal := Real.toNNReal_pos.2 hr
    have hmem : ∀ k, r ∈ Ioc (lo_ N k : ℝ) (hi_ N k) ↔ k = cidx N r.toNNReal := by
      intro k
      rw [eq_comm, ← cell_iff N k _ hr', mem_Ioc, Real.lt_toNNReal_iff_coe_lt, Real.toNNReal_le_iff_le_coe]
    have hterm : ∀ k, (Ioc (lo_ N k : ℝ) (hi_ N k)).indicator (Jk N k) r
        = if k = cidx N r.toNNReal then Jk N (cidx N r.toNNReal) r else 0 := by
      intro k
      split_ifs with h
      · rw [indicator_of_mem ((hmem k).2 h), h]
      · rw [indicator_of_notMem (mt (hmem k).1 h)]
    simp only [hJN, hterm, Finset.sum_ite_eq']
  -- the limit of the left side
  have hlimL : Tendsto (fun N => ∫⁻ ω, FN N ω ∂W3) atTop (𝓝 (∫⁻ ω, F (L ω,
      fun i => rpath 0 ω (L ω - ∑ j ∈ Finset.Iic i, e j), fun j => rpath 0 ω (L ω + s j) - b) ∂W3)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun _ => 1) ?_ ?_ (by simp) ?_
    · filter_upwards [hsmall] with N hN
      exact (Finset.measurable_sum (I N) fun k _ => hSmm N k).aemeasurable.congr
        ((hsumI N hN).mono fun ω h => h.symm)
    · exact Eventually.of_forall fun N => Eventually.of_forall fun ω => hF1 _
    · filter_upwards [ae_visits hb, W_zero_ae] with ω hv h0
      have h00 : rpath 0 ω 0 = 0 := by simp [h0]
      have hLpos : 0 < L ω := lastVisit_pos hb h00 hv.1 hv.2
      have h1 := tendsto_hi hLpos
      have h2 := tendsto_lo hLpos
      refine (hF.tendsto _).comp (h1.prodMk_nhds (Filter.Tendsto.prodMk_nhds ?_ ?_))
      · exact tendsto_pi_nhds.2 fun i => ((rpath 0 ω).continuous.tendsto _).comp (h2.sub_const _)
      · exact tendsto_pi_nhds.2 fun j => (((rpath 0 ω).continuous.tendsto _).comp (h1.add_const _)).sub_const b
  -- the limit of the right side
  set J : ℝ → ℝ≥0∞ := fun r => (Ioi M).indicator (fun l => ∫⁻ ω, (alive b M).indicator (fun ω =>
    ENNReal.ofReal (u (l - M) (b + ω M)) * Ha s F l (fun i => b + ω (∑ j ∈ Finset.Iic i, e j))) ω ∂wiener)
    r.toNNReal with hJ
  have hbound : ∀ᶠ N : ℕ in atTop, ∀ r : ℝ, 0 < r →
      JN N r ≤ (Ioc (0:ℝ) T).indicator (fun _ => ENNReal.ofReal (2 / (ε:ℝ))) r := by
    have hsmall2 : ∀ᶠ N : ℕ in atTop, ((1:ℝ≥0) / 2) ^ N < ε / 2 := tendsto_half.eventually_lt_const (half_pos hε)
    filter_upwards [hsmall, hsmall2] with N hN hN2 r hr
    rw [hJNval N hN r hr]
    split_ifs with hk
    swap
    · exact zero_le
    set k := cidx N r.toNNReal with hkdef
    have hr' : 0 < r.toNNReal := Real.toNNReal_pos.2 hr
    by_cases hne : ∃ z, F (hi_ N k, z) ≠ 0
    swap
    · have h0 : Jk N k r = 0 := by
        have hz : ∀ z, F (hi_ N k, z) = 0 := fun z => not_not.1 fun h => hne ⟨z, h⟩
        simp only [hJk, Jg, Qv, hFk, hz, lintegral_zero, mul_zero, indicator_zero]
      rw [h0]
      exact zero_le
    obtain ⟨z, hz⟩ := hne
    obtain ⟨h1, h2⟩ := hF0 _ hz
    simp only at h1 h2
    have hrT : r ∈ Ioc (0:ℝ) T := by
      refine ⟨hr, ?_⟩
      have := (Real.toNNReal_le_iff_le_coe.1 (cell N hr').2)
      exact this.trans (NNReal.coe_le_coe.2 h2.le)
    rw [indicator_of_mem hrT]
    have hlo : M + ε / 2 < lo_ N k := by
      rw [hi_eq] at h1
      have h3 : M + ε / 2 + ε / 2 < lo_ N k + ε / 2 := by
        rw [add_assoc, add_halves]
        exact h1.trans_le (by gcongr)
      exact lt_of_add_lt_add_right h3
    have hlM : M ≤ lo_ N k := le_self_add.trans hlo.le
    have hd : ε / 2 < lo_ N k - M := lt_tsub_iff_left.2 hlo
    have hd0 : lo_ N k - M ≠ 0 := (lt_of_le_of_lt zero_le hd).ne'
    simp only [hJk, Jg]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (2 / (ε:ℝ))) fun ω => ?_).trans
      (by rw [lintegral_const, measure_univ, mul_one])
    refine indicator_apply_le' (fun hω => ?_) (fun _ => zero_le)
    have hpos : 0 < b + ω (M + (r.toNNReal - lo_ N k)) := hω _ ⟨zero_le, le_rfl⟩
    refine (mul_le_of_le_one_right' ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · unfold Qv
      exact (lintegral_mono fun _ => by exact hF1 _).trans (by rw [lintegral_const, measure_univ, mul_one])
    · refine (u_le_inv hd0 hpos.le).trans ?_
      have h4 : (ε:ℝ) / 2 ≤ ((lo_ N k - M : ℝ≥0) : ℝ) := by
        have := NNReal.coe_le_coe.2 hd.le
        simpa using this
      have h5 : (0:ℝ) < (ε:ℝ) / 2 := half_pos (NNReal.coe_pos.2 hε)
      refine (inv_anti₀ h5 h4).trans_eq ?_
      rw [inv_div]
  have hptw : ∀ r : ℝ, 0 < r → r ≠ M → Tendsto (fun N => JN N r) atTop (𝓝 (J r)) := by
    intro r hr hrM
    have hr' : 0 < r.toNNReal := Real.toNNReal_pos.2 hr
    set l := r.toNNReal with hl
    rcases lt_or_gt_of_ne (show l ≠ M by
      intro h
      exact hrM (by rw [← h, hl, Real.coe_toNNReal r hr.le])) with hlt | hgt
    · have hJ0 : J r = 0 := by
        simp only [hJ, ← hl]
        exact indicator_of_notMem (s := Ioi M) (not_lt.2 hlt.le) _
      rw [hJ0]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsmall] with N hN
      rw [hJNval N hN r hr, if_neg]
      intro hk
      exact lt_irrefl _ ((hlt.trans (Finset.mem_filter.1 hk).2).trans (cell N hr').1)
    have hJv : J r = ∫⁻ ω, (alive b M).indicator (fun ω =>
        ENNReal.ofReal (u (l - M) (b + ω M)) * Ha s F l (fun i => b + ω (∑ j ∈ Finset.Iic i, e j))) ω ∂wiener := by
      simp only [hJ, ← hl]
      exact indicator_of_mem (s := Ioi M) hgt _
    rw [hJv]
    set k : ℕ → ℕ := fun N => cidx N l with hk
    have hhi : Tendsto (fun N => hi_ N (k N)) atTop (𝓝 l) := tendsto_hi hr'
    have hlo : Tendsto (fun N => lo_ N (k N)) atTop (𝓝 l) := tendsto_lo hr'
    set δ : ℕ → ℝ≥0 := fun N => l - lo_ N (k N) with hδ
    have hδ0' : Tendsto δ atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := l)).sub hlo
      rwa [tsub_self] at h
    have hMlo : ∀ᶠ N in atTop, M < lo_ N (k N) := hlo.eventually_const_lt hgt
    have hev : ∀ᶠ N in atTop, JN N r = ∫⁻ ω, (alive b (M + δ N)).indicator (fun ω =>
        ENNReal.ofReal (u (lo_ N (k N) - M) (b + ω (M + δ N)))
          * Qv p (fun z => Fk N (k N) (fun i => b + ω (∑ j ∈ Finset.Iic i, e j + δ N), z))
            (hi_ N (k N) + δ0 - l)) ω ∂wiener := by
      filter_upwards [hsmall, hMlo] with N hN hM'
      rw [hJNval N hN r hr, ← hl]
      split_ifs with h
      · rfl
      · have hz := houtside N _ hN h
        symm
        simp only [Qv, hFk, hk, hz, lintegral_zero, mul_zero, indicator_zero]
    refine Tendsto.congr' (hev.mono fun N h => h.symm) ?_
    have hMδ : Tendsto (fun N => M + δ N) atTop (𝓝 M) := by simpa using hδ0'.const_add M
    have hu0 : l - M ≠ 0 := (tsub_pos_of_lt hgt).ne'
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun _ => ENNReal.ofReal (2 / ((l - M : ℝ≥0) : ℝ)))
      ?_ ?_ (by simp) ?_
    · refine Eventually.of_forall fun N => ?_
      have h1 : Measurable fun ω : Path => Qv p (fun z => Fk N (k N)
          (fun i => b + ω (∑ j ∈ Finset.Iic i, e j + δ N), z)) (hi_ N (k N) + δ0 - l) :=
        meas_Qv p (α := Path) (Φ := fun a => Fk N (k N) (fun i => b + a.1 (∑ j ∈ Finset.Iic i, e j + δ N), a.2))
          (hFm.comp (measurable_const.prodMk ((measurable_pi_iff.2 fun i =>
            ((meas_ev _).comp measurable_fst).const_add b).prodMk measurable_snd))) measurable_const
      have h2 : Measurable fun ω : Path => ENNReal.ofReal (u (lo_ N (k N) - M) (b + ω (M + δ N))) :=
        ENNReal.measurable_ofReal.comp (measurable_u.comp
          (f := fun ω : Path => (lo_ N (k N) - M, b + ω (M + δ N)))
          (measurable_const.prodMk ((meas_ev _).const_add b)))
      exact ((h2.mul h1).indicator (meas_alive _ _)).aemeasurable
    · have hd : ∀ᶠ N in atTop, (l - M) / 2 < lo_ N (k N) - M :=
        (hlo.sub_const M).eventually_const_lt (NNReal.half_lt_self hu0)
      filter_upwards [hd] with N hN
      refine Eventually.of_forall fun ω => ?_
      refine indicator_apply_le' (fun hω => ?_) (fun _ => zero_le)
      have hpos : 0 < b + ω (M + δ N) := hω _ ⟨zero_le, le_rfl⟩
      have hd0 : lo_ N (k N) - M ≠ 0 := (lt_of_le_of_lt zero_le hN).ne'
      refine (mul_le_of_le_one_right' ?_).trans (ENNReal.ofReal_le_ofReal ?_)
      · unfold Qv
        exact (lintegral_mono fun _ => by exact hF1 _).trans (by rw [lintegral_const, measure_univ, mul_one])
      · refine (u_le_inv hd0 hpos.le).trans ?_
        have h4 : ((l - M : ℝ≥0) : ℝ) / 2 ≤ ((lo_ N (k N) - M : ℝ≥0) : ℝ) := by
          have := NNReal.coe_le_coe.2 hN.le
          simpa using this
        have h5 : (0:ℝ) < ((l - M : ℝ≥0) : ℝ) / 2 := half_pos (NNReal.coe_pos.2 (tsub_pos_of_lt hgt))
        refine (inv_anti₀ h5 h4).trans_eq ?_
        rw [inv_div]
    · refine Eventually.of_forall fun ω => ?_
      by_cases ha : ω ∈ alive b M
      swap
      · rw [indicator_of_notMem ha]
        refine tendsto_const_nhds.congr fun N => (indicator_of_notMem (fun h => ha ?_) _).symm
        exact fun t ht => h t ⟨ht.1, ht.2.trans le_self_add⟩
      rw [indicator_of_mem ha]
      have hin : ∀ᶠ N in atTop, ω ∈ alive b (M + δ N) := by
        have h := (isOpen_alive b).mem_nhds (show (M, ω) ∈ {p : ℝ≥0 × Path | p.2 ∈ alive b p.1} from ha)
        exact (hMδ.prodMk_nhds (tendsto_const_nhds (x := ω))).eventually h
      refine Tendsto.congr' (hin.mono fun N h => (indicator_of_mem h _).symm) ?_
      have hpos : 0 < b + ω M := ha M ⟨zero_le, le_rfl⟩
      have h1 : Tendsto (fun N => u (lo_ N (k N) - M) (b + ω (M + δ N))) atTop (𝓝 (u (l - M) (b + ω M))) := by
        refine (continuousAt_u hu0 (b + ω M)).tendsto.comp ((hlo.sub_const M).prodMk_nhds ?_)
        exact ((ω.continuous.tendsto M).comp hMδ).const_add b
      have h2 : Tendsto (fun N => Qv p (fun z => Fk N (k N) (fun i => b + ω (∑ j ∈ Finset.Iic i, e j + δ N), z))
            (hi_ N (k N) + δ0 - l)) atTop (𝓝 (Ha s F l (fun i => b + ω (∑ j ∈ Finset.Iic i, e j)))) := by
        unfold Qv Ha
        refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun N => ?_)
          (fun N => Eventually.of_forall fun _ => hF1 _) (by simp) (Eventually.of_forall fun ω' => ?_)
        · exact hFm.comp (measurable_const.prodMk (measurable_const.prodMk
            (measurable_pi_iff.2 fun j => (meas_W _).norm)))
        have htj : ∀ j, Tendsto (fun N => hi_ N (k N) + δ0 - l + p j) atTop (𝓝 (s j)) := by
          intro j
          have h := ((hhi.add_const δ0).sub_const l).add_const (p j)
          have e' : l + δ0 - l + p j = s j := by
            rw [add_tsub_cancel_left, hp, add_tsub_cancel_of_le (hδs j).le]
          rwa [e'] at h
        have hx : Tendsto (fun N => fun i => b + ω (∑ j ∈ Finset.Iic i, e j + δ N)) atTop
            (𝓝 (fun i => b + ω (∑ j ∈ Finset.Iic i, e j))) := by
          refine tendsto_pi_nhds.2 fun i => Tendsto.const_add b ((ω.continuous.tendsto _).comp ?_)
          simpa using hδ0'.const_add (∑ j ∈ Finset.Iic i, e j)
        have hz : Tendsto (fun N => fun j => ‖W ω' (hi_ N (k N) + δ0 - l + p j)‖) atTop
            (𝓝 (fun j => ‖W ω' (s j)‖)) :=
          tendsto_pi_nhds.2 fun j => (((cont_W ω').tendsto _).comp (htj j)).norm
        exact (hF.tendsto _).comp (hhi.prodMk_nhds (hx.prodMk_nhds hz))
      exact ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal h1) (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top
          (by
            unfold Ha
            exact (lintegral_mono fun _ => by exact hF1 _).trans (by rw [lintegral_const, measure_univ, mul_one]))))
        h2 (Or.inr ENNReal.ofReal_ne_top)
  have hlimR : Tendsto (fun N => ∫⁻ r in Ioi (0:ℝ), JN N r) atTop (𝓝 (∫⁻ r in Ioi (0:ℝ), J r)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence
      ((Ioc (0:ℝ) T).indicator fun _ => ENNReal.ofReal (2 / (ε:ℝ))) (Eventually.of_forall hJNm) ?_ ?_ ?_
    · filter_upwards [hbound] with N hN
      exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => hN r hr)
    · rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const]
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ?_ (Measure.restrict_apply_le _ _))
      exact measure_Ioc_lt_top.ne
    · refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
      have h : ∀ᵐ r : ℝ, r ≠ M := by simp [ae_iff]
      filter_upwards [h] with r hrM hr
      exact hptw r hr hrM
  have hlim := tendsto_nhds_unique hlimL (hlimR.congr' (hsmall.mono fun N hN => (hFNint N hN).symm))
  refine hlim.trans (limit_side e hb s hFm (fun z hz => lt_of_le_of_lt le_self_add (hF0 z hz).1))

end MoT.Pf.S04_L2
