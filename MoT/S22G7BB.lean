import MoT.Pf.S22_G2a

/-!
# 22.G7b, part B: the stopping time of the two gaps

`F c L`: pairs of gaps with sum `c`, both at least `L`. `stop_eq`: on the event of `two_gaps_lower` the stopped flow of `S22_G2a` is in `F c L` for all
small `δ`; `exists_level`: so for one level `δ` this has at least half of the probability. `gaps_at_stop` reads the gaps at the stopping time itself,
`stopping`, `measurableSet_F`: it is a stopping time, and the event belongs to its past.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open QuantumZipper QuantumZipper.RS InteractingSLE
open MoT.Pf.S22_G2a
open scoped NNReal ENNReal

namespace MoT.S22G7B

universe u

/-- Gaps with sum `c`, both at least `L`. -/
def F (c L : ℝ) : Set (ℝ × ℝ) := {v | v.1 + v.2 = c ∧ L ≤ v.1 ∧ L ≤ v.2}

theorem measurableSet_F (c L : ℝ) : MeasurableSet (F c L) :=
  (measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const).inter
    ((measurableSet_le measurable_const measurable_fst).inter (measurableSet_le measurable_const measurable_snd))

theorem realDrift_pos {c : ℝ} (hc : 0 < c) (y : ℝ) : 0 < realDrift c y := by
  unfold realDrift; exact div_pos two_pos (hc.trans_le (le_max_right _ _))

/-- The sum of the two gaps increases strictly. -/
theorem sum_lt {W : ℝ → ℝ} (hW : Continuous W) {c : ℝ} (hc : 0 < c) (x : ℝ) {r t : ℝ} (hr : 0 ≤ r) (hrt : r < t) :
    realTamed W c x r + realTamed (fun s => -W s) c x r < realTamed W c x t + realTamed (fun s => -W s) c x t := by
  have ht : 0 ≤ t := hr.trans hrt.le
  have hc1 : ∀ V : ℝ → ℝ, Continuous V → ContinuousOn (fun s => realDrift c (realTamed V c x s)) (Icc 0 t) := fun V hV =>
    (lipschitz_realDrift hc).continuous.comp_continuousOn (continuousOn_realTamed hV hc ht x)
  have hWn : Continuous fun s => -W s := hW.neg
  have hi : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 t) → ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ t → IntervalIntegrable f volume a b :=
    fun hf a b ha hab hb => (hf.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have e : ∀ V : ℝ → ℝ, Continuous V → realTamed V c x t - realTamed V c x r = V r - V t + ∫ s in r..t, realDrift c (realTamed V c x s) := by
    intro V hV
    rw [realTamed_eq hV hc x ht, realTamed_eq hV hc x hr,
      ← intervalIntegral.integral_add_adjacent_intervals (hi (hc1 V hV) le_rfl hr hrt.le) (hi (hc1 V hV) hr hrt.le le_rfl)]
    ring
  have p : ∀ V : ℝ → ℝ, Continuous V → 0 < ∫ s in r..t, realDrift c (realTamed V c x s) := fun V hV =>
    intervalIntegral.intervalIntegral_pos_of_pos_on (hi (hc1 V hV) hr hrt.le le_rfl) (fun s _ => realDrift_pos hc _) hrt
  have e1 := e W hW
  have e2 := e _ hWn
  have p1 := p W hW
  have p2 := p _ hWn
  linarith

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {s x c L δ : ℝ}

/-- The event of `two_gaps_lower`. -/
def Ev (B : ℝ≥0 → Ω → ℝ) (s x c L : ℝ) : Set Ω :=
  {ω | ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t < swallowTime (sDrive s B ω) (x : ℂ) ∧
    ENNReal.ofReal t < swallowTime (sDrive s B ω) ((-x : ℝ) : ℂ) ∧
    (fwdMap (sDrive s B ω) t (x : ℂ)).re - (fwdMap (sDrive s B ω) t ((-x : ℝ) : ℂ)).re = c ∧
    L ≤ (fwdMap (sDrive s B ω) t (x : ℂ)).re ∧ L ≤ -(fwdMap (sDrive s B ω) t ((-x : ℝ) : ℂ)).re}

/-- **For small `δ` the flow stops with the good gaps.** -/
theorem stop_eq (hc : ∀ ω, Continuous (B · ω)) (hm : ∀ t, Measurable (B t)) (h0 : ∀ ω, B 0 ω = 0) (hx : 0 < x) (hxc : 2 * x < c)
    {ω : Ω} (h : ω ∈ Ev B s x c L) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), stopped B s x δ c ω ∈ F c L := by
  obtain ⟨t, ht, a1, a2, hg, g1, g2⟩ := h
  filter_upwards [tamed_eventually hc (h0 ω) hx ⟨ht, a1, a2⟩, Ioo_mem_nhdsGT hx] with δ hδ hδx
  have hS : Setup B x δ c := ⟨hc, hm, h0, hδx.1, hδx.2.le, hxc⟩
  have hδ0 : 0 < δ := hδx.1
  obtain ⟨d1, d2, d3, d4⟩ := hδ t ⟨ht, le_rfl⟩
  rw [d3] at hg g1
  rw [d4] at hg g2
  have hWc := continuous_sDrive hc s ω
  have hneg := sDrive_neg s B ω
  set t' : ℝ≥0 := ⟨t, ht⟩ with ht'
  have hft : flow B s (δ / 2) x t' ω ∈ F c L := ⟨by rw [sub_neg_eq_add] at hg; exact hg, g1, by rw [neg_neg] at g2; exact g2⟩
  have hin : flow B s (δ / 2) x t' ω ∈ stopSet δ c := Or.inr (Or.inr hft.1.ge)
  have hout : ∀ r < t', flow B s (δ / 2) x r ω ∉ stopSet δ c := by
    intro r hr hmem
    have hr' : (r : ℝ) < t := hr
    obtain ⟨b1, b2, -, -⟩ := hδ r ⟨r.coe_nonneg, hr'.le⟩
    have hlt := sum_lt hWc (half_pos hδ0) x r.coe_nonneg hr'
    rw [← hneg] at hlt
    rcases hmem with h | h | h
    · exact absurd h (not_le.2 b1)
    · exact absurd h (not_le.2 b2)
    · have h' : c ≤ realTamed (sDrive s B ω) (δ / 2) x r + realTamed (sDrive (-s) B ω) (δ / 2) x r := h
      linarith
  have hτ : stopTime B s x δ c ω = t' := by
    rcases lt_trichotomy (stopTime B s x δ c ω) t' with h | h | h
    · exact absurd (hS.stopped_mem_stopSet s ω) (hout _ h)
    · exact h
    · exact absurd hin (notMem_of_lt_hittingBtwn h zero_le)
  unfold stopped
  rw [hτ]; exact hft

/-- **One level `δ` keeps half of the probability.** -/
theorem exists_level [IsProbabilityMeasure P] (hc : ∀ ω, Continuous (B · ω)) (hm : ∀ t, Measurable (B t)) (h0 : ∀ ω, B 0 ω = 0) (hx : 0 < x)
    (hxc : 2 * x < c) {a : ℝ} (ha : 0 < a) (h : a ≤ P.real (Ev B s x c L)) :
    ∃ δ, Setup B x δ c ∧ a / 2 ≤ P.real {ω | stopped B s x δ c ω ∈ F c L} := by
  set d : ℕ → ℝ := fun n => x / (n + 1) with hd
  have hd0 : ∀ n, 0 < d n := fun n => by positivity
  have hS : ∀ n, Setup B x (d n) c := fun n => ⟨hc, hm, h0, hd0 n, div_le_self hx.le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]), hxc⟩
  have hlim : Tendsto d atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hd0⟩
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  set A : ℕ → Set Ω := fun n => ⋂ m ≥ n, {ω | stopped B s x (d m) c ω ∈ F c L} with hA
  have hmono : Monotone A := fun n m hnm ω hω => mem_iInter₂.2 fun j hj => mem_iInter₂.1 hω j (hnm.trans hj)
  have hsub : Ev B s x c L ⊆ ⋃ n, A n := fun ω hω => by
    obtain ⟨n, hn⟩ := eventually_atTop.1 (hlim.eventually (stop_eq hc hm h0 hx hxc hω))
    exact mem_iUnion.2 ⟨n, mem_iInter₂.2 fun j hj => hn j hj⟩
  have h1 : ENNReal.ofReal (a / 2) < P (⋃ n, A n) :=
    ((ENNReal.ofReal_lt_ofReal_iff ha).2 (half_lt_self ha)).trans_le (((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 h).trans (measure_mono hsub))
  obtain ⟨n, hn⟩ := ((tendsto_measure_iUnion_atTop hmono).eventually (lt_mem_nhds h1)).exists
  refine ⟨d n, hS n, (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 ?_⟩
  exact hn.le.trans (measure_mono fun ω hω => mem_iInter₂.1 hω n le_rfl)

/-- The stopping time, and the event of the good gaps in its past. -/
theorem stopping (h : Setup B x δ c) (s : ℝ) :
    ∃ hT : IsStoppingTime (NonSwallow.bmFilt h.meas) (fun ω => (stopTime B s x δ c ω : WithTop ℝ≥0)),
      MeasurableSet[hT.measurableSpace] {ω | stopped B s x δ c ω ∈ F c L} := by
  have hc₀ : 0 < δ / 2 := half_pos h.δpos
  have hUm : ∀ t, Measurable[NonSwallow.bmFilt h.meas t] (flow B s (δ / 2) x t) :=
    Dynkin.measurable_of_integralEq (NonSwallow.bmFilt h.meas) (NonSwallow.bmFilt_adapted h.meas)
      h.cont (lipschitzWith_twoPointDrift hc₀) (norm_twoPointDrift_le hc₀) (flow_eq h.cont s hc₀ x)
      (continuous_flow h.cont s hc₀ x)
  have hT := ItoLite.isStoppingTime_hittingBtwn_of_isClosed (𝓕 := NonSwallow.bmFilt h.meas)
    (U := flow B s (δ / 2) x) hUm (continuous_flow h.cont s hc₀ x) (isClosed_stopSet δ c) (c ^ 2).toNNReal
  refine ⟨hT, ?_⟩
  have hp : IsStronglyProgressive (NonSwallow.bmFilt h.meas) (flow B s (δ / 2) x) :=
    StronglyAdapted.isStronglyProgressive_of_continuous (fun t => (hUm t).stronglyMeasurable) (continuous_flow h.cont s hc₀ x)
  exact measurable_stoppedValue hp hT (measurableSet_F c L)

/-- The gaps at the stopping time (as `S22_G2a.gaps_of_stopped`, with the time). -/
theorem gaps_at_stop (h : Setup B x δ c) (s : ℝ) (ω : Ω) :
    reach (sDrive s B ω) x c (stopTime B s x δ c ω) ∧
      (fwdMap (sDrive s B ω) (stopTime B s x δ c ω) (x : ℂ)).re = (stopped B s x δ c ω).1 ∧
      (fwdMap (sDrive s B ω) (stopTime B s x δ c ω) ((-x : ℝ) : ℂ)).re = -(stopped B s x δ c ω).2 := by
  set τ := stopTime B s x δ c ω with hτ
  have hc₀ : 0 < δ / 2 := half_pos h.δpos
  set W := sDrive s B ω with hW
  have hWc : Continuous W := continuous_sDrive h.cont s ω
  have hW' : sDrive (-s) B ω = fun r => -W r := sDrive_neg s B ω
  have ext : ∀ s' : ℝ, (∀ r : ℝ≥0, r ≤ τ → δ ≤ realTamed (sDrive s' B ω) (δ / 2) x r) →
      ∃ η > 0, ∀ r ∈ Icc (0 : ℝ) (τ + η), δ / 2 ≤ realTamed (sDrive s' B ω) (δ / 2) x r := by
    intro s' hle
    have hcont := continuous_realTamed_toNNReal (continuous_sDrive h.cont s' ω) hc₀ x
    have hev : ∀ᶠ r in 𝓝 (τ : ℝ), δ / 2 < realTamed (sDrive s' B ω) (δ / 2) x (r.toNNReal : ℝ) := by
      refine hcont.continuousAt.eventually (lt_mem_nhds ?_)
      have := hle τ le_rfl
      simp only [Real.toNNReal_coe]; linarith [h.δpos]
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨η / 2, half_pos hη, fun r hr => ?_⟩
    rcases le_or_gt r (τ : ℝ) with h' | h'
    · have := hle r.toNNReal ((Real.toNNReal_le_iff_le_coe).2 h')
      rw [Real.coe_toNNReal _ hr.1] at this
      linarith [h.δpos]
    · have hd : dist r (τ : ℝ) < η := by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hr.2]
      have := hball hd
      rw [Real.coe_toNNReal _ hr.1] at this
      exact this.le
  have hmem : ∀ r : ℝ≥0, r ≤ τ → flow B s (δ / 2) x r ω ∈ box δ c := fun r hr =>
    h.mem_box s ω fun q hq => notMem_of_lt_hittingBtwn (hq.trans_le hr) zero_le
  obtain ⟨η1, hη1, h1⟩ := ext s fun r hr => (hmem r hr).1
  obtain ⟨η2, hη2, h2⟩ := ext (-s) fun r hr => (hmem r hr).2.1
  have hτ0 : (0 : ℝ) ≤ τ := τ.coe_nonneg
  have hsol1 := isForwardSol_realTamed hWc hc₀ (by positivity : (0 : ℝ) ≤ τ + η1) h1
  have hsol2 := isForwardSol_realTamed (continuous_sDrive h.cont (-s) ω) hc₀ (by positivity : (0 : ℝ) ≤ τ + η2) h2
  have hsol2' : IsForwardSol W ((-x : ℝ) : ℂ) (τ + η2) (fun r => -(realTamed (sDrive (-s) B ω) (δ / 2) x r : ℂ)) := by
    have := isForwardSol_neg_real hsol2
    have e : (fun r => -sDrive (-s) B ω r) = W := by funext r; rw [hW']; simp
    rwa [e] at this
  refine ⟨⟨hτ0, ofReal_lt_swallowTime' hτ0 (by linarith) hsol1, ofReal_lt_swallowTime' hτ0 (by linarith) hsol2'⟩, ?_, ?_⟩
  · rw [InteractingSLE.fwdMap_eq_of_isForwardSol hWc hsol1 ⟨hτ0, by linarith⟩]
    simp [stopped, flow, ← hτ, hW]
  · rw [InteractingSLE.fwdMap_eq_of_isForwardSol hWc hsol2' ⟨hτ0, by linarith⟩]
    simp [stopped, flow, ← hτ]

end MoT.S22G7B
