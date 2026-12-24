import MoT.Pf.S24_N14a
import QuantumZipper.Proofs.Probability.BMLLN

/-!
# 24.N14, part (c): the words and the last time at the maximum
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical BoundedContinuousFunction

namespace MoT.Pf.S24_N14

/-! ## Words of the statement, part (c) -/

def lam (γ : ℝ) : ℝ := d γ / b γ

instance : Inhabited HField := ⟨0⟩

def biased (γ : ℝ) : Measure (TwoSided × HField) :=
  prb ((fieldSample hWin latH).withDensity fun p => ENNReal.ofReal (x0 γ p ^ (-lam γ)))

def tagged (γ : ℝ) : Measure ((TwoSided × HField) × ℝ) := (biased γ).prod (gammaMeasure (lam γ) 1)

def uOf (γ : ℝ) (a : (TwoSided × HField) × ℝ) : ℝ := (b γ)⁻¹ * Real.log (a.2 / x0 γ a.1)

def toH (f : ℝ≥0 → ℝ) : HalfPath := if h : Continuous f then ⟨f, h⟩ else 0

def lastAt (v e : ℝ) (β : Fin 3 → HalfPath) (m : ℝ) : ℝ≥0 := sSup {s | condPos v e β s = m}

def splitPath (a : ℝ) (q : ((Fin 3 → HalfPath) × (Fin 3 → HalfPath)) × ℝ) : HalfPath :=
  toH fun t => if t ≤ lastAt 2 a q.1.1 q.2 then q.2 - condPos 2 a q.1.1 (lastAt 2 a q.1.1 q.2 - t)
    else q.2 - condPos 2 a q.1.2 (t - lastAt 2 a q.1.1 q.2)

def pi3 : Measure (Fin 3 → HalfPath) := Measure.pi fun _ => wiener

abbrev Pre : Type := ((TwoSided × HField) × ℝ) × ((Fin 3 → HalfPath) × (Fin 3 → HalfPath))

def preLaw (γ : ℝ) : Measure Pre := (tagged γ).prod (pi3.prod pi3)

def maxAt (γ R m : ℝ) : ℝ := (b γ)⁻¹ * Real.log R + m

def argAt (γ R m : ℝ) (ω : Pre) : ℝ := lastAt 2 (d γ) ω.2.1 (maxAt γ R m)

def tagField (γ R m : ℝ) (D : TwoSided × HField → ℝ) (Y : TwoSided × HField → HField) (ω : Pre) : HField :=
  pullAdd hWin (fun z => (Real.exp (-argAt γ R m ω) : ℂ) * z) (fun _ => 0) (Y ω.1.1) +
    regular hWin fun z => D ω.1.1 + uOf γ ω.1 + m
      + splitPath (d γ) (ω.2, maxAt γ R m) (argAt γ R m ω - Real.log ‖z‖).toNNReal - maxAt γ R m
      - Q γ * Real.log ‖z‖ + eps γ ((Real.exp (-argAt γ R m ω) : ℂ) * z)

def readings (γ : ℝ) {n k l : ℕ} (φ : Fin n → HTest) (f : Fin k → ℂ → ℝ) (g : Fin l → ℝ → ℝ) (h : HField) (s : ℝ) :
    (Fin n → ℝ) × (Fin k → ℝ) × (Fin l → ℝ) × ℝ :=
  (fun i => h (φ i), fun i => ∫ z, f i z ∂qArea γ h, fun i => ∫ x, g i x ∂qLen γ h, s)

def lawDu (γ : ℝ) (D : TwoSided × HField → ℝ) : Measure ℝ := (tagged γ).map fun a => D a.1 + uOf γ a

/-! ## The last time at a level -/

/-- The paths start at zero and the radius goes to infinity. -/
def Fine (e : ℝ) (β : Fin 3 → HalfPath) : Prop :=
  (∀ i, β i (0 : ℝ≥0) = 0) ∧ Tendsto (fun t : ℝ≥0 => condPos 2 e β t) atTop atTop

theorem condPos_start {e : ℝ} {β : Fin 3 → HalfPath} (h : ∀ i, β i (0 : ℝ≥0) = 0) : condPos 2 e β 0 = 0 := by
  simp [condPos, h]

theorem meas_path (t : ℝ≥0) : Measurable fun w : HalfPath => w t := (continuous_eval_const t).measurable

theorem meas_condPos (e : ℝ) (s : ℝ≥0) : Measurable fun β : Fin 3 → HalfPath => condPos 2 e β s := by
  have h : ∀ i : Fin 3, Measurable fun β : Fin 3 → HalfPath => β i s := fun i =>
    (meas_path s).comp (measurable_pi_apply i)
  unfold condPos
  exact ((((h 0).const_mul _).add_const _).pow_const 2 |>.add (((h 1).pow_const 2).const_mul _)
    |>.add (((h 2).pow_const 2).const_mul _)).sqrt

theorem fine_pi {e : ℝ} (he : 0 < e) : ∀ᵐ β ∂pi3, Fine e β := by
  have h0 : ∀ᵐ w ∂wiener, w (0 : ℝ≥0) = 0 := isWiener_wiener.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have h1 : ∀ᵐ w ∂wiener, Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ * w t) atTop (𝓝 0) :=
    QuantumZipper.BMLLN.ae_tendsto_div_atTop isWiener_wiener
  have hq : ∀ i : Fin 3, Measure.QuasiMeasurePreserving (Function.eval i) pi3 wiener := fun i =>
    Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin 3 => wiener) i
  have h2 : ∀ᵐ β ∂pi3, ∀ i, β i (0 : ℝ≥0) = 0 := ae_all_iff.2 fun i => (hq i).ae h0
  have h3 : ∀ᵐ β ∂pi3, Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ * β 0 t) atTop (𝓝 0) := (hq 0).ae h1
  filter_upwards [h2, h3] with β h2 h3
  refine ⟨h2, ?_⟩
  have hc : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have hg : Tendsto (fun t : ℝ≥0 => (t : ℝ) * (√2 * ((t : ℝ)⁻¹ * β 0 t) + e)) atTop atTop := by
    refine hc.atTop_mul_pos he ?_
    simpa using (h3.const_mul (√2)).add_const e
  refine tendsto_atTop_mono' atTop ?_ hg
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (t : ℝ) ≠ 0 := (NNReal.coe_pos.2 ht).ne'
  have e1 : (t : ℝ) * (√2 * ((t : ℝ)⁻¹ * β 0 t) + e) = √2 * β 0 t + e * t := by
    field_simp
  rw [e1]
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  nlinarith [sq_nonneg (β 1 t), sq_nonneg (β 2 t)]

/-- A level above the value at `s` is taken at or after `s`. -/
theorem level_after {e m : ℝ} {β : Fin 3 → HalfPath} (hf : Fine e β) {s : ℝ≥0} (hs : condPos 2 e β s ≤ m) :
    ∃ t, s ≤ t ∧ condPos 2 e β t = m := by
  obtain ⟨T, hT, hsT⟩ := ((hf.2.eventually_ge_atTop m).and (eventually_ge_atTop s)).exists
  obtain ⟨t, ht, e1⟩ := intermediate_value_Icc hsT (continuous_condPos 2 e β).continuousOn ⟨hs, hT⟩
  exact ⟨t, ht.1, e1⟩

theorem level_bdd {e m : ℝ} {β : Fin 3 → HalfPath} (hf : Fine e β) : BddAbove {s | condPos 2 e β s = m} := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hf.2.eventually_gt_atTop m)
  refine ⟨T, fun s hs => le_of_not_gt fun h => ?_⟩
  exact (hT s h.le).ne' hs

theorem le_lastAt {e m : ℝ} {β : Fin 3 → HalfPath} (hf : Fine e β) {s : ℝ≥0} (hs : condPos 2 e β s ≤ m) :
    s ≤ lastAt 2 e β m := by
  obtain ⟨t, hst, ht⟩ := level_after hf hs
  exact hst.trans (le_csSup (level_bdd hf) ht)

theorem at_lastAt {e m : ℝ} {β : Fin 3 → HalfPath} (hf : Fine e β) (hm : 0 ≤ m) :
    condPos 2 e β (lastAt 2 e β m) = m := by
  have h0 : condPos 2 e β 0 ≤ m := by rw [condPos_start hf.1]; exact hm
  obtain ⟨t, -, ht⟩ := level_after hf h0
  exact (isClosed_eq (continuous_condPos 2 e β) continuous_const).csSup_mem ⟨t, ht⟩ (level_bdd hf)

theorem lastAt_top {e : ℝ} {β : Fin 3 → HalfPath} (hf : Fine e β) :
    Tendsto (fun m => lastAt 2 e β m) atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  filter_upwards [eventually_ge_atTop (condPos 2 e β s)] with m hm using le_lastAt hf hm

theorem coe_nnq (q : ℚ) (hq : 0 ≤ q) : ((q.toNNRat : ℝ≥0) : ℝ) = q := by
  have h1 : ((q.toNNRat : ℝ≥0) : ℝ) = (q.toNNRat : ℝ) := map_nnratCast NNReal.toRealHom q.toNNRat
  rw [h1, ← Rat.cast_nnratCast, Rat.coe_toNNRat q hq]

/-- A measurable version of `lastAt`. -/
def lastM (e m : ℝ) (β : Fin 3 → HalfPath) : ℝ≥0 :=
  ⨆ q : ℚ≥0, if (⨅ r : ℚ≥0, ENNReal.ofReal (condPos 2 e β (q + r))) ≤ ENNReal.ofReal m ∧ 0 ≤ m then (q : ℝ≥0) else 0

theorem meas_lastM (e : ℝ) : Measurable fun p : ℝ × (Fin 3 → HalfPath) => lastM e p.1 p.2 := by
  refine Measurable.iSup fun q => Measurable.ite ?_ measurable_const measurable_const
  refine MeasurableSet.inter (measurableSet_le ?_ (ENNReal.measurable_ofReal.comp measurable_fst))
    (measurableSet_le measurable_const measurable_fst)
  exact Measurable.iInf fun r => ENNReal.measurable_ofReal.comp ((meas_condPos e _).comp measurable_snd)

theorem lastM_eq {e : ℝ} {β : Fin 3 → HalfPath} (hf : Fine e β) (m : ℝ) : lastM e m β = lastAt 2 e β m := by
  rcases lt_or_ge m 0 with hm | hm
  · have h1 : {s | condPos 2 e β s = m} = ∅ :=
      eq_empty_of_forall_notMem fun s hs => (hm.trans_le (condPos_nonneg 2 e β s)).ne' hs
    simp [lastM, lastAt, h1, not_le.2 hm]
  have key : ∀ q : ℚ≥0, (⨅ r : ℚ≥0, ENNReal.ofReal (condPos 2 e β (q + r))) ≤ ENNReal.ofReal m →
      (q : ℝ≥0) ≤ lastAt 2 e β m := by
    intro q hq
    by_contra hlt
    push Not at hlt
    -- beyond the last time the radius stays above the level, by a margin
    have hgt : ∀ s : ℝ≥0, (q : ℝ≥0) ≤ s → m < condPos 2 e β s := fun s hs =>
      lt_of_not_ge fun h => (hlt.trans_le hs).not_ge (le_lastAt hf h)
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hf.2.eventually_ge_atTop (m + 1))
    obtain ⟨s0, hs0, hmin⟩ := (isCompact_Icc (a := (q : ℝ≥0)) (b := max T q)).exists_isMinOn
      (nonempty_Icc.2 (le_max_right _ _)) (continuous_condPos 2 e β).continuousOn
    set c0 := min (condPos 2 e β s0) (m + 1) with hc0
    have hc : m < c0 := lt_min (hgt s0 hs0.1) (by linarith)
    have hlow : ENNReal.ofReal c0 ≤ ⨅ r : ℚ≥0, ENNReal.ofReal (condPos 2 e β (q + r)) := by
      refine le_iInf fun r => ENNReal.ofReal_le_ofReal ?_
      have hqr : (q : ℝ≥0) ≤ ((q + r : ℚ≥0) : ℝ≥0) := by exact_mod_cast le_self_add
      have e1 : ((q : ℝ≥0) + (r : ℝ≥0)) = ((q + r : ℚ≥0) : ℝ≥0) := by push_cast; rfl
      rw [e1]
      rcases le_total ((q + r : ℚ≥0) : ℝ≥0) (max T q) with h | h
      · exact (min_le_left _ _).trans (hmin ⟨hqr, h⟩)
      · exact (min_le_right _ _).trans (hT _ ((le_max_left _ _).trans h))
    exact hc.not_ge ((ENNReal.ofReal_le_ofReal_iff hm).1 (hlow.trans hq))
  apply le_antisymm
  · refine ciSup_le fun q => ?_
    split_ifs with h
    · exact key q h.1
    · exact zero_le
  · refine le_of_forall_lt fun x hx => ?_
    obtain ⟨y, hxy, hy⟩ := exists_between hx
    obtain ⟨q, hxq, hqy⟩ : ∃ q : ℚ≥0, x < (q : ℝ≥0) ∧ (q : ℝ≥0) < y := by
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hxy)
      have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast x.coe_nonneg.trans h1.le
      refine ⟨q.toNNRat, ?_, ?_⟩
      · exact NNReal.coe_lt_coe.1 (by rw [coe_nnq q hq0]; exact h1)
      · exact NNReal.coe_lt_coe.1 (by rw [coe_nnq q hq0]; exact h2)
    have hqL : (q : ℝ≥0) ≤ lastAt 2 e β m := (hqy.trans hy).le
    have hcond : (⨅ r : ℚ≥0, ENNReal.ofReal (condPos 2 e β (q + r))) ≤ ENNReal.ofReal m := by
      -- the level is taken after `q`, and rationals are dense
      have hat_ := at_lastAt hf hm
      refine le_of_forall_gt_imp_ge_of_dense fun c1 hc1 => ?_
      have hopen : IsOpen {s : ℝ≥0 | ENNReal.ofReal (condPos 2 e β s) < c1} :=
        isOpen_lt (ENNReal.continuous_ofReal.comp (continuous_condPos 2 e β)) continuous_const
      have hmem : lastAt 2 e β m ∈ {s : ℝ≥0 | ENNReal.ofReal (condPos 2 e β s) < c1} := by
        simpa [hat_] using hc1
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen _ hmem
      set L := lastAt 2 e β m with hL
      obtain ⟨r, hr1, hr2⟩ : ∃ r : ℚ≥0, L - q ≤ (r : ℝ≥0) ∧ ((r : ℝ≥0) : ℝ) < (L - q : ℝ≥0) + δ := by
        obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show ((L - q : ℝ≥0) : ℝ) < (L - q : ℝ≥0) + δ by linarith)
        have hr0 : (0 : ℚ) ≤ r := by exact_mod_cast (L - q : ℝ≥0).coe_nonneg.trans h1.le
        refine ⟨r.toNNRat, ?_, ?_⟩
        · exact NNReal.coe_le_coe.1 (by rw [coe_nnq r hr0]; exact h1.le)
        · rw [coe_nnq r hr0]; exact h2
      refine iInf_le_of_le r (le_of_lt (hball ?_))
      rw [Metric.mem_ball, NNReal.dist_eq, abs_lt]
      have h3 : ((L - q : ℝ≥0) : ℝ) = (L : ℝ) - (q : ℝ≥0) := NNReal.coe_sub hqL
      have h4 : ((L - q : ℝ≥0) : ℝ) ≤ ((r : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 hr1
      push_cast at h3 h4 hr2 ⊢
      constructor <;> linarith
    refine hxq.trans_le (le_ciSup_of_le ⟨lastAt 2 e β m, ?_⟩ q ?_)
    · rintro _ ⟨q', rfl⟩
      dsimp only
      split_ifs with h
      · exact key q' h.1
      · exact zero_le
    · simp [hcond, hm]

/-! ## The split path read from the argmax is the two-sided radial motion -/

def bb (β : (Fin 3 → HalfPath) × (Fin 3 → HalfPath)) : TwoSided := (β.1 0, β.2, β.1)

theorem split_hat {e m : ℝ} (hm : 0 ≤ m) {β : (Fin 3 → HalfPath) × (Fin 3 → HalfPath)} (h1 : Fine e β.1)
    (h2 : ∀ i, β.2 i (0 : ℝ≥0) = 0) {x : ℝ} (hx : x ≤ lastAt 2 e β.1 m) :
    splitPath e (β, m) ((lastAt 2 e β.1 m : ℝ) - x).toNNReal - m = hat 2 e (bb β) x := by
  set H := lastAt 2 e β.1 m with hH
  have hHm : condPos 2 e β.1 H = m := at_lastAt h1 hm
  have c1 := continuous_condPos 2 e β.1
  have c2 := continuous_condPos 2 e β.2
  have hc : Continuous fun t : ℝ≥0 => if t ≤ H then m - condPos 2 e β.1 (H - t)
      else m - condPos 2 e β.2 (t - H) := by
    refine Continuous.if_le (continuous_const.sub (c1.comp (continuous_const.sub continuous_id)))
      (continuous_const.sub (c2.comp (continuous_id.sub continuous_const))) continuous_id continuous_const ?_
    rintro t rfl
    simp [condPos_start h2, condPos_start h1.1]
  have key : ∀ t : ℝ≥0, splitPath e (β, m) t =
      if t ≤ H then m - condPos 2 e β.1 (H - t) else m - condPos 2 e β.2 (t - H) := by
    intro t
    unfold splitPath toH
    rw [dite_eq_left (by exact hc)]
    rfl
  rw [key]
  unfold hat bb
  have hHx : (0 : ℝ) ≤ H - x := sub_nonneg.2 hx
  rcases le_or_gt 0 x with h | h
  · have ht : ((H : ℝ) - x).toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.2 (by linarith)
    have e1 : H - ((H : ℝ) - x).toNNReal = x.toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub ht, Real.coe_toNNReal _ hHx, Real.coe_toNNReal _ h]; ring
    rw [if_pos ht, if_pos h, e1]; ring
  · have ht : ¬ ((H : ℝ) - x).toNNReal ≤ H := by
      rw [Real.toNNReal_le_iff_le_coe]; linarith
    have e1 : ((H : ℝ) - x).toNNReal - H = (-x).toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub (not_le.1 ht).le, Real.coe_toNNReal _ hHx, Real.coe_toNNReal _ (by linarith : (0:ℝ) ≤ -x)]
      ring
    rw [if_neg ht, if_neg (not_le.2 h), e1]; ring

end MoT.Pf.S24_N14
