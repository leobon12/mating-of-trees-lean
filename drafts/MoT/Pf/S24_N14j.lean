import MoT.Pf.S24_N14e
import MoT.Pf.S24_N14i

/-!
# 24.N14, part (c): the limit for fixed radial paths
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical BoundedContinuousFunction RealInnerProductSpace

namespace MoT.Pf.S24_N14

/-! ## The path split at the last time, for every level -/

theorem toH_apply {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) : toH f t = f t := by
  unfold toH
  rw [dite_eq_left hf]
  rfl

theorem split_all {e M : ℝ} {β : Two} (h1 : Fine e β.1) (h2 : ∀ i, β.2 i (0 : ℝ≥0) = 0) (x : ℝ) :
    splitPath e (β, M) ((lastAt 2 e β.1 M : ℝ) - x).toNNReal - M
      = hat 2 e (0, β.swap) (min x (lastAt 2 e β.1 M)) := by
  by_cases hM : 0 ≤ M
  · by_cases hx : x ≤ (lastAt 2 e β.1 M : ℝ)
    · rw [min_eq_left hx]
      exact split_hat hM h1 h2 hx
    · have hx' := (not_le.1 hx).le
      rw [min_eq_right hx', Real.toNNReal_of_nonpos (sub_nonpos.2 hx'),
        ← Real.toNNReal_of_nonpos (sub_self (lastAt 2 e β.1 M : ℝ)).le]
      exact split_hat hM h1 h2 le_rfl
  have h0 : lastAt 2 e β.1 M = 0 := by
    have : {s | condPos 2 e β.1 s = M} = ∅ :=
      eq_empty_of_forall_notMem fun s hs => hM (hs ▸ condPos_nonneg 2 e β.1 s)
    unfold lastAt
    rw [this, csSup_empty]
    rfl
  have hsp : ∀ t : ℝ≥0, splitPath e (β, M) t = M - condPos 2 e β.2 t := by
    intro t
    have hfun : (fun t : ℝ≥0 => if t ≤ lastAt 2 e β.1 M then M - condPos 2 e β.1 (lastAt 2 e β.1 M - t)
        else M - condPos 2 e β.2 (t - lastAt 2 e β.1 M)) = fun t => M - condPos 2 e β.2 t := by
      funext r
      rw [h0]
      split_ifs with hr
      · have hr0 : r = 0 := nonpos_iff_eq_zero.1 hr
        rw [hr0, tsub_zero, condPos_start h1.1, condPos_start h2]
      · rw [tsub_zero]
    unfold splitPath
    rw [hfun]
    exact toH_apply (continuous_const.sub (continuous_condPos 2 e β.2)) t
  rw [hsp, h0, NNReal.coe_zero, zero_sub, sub_sub_cancel_left]
  unfold hat
  by_cases hx : 0 ≤ x
  · rw [min_eq_right hx, if_pos le_rfl, Real.toNNReal_of_nonpos (neg_nonpos.2 hx), Real.toNNReal_zero,
      condPos_start h2]
    show -(0 : ℝ) = -condPos 2 e β.1 0
    rw [condPos_start h1.1]
  · rw [min_eq_left (not_le.1 hx).le, if_neg hx]
    rfl

/-! ## Tightness -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def Tight (W : ℕ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, ∀ j, P {ω | M < W j ω} ≤ ε

theorem tight_one [IsFiniteMeasure P] {V : Ω → ℝ} (hV : AEMeasurable V P) : Tight (fun _ => V) P := by
  intro ε hε
  have hanti : Antitone fun M : ℕ => {ω | (M : ℝ) < V ω} := fun a b hab ω (hω : (b : ℝ) < V ω) =>
    show (a : ℝ) < V ω from lt_of_le_of_lt (Nat.cast_le.2 hab) hω
  have hem : (⋂ M : ℕ, {ω | (M : ℝ) < V ω}) = ∅ := by
    refine eq_empty_of_forall_notMem fun ω hω => ?_
    obtain ⟨M, hM⟩ := exists_nat_ge (V ω)
    exact (mem_iInter.1 hω M).not_ge hM
  have h := tendsto_measure_iInter_atTop (μ := P)
    (fun M : ℕ => nullMeasurableSet_lt aemeasurable_const hV) hanti ⟨0, measure_ne_top _ _⟩
  rw [hem, measure_empty] at h
  obtain ⟨M, hM⟩ := (h.eventually (eventually_le_nhds hε)).exists
  exact ⟨M, fun _ => hM⟩

theorem tight_add {V W : ℕ → Ω → ℝ} (hV : Tight V P) (hW : Tight W P) : Tight (fun j ω => V j ω + W j ω) P := by
  intro ε hε
  obtain ⟨A, hA⟩ := hV (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨B, hB⟩ := hW (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨A + B, fun j => ?_⟩
  have hs : {ω | A + B < V j ω + W j ω} ⊆ {ω | A < V j ω} ∪ {ω | B < W j ω} := by
    intro ω (hω : A + B < V j ω + W j ω)
    by_contra c
    rw [mem_union, not_or] at c
    exact absurd hω (not_lt.2 (add_le_add (not_lt.1 c.1) (not_lt.1 c.2)))
  calc P _ ≤ P {ω | A < V j ω} + P {ω | B < W j ω} := (measure_mono hs).trans (measure_union_le _ _)
    _ ≤ ε / 2 + ε / 2 := add_le_add (hA j) (hB j)
    _ = ε := ENNReal.add_halves ε

theorem tight_mul {V W : ℕ → Ω → ℝ} (hV : Tight V P) (hW : Tight W P) (hW0 : ∀ j ω, 0 ≤ W j ω) : Tight (fun j ω => V j ω * W j ω) P := by
  intro ε hε
  obtain ⟨A, hA⟩ := hV (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨B, hB⟩ := hW (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨max A 0 * max B 0, fun j => ?_⟩
  have hs : {ω | max A 0 * max B 0 < V j ω * W j ω} ⊆ {ω | A < V j ω} ∪ {ω | B < W j ω} := by
    intro ω (hω : max A 0 * max B 0 < V j ω * W j ω)
    by_contra c
    rw [mem_union, not_or] at c
    exact absurd hω (not_lt.2 (mul_le_mul ((not_lt.1 c.1).trans (le_max_left _ _))
      ((not_lt.1 c.2).trans (le_max_left _ _)) (hW0 j ω) (le_max_right _ _)))
  calc P _ ≤ P {ω | A < V j ω} + P {ω | B < W j ω} := (measure_mono hs).trans (measure_union_le _ _)
    _ ≤ ε / 2 + ε / 2 := add_le_add (hA j) (hB j)
    _ = ε := ENNReal.add_halves ε

theorem tight_sum {ι : Type*} (t : Finset ι) {V : ι → ℕ → Ω → ℝ} [IsFiniteMeasure P] (hV : ∀ i ∈ t, Tight (V i) P) :
    Tight (fun j ω => ∑ i ∈ t, V i j ω) P := by
  classical
  induction t using Finset.induction with
  | empty => simpa using tight_one (P := P) (V := fun _ => (0 : ℝ)) aemeasurable_const
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact tight_add (hV a (Finset.mem_insert_self _ _)) (ih fun i hi => hV i (Finset.mem_insert_of_mem hi))

/-- A function of fields which all have the law of the first one stays tight under a density. -/
theorem tight_law {Q : Measure Ω} [IsFiniteMeasure P] (hPQ : P ≪ Q) [SigmaFinite Q] {Y : Ω → HField} (hY : Measurable Y)
    {μ : Measure HField} [IsFiniteMeasure μ] (hμ : Q.map Y = μ) {T : ℕ → HField → HField}
    (hT : ∀ j, MeasurePreserving (T j) μ μ) {V : HField → ℝ} (hV : Measurable V) :
    Tight (fun j ω => V (T j (Y ω))) P := by
  intro ε hε
  have hfin : ∫⁻ ω, P.rnDeriv Q ω ∂Q ≠ ⊤ := by
    rw [Measure.lintegral_rnDeriv hPQ]
    exact measure_ne_top _ _
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin hε.ne'
  have h1 : min δ 1 ≠ 0 := (lt_min hδ one_pos).ne'
  have h2 : min δ 1 ≠ ⊤ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  obtain ⟨M, hM⟩ := tight_one (P := μ) hV.aemeasurable (min δ 1 / 2) (ENNReal.half_pos h1)
  refine ⟨M, fun j => ?_⟩
  have hS : MeasurableSet {h : HField | M < V h} := measurableSet_lt measurable_const hV
  have hQ : Q {ω | M < V (T j (Y ω))} ≤ min δ 1 / 2 := by
    have e : Q {ω | M < V (T j (Y ω))} = μ {h | M < V h} := by
      rw [← (hT j).measure_preimage hS.nullMeasurableSet, ← hμ, Measure.map_apply hY ((hT j).measurable hS)]
      rfl
    rw [e]
    exact hM j
  have hlt : Q {ω | M < V (T j (Y ω))} < δ := (hQ.trans_lt (ENNReal.half_lt_self h1 h2)).trans_le (min_le_left _ _)
  have := hsmall _ hlt
  rw [Measure.setLIntegral_rnDeriv hPQ] at this
  exact this.le

theorem measure_tendsto_of_tight {E : Type*} [SeminormedAddCommGroup E] {Δ : ℕ → Ω → E} {δ : ℕ → ℝ}
    {W : ℕ → Ω → ℝ} (hW : Tight W P) (hδ : Tendsto δ atTop (𝓝 0)) (hδ0 : ∀ j, 0 ≤ δ j)
    (h : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ‖Δ j ω‖ ≤ δ j * W j ω) : TendstoInMeasure P Δ atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro η hη
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨M, hM⟩ := hW ε hε
  have hsm : ∀ᶠ j in atTop, δ j * max M 0 < η := by
    have : Tendsto (fun j => δ j * max M 0) atTop (𝓝 0) := by simpa using hδ.mul_const (max M 0)
    exact this.eventually (eventually_lt_nhds hη)
  filter_upwards [h, hsm] with j hj hj'
  refine le_trans (measure_mono_ae ?_) (hM j)
  filter_upwards [hj] with ω hω
  intro hmem
  have h1 : η ≤ ‖Δ j ω - (0 : Ω → E) ω‖ := hmem
  rw [Pi.zero_apply, sub_zero] at h1
  show M < W j ω
  by_contra c
  exact absurd ((h1.trans hω).trans (mul_le_mul_of_nonneg_left ((not_lt.1 c).trans (le_max_left _ _)) (hδ0 j)))
    (not_le.2 hj')

end MoT.Pf.S24_N14
