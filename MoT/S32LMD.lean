import MoT.S32LMC
import MoT.S32L6CD

/-!
# 32.L6a, part D: a measurable enumeration of the gaps and of the jumps in them

The gap number `i` is the one which contains the `i`-th time `q i` of a dense sequence and no earlier `q j`. No measure here: the paths are
right continuous with left limits, and the clocks are clocks, at every sample point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32LM

open MoT.Lev MoT.Sk31 MoT.S32L6C MoT.Pf.S02_B3b

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℝ≥0 → Ω → ℝ} {m : ℝ≥0 → Ω → ℝ≥0} {F : Ω → Set ℝ≥0}

/-! ## Values at random times -/

theorem meas_nat {E : Type*} [MeasurableSpace E] {Z : ℕ → Ω → E} (hZ : ∀ n, Measurable (Z n)) {k : Ω → ℕ} (hk : Measurable k) :
    Measurable fun ω => Z (k ω) ω :=
  (measurable_from_prod_countable_left (f := fun z : Ω × ℕ => Z z.2 z.1) hZ).comp (measurable_id.prodMk hk)

theorem meas_eval (hX : ∀ t, Measurable (X t)) (hc : ∀ ω, IsCadlag (path X ω)) {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    Measurable fun ω => X (τ ω) ω := by
  refine measurable_of_tendsto_metrizable (f := fun n ω => X (up n (τ ω)) ω) (fun n => ?_) (tendsto_pi_nhds.2 fun ω => ?_)
  · exact meas_nat (Z := fun k => X (((k : ℝ≥0) + 1) * hh n)) (fun k => hX _) (Nat.measurable_floor.comp (hτ.mul_const _))
  · exact tendsto_right (hc ω) (tendsto_of_between (fun n => (lt_up n _).le) fun n => up_le n _) (.of_forall fun n => (lt_up n _).le)

theorem meas_leftLim (hX : ∀ t, Measurable (X t)) (hc : ∀ ω, IsCadlag (path X ω)) {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    Measurable fun ω => Function.leftLim (path X ω) (τ ω) := by
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) ω => X (τ ω - 1 / ((n : ℝ≥0) + 1)) ω)
    (fun n => meas_eval hX hc (hτ.sub_const _)) (tendsto_pi_nhds.2 fun ω => ?_)
  rcases eq_or_ne (τ ω) 0 with h | h
  · have h0 : 𝓝[<] (0 : ℝ≥0) = ⊥ := by simp
    simp only [h, zero_tsub, leftLim_eq_of_eq_bot _ h0]
    exact tendsto_const_nhds
  · refine tendsto_left (hc ω) ?_ (.of_forall fun n => tsub_lt_self (pos_iff_ne_zero.2 h) (inv_pos_nn n))
    have h1 : Tendsto (fun n : ℕ => τ ω - 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 (τ ω - 0)) :=
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    rwa [tsub_zero] at h1

theorem meas_invL (hm : ∀ t, Measurable (m t)) (hc : ∀ ω, IsClock (F ω) (path m ω)) {v : Ω → ℝ≥0} (hv : Measurable v) :
    Measurable fun ω => invL (path m ω) (v ω) := by
  refine measurable_of_Iic fun t => ?_
  have e : (fun ω => invL (path m ω) (v ω)) ⁻¹' Iic t = {ω | v ω ≤ m t ω} := by
    ext ω
    exact Pf.S02_B6b.invL_le_iff (hc ω) (v ω) t
  rw [e]
  exact measurableSet_le hv (hm t)

theorem meas_invR (hm : ∀ t, Measurable (m t)) (hc : ∀ ω, IsClock (F ω) (path m ω)) {v : Ω → ℝ≥0} (hv : Measurable v) :
    Measurable fun ω => invR (path m ω) (v ω) := by
  refine measurable_of_Iio fun t => ?_
  have e : (fun ω => invR (path m ω) (v ω)) ⁻¹' Iio t = ⋃ n, ⋃ (_ : q n < t), {ω | v ω < m (q n) ω} := by
    ext ω
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · intro h
      obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt ((hc ω).top.eventually_gt_atTop (v ω)).exists h
      obtain ⟨n, h1, h2⟩ := exists_q hst
      exact ⟨n, h2, lt_of_lt_of_le hs ((hc ω).mono h1.le)⟩
    · rintro ⟨n, h1, h2⟩
      exact (csInf_le (OrderBot.bddBelow {t | v ω < path m ω t}) h2).trans_lt h1
  rw [e]
  exact .iUnion fun n => .iUnion fun _ => measurableSet_lt hv (hm _)

theorem meas_back (hX : ∀ t, Measurable (X t)) (hc : ∀ ω, IsCadlag (path X ω)) {L T : Ω → ℝ≥0} (hL : Measurable L) (hT : Measurable T) :
    Measurable fun ω => back (path X ω) (L ω) (T ω) :=
  measurable_pi_iff.2 fun s => Measurable.ite (measurableSet_lt measurable_const (hT.sub hL))
    ((meas_leftLim hX hc (hT.sub_const s)).sub (meas_eval hX hc hL)) measurable_const

/-! ## The gaps -/

/-- The label of the interval of `q i`. -/
def lab (m : ℝ≥0 → Ω → ℝ≥0) (i : ℕ) (ω : Ω) : ℝ≥0 := m (q i) ω

/-- The time `q i` is inside the interval of its label. -/
def Ins (m : ℝ≥0 → Ω → ℝ≥0) (i : ℕ) : Set Ω := {ω | invL (path m ω) (lab m i ω) < q i ∧ q i < invR (path m ω) (lab m i ω)}

/-- The gap of `q i` contains no earlier `q j`. -/
def Ev (m : ℝ≥0 → Ω → ℝ≥0) (i : ℕ) : Set Ω := Ins m i ∩ ⋂ j, ⋂ (_ : j < i), (Ins m j ∩ {ω | lab m j ω = lab m i ω})ᶜ

theorem measurableSet_Ev (hm : ∀ t, Measurable (m t)) (hc : ∀ ω, IsClock (F ω) (path m ω)) (i : ℕ) : MeasurableSet (Ev m i) := by
  have h : ∀ i, MeasurableSet (Ins m i) := fun i => by
    have h1 : Measurable fun ω => invL (path m ω) (lab m i ω) := meas_invL hm hc (hm (q i))
    have h2 : Measurable fun ω => invR (path m ω) (lab m i ω) := meas_invR hm hc (hm (q i))
    have h3 : MeasurableSet {ω | q i < invR (path m ω) (lab m i ω)} := measurableSet_lt measurable_const h2
    exact (measurableSet_lt h1 measurable_const).inter h3
  exact (h i).inter (.iInter fun j => .iInter fun _ => ((h j).inter (measurableSet_eq_fun (hm _) (hm _))).compl)

omit [MeasurableSpace Ω] in
theorem bij_lab (hc : ∀ ω, IsClock (F ω) (path m ω)) (ω : Ω) : BijOn (fun i => lab m i ω) {i | ω ∈ Ev m i} (gapLabels (path m ω)) := by
  refine ⟨fun i hi => hi.1.1.trans hi.1.2, ?_, fun v hv => ?_⟩
  · have key : ∀ i j, ω ∈ Ev m i → ω ∈ Ev m j → lab m i ω = lab m j ω → ¬ i < j := fun i j hi hj e hij =>
      mem_iInter₂.1 hj.2 i hij ⟨hi.1, e⟩
    exact fun i hi j hj e => le_antisymm (not_lt.1 (key j i hj hi e.symm)) (not_lt.1 (key i j hi hj e))
  · have hex : ∃ i, invL (path m ω) v < q i ∧ q i < invR (path m ω) v := exists_q hv
    have hs := Nat.find_spec hex
    have e : lab m (Nat.find hex) ω = v := clock_const (hc ω) hs.1.le hs.2.le
    refine ⟨Nat.find hex, ⟨?_, mem_iInter₂.2 fun j hj h => Nat.find_min hex hj ?_⟩, e⟩
    · show invL (path m ω) (lab m _ ω) < _ ∧ _ < invR (path m ω) (lab m _ ω)
      rw [e]; exact hs
    · have h1 : invL (path m ω) (lab m j ω) < q j ∧ q j < invR (path m ω) (lab m j ω) := h.1
      have h2 : lab m j ω = lab m (Nat.find hex) ω := h.2
      rwa [h2, e] at h1

omit [MeasurableSpace Ω] in
/-- A point measure over an enumeration of the labels. -/
theorem sum_enum {S : Type*} [MeasurableSpace S] {J : Set ℝ≥0} {E : ℕ → Set Ω} {ω : Ω} {l : ℕ → ℝ≥0} (h : BijOn l {i | ω ∈ E i} J)
    {g : ℕ → Ω → ℝ≥0 × S} {r : ℝ≥0 → S} (hg : ∀ i, ω ∈ E i → g i ω = (l i, r (l i))) :
    Measure.sum (fun i => (E i).indicator (fun ω => Measure.dirac (g i ω)) ω) = markMeasure J r := by
  ext A hA
  rw [markMeasure, Measure.sum_apply _ hA, Measure.sum_apply _ hA, ← (h.equiv l).tsum_eq]
  refine Eq.trans (tsum_congr fun i => ?_) (tsum_subtype {i | ω ∈ E i} (fun i => Measure.dirac (l i, r (l i)) A)).symm
  by_cases hi : ω ∈ E i
  · rw [indicator_of_mem hi, indicator_of_mem (show i ∈ {i | ω ∈ E i} from hi), hg i hi]
  · rw [indicator_of_notMem hi, indicator_of_notMem (show i ∉ {i | ω ∈ E i} from hi)]
    rfl

/-- The record without marks of the gap `i`, with its label. -/
def rec0 (X : ℝ≥0 → Ω → ℝ) (m : ℝ≥0 → Ω → ℝ≥0) (i : ℕ) (ω : Ω) : ℝ≥0 × ℝ × ℝ × (ℝ≥0 → ℝ) :=
  (lab m i ω, plainRec (path m ω) (path X ω) (lab m i ω))

theorem meas_rec0 (hX : ∀ t, Measurable (X t)) (hcX : ∀ ω, IsCadlag (path X ω)) (hm : ∀ t, Measurable (m t))
    (hc : ∀ ω, IsClock (F ω) (path m ω)) (i : ℕ) : Measurable (rec0 X m i) := by
  have hL := meas_invL hm hc (hm (q i))
  have hR := meas_invR hm hc (hm (q i))
  exact (hm (q i)).prodMk (((meas_leftLim hX hcX hR).sub (meas_eval hX hcX hL)).prodMk
    (((meas_eval hX hcX hL).sub (meas_eval hX hcX hR)).prodMk (meas_back hX hcX hL hR)))

/-- The times of the marks of the gap `i`: the right end, and the jumps inside by decreasing size. -/
def slot (X : ℝ≥0 → Ω → ℝ) (m : ℝ≥0 → Ω → ℝ≥0) (i : ℕ) : Option ℕ → Ω → ℝ≥0
  | none, ω => invR (path m ω) (lab m i ω)
  | some k, ω => invR (path m ω) (lab m i ω) - timeC k (code (rec0 X m i ω).2.2.2)

theorem meas_slot (hX : ∀ t, Measurable (X t)) (hcX : ∀ ω, IsCadlag (path X ω)) (hm : ∀ t, Measurable (m t))
    (hc : ∀ ω, IsClock (F ω) (path m ω)) (i : ℕ) (o : Option ℕ) : Measurable (slot X m i o) := by
  cases o with
  | none => exact meas_invR hm hc (hm (q i))
  | some k =>
    have h : Measurable fun ω => timeC k (code (rec0 X m i ω).2.2.2) :=
      (measurable_timeC k).comp (measurable_code.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp (meas_rec0 hX hcX hm hc i)))))
    have h2 : Measurable fun ω => invR (path m ω) (lab m i ω) := meas_invR hm hc (hm (q i))
    exact h2.sub h

/-! ## What the slots are, at a good sample point -/

/-- The size of the `k`-th jump of a path, from its code. -/
def size (k : ℕ) (c : ℕ → ℝ) : ℝ := if HasRank k c then (sizeC k c).toReal else 0

theorem measurable_size (k : ℕ) : Measurable (size k) :=
  Measurable.ite (measurableSet_hasRank k) (measurable_sizeC k).ennreal_toReal measurable_const

theorem size_eq {V : ℝ≥0 → ℝ} (hV : IsCadlag V) (k : ℕ) : jump V (rankJump V k) = size k (code V) := by
  obtain ⟨h1, h2⟩ := rank_main hV k
  by_cases h : HasRank k (code V)
  · rw [(h2 h).2, size, ite_eq_left h]
  · rw [size, ite_eq_right h]
    by_contra hne
    have h3 : rankSet V k = ∅ := by
      by_contra hn
      have hr : 0 < jump V (rankJump V k) := by
        obtain ⟨r, hr⟩ := nonempty_iff_ne_empty.2 hn
        have hr0 : 0 < jump V r := hr.1
        have h4 := (mem_rankSet hV hr0).1 hr
        have e := sizeC_eq hV hr
        refine h1.1 ⟨by rw [e]; exact ENNReal.ofReal_pos.2 hr0, by rw [e]; exact ENNReal.ofReal_ne_top, by rw [e]; exact h4.1,
          by rw [e]; exact h4.2, ?_⟩
        obtain ⟨j, hj, -⟩ := exists_q (lt_add_one r)
        exact ⟨j, by rw [e, ENNReal.toReal_ofReal hr0.le, hit_iff hV hr0]; exact ⟨r, hj.le, rfl⟩⟩
      exact h (h1.2 hr)
    rw [rankJump_eq, h3, NNReal.sInf_empty, jump_zero] at hne
    exact hne rfl

omit [MeasurableSpace Ω] in
/-- At a good sample point the slots of a gap are `T_v` and `T_v - rankJump V k`; they are times of downward jumps in `(T_{v-}, T_v]`, all
different, and the sizes of the jumps are `a + d` and `size k (code V)`. -/
theorem slot_spec {i : ℕ} {ω : Ω} (hi : ω ∈ Ev m i) (h : JumpPath (path X ω)) (hL : LadderPath (path X ω))
    (hc : IsClock (infSet (path X ω)) (path m ω)) :
    (∀ o, slot X m i o ω ∈ Ioc (invL (path m ω) (lab m i ω)) (invR (path m ω) (lab m i ω)) ∧ jump (path X ω) (slot X m i o ω) < 0) ∧
    Function.Injective (fun o => slot X m i o ω) ∧
    -jump (path X ω) (slot X m i none ω) = (rec0 X m i ω).2.1 + (rec0 X m i ω).2.2.1 ∧
    ∀ k, slot X m i (some k) ω = invR (path m ω) (lab m i ω) - rankJump (backExc (path m ω) (path X ω) (lab m i ω)) k ∧
      -jump (path X ω) (slot X m i (some k) ω) = size k (code (rec0 X m i ω).2.2.2) := by
  have hv : lab m i ω ∈ gapLabels (path m ω) := hi.1.1.trans hi.1.2
  have hlt : invL (path m ω) (lab m i ω) < invR (path m ω) (lab m i ω) := hv
  obtain ⟨r1, r2, -⟩ := back_rank h hlt
  have hV : IsCadlag (backExc (path m ω) (path X ω) (lab m i ω)) := back_cadlag h.cadlag _ _
  have hs : ∀ k, slot X m i (some k) ω = invR (path m ω) (lab m i ω) - rankJump (backExc (path m ω) (path X ω) (lab m i ω)) k := fun k => by
    have h1 := (rank_main hV k).1.2 (by
      have := r1 k
      exact (neg_pos.2 this.2.2.1).trans_eq this.2.2.2.symm)
    exact congrArg (fun r => invR (path m ω) (lab m i ω) - r) ((rank_main hV k).2 h1).1.symm
  have hend : jump (path X ω) (invR (path m ω) (lab m i ω)) < 0 := by
    obtain ⟨-, a, b, -⟩ := hL.gap _ _ (gap_of_label hc h.nice.zero_mem hv)
    show path X ω _ - _ < 0
    linarith
  have hin : ∀ k, slot X m i (some k) ω ∈ Ioo (invL (path m ω) (lab m i ω)) (invR (path m ω) (lab m i ω)) := fun k => by
    rw [hs k]
    exact ⟨lt_tsub_comm.1 (r1 k).2.1, tsub_lt_self (zero_le.trans_lt hlt) (r1 k).1⟩
  refine ⟨fun o => ?_, ?_, ?_, fun k => ⟨hs k, ?_⟩⟩
  · cases o with
    | none => exact ⟨⟨hlt, le_rfl⟩, hend⟩
    | some k => exact ⟨⟨(hin k).1, (hin k).2.le⟩, by rw [hs k]; exact (r1 k).2.2.1⟩
  · rintro (_ | k) (_ | l) e
    · rfl
    · exact absurd e.symm (hin l).2.ne
    · exact absurd e (hin k).2.ne
    · have e' : slot X m i (some k) ω = slot X m i (some l) ω := e
      rw [hs k, hs l] at e'
      exact congrArg some (r2 e')
  · show -jump (path X ω) (invR (path m ω) (lab m i ω)) =
      preHeight (path m ω) (path X ω) (lab m i ω) + undershoot (path m ω) (path X ω) (lab m i ω)
    rw [jump, preHeight, undershoot]; ring
  · rw [hs k]
    exact (r1 k).2.2.2.symm.trans (size_eq hV k)

end MoT.S32LM
