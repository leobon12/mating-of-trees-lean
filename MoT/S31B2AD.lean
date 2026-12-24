import MoT.S35Z2BB
import MoT.S35J1

/-!
# 31.B2a, part D: the lists after `u` have the law of the lists

This is the invariance of the code of the figure under the signed shift (35.J1, `S35J1.code_law`, from 35.S1), read on the positive half-axis: the lists of the chord are the part of the
code after time `0`, and the shifted lists are this part of the shifted code (`down_join`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B2A

open MoT.Sk31 MoT.Sk35 MoT.S35J1

theorem meas_restrict {S : Type} [MeasurableSpace S] {A : Set S} (hA : MeasurableSet A) : Measurable fun m : Measure S => m.restrict A := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp only [Measure.restrict_apply hB]
  exact Measure.measurable_coe (hB.inter hA)

section Lists
variable {𝓓 : Type} [MeasurableSpace 𝓓]

/-- The part of a two-sided list after the time `0`, as a one-sided list. -/
def down (M : Measure (ℝ × ℝ × 𝓓)) : Measure (ℝ≥0 × ℝ × 𝓓) := (M.restrict {q | 0 < q.1}).map fun q => (q.1.toNNReal, q.2)

theorem meas_pos : MeasurableSet {q : ℝ × ℝ × 𝓓 | 0 < q.1} := measurableSet_lt measurable_const measurable_fst

theorem meas_nn : Measurable fun q : ℝ × ℝ × 𝓓 => (q.1.toNNReal, q.2) := measurable_fst.real_toNNReal.prodMk measurable_snd

theorem measurable_down : Measurable (down (𝓓 := 𝓓)) :=
  (Measure.measurable_map _ meas_nn).comp (meas_restrict meas_pos)

theorem meas_after (u : ℝ≥0) : MeasurableSet {q : ℝ≥0 × ℝ × 𝓓 | u < q.1} := measurableSet_lt measurable_const measurable_fst

theorem meas_sub (u : ℝ≥0) : Measurable fun q : ℝ≥0 × ℝ × 𝓓 => (q.1 - u, q.2) := (measurable_fst.sub_const u).prodMk measurable_snd

theorem down_join (N M : Measure (ℝ≥0 × ℝ × 𝓓)) (u : ℝ≥0) :
    down ((joinList N M).map fun q => (q.1 - (u : ℝ), q.2)) = shiftList u N := by
  have hs : Measurable fun q : ℝ × ℝ × 𝓓 => (q.1 - (u : ℝ), q.2) := (measurable_fst.sub_const _).prodMk measurable_snd
  ext A hA
  unfold down shiftList joinList
  have h1 := (meas_nn hA).inter (meas_pos (𝓓 := 𝓓))
  rw [Measure.map_apply meas_nn hA, Measure.restrict_apply (meas_nn hA), Measure.map_apply hs h1, Measure.add_apply,
    Measure.map_apply meas_up (hs h1), Measure.map_apply meas_down (hs h1), Measure.map_apply (meas_sub u) hA,
    Measure.restrict_apply (meas_sub u hA)]
  have e2 : (fun q : ℝ≥0 × ℝ × 𝓓 => (-(q.1 : ℝ), q.2)) ⁻¹' ((fun q : ℝ × ℝ × 𝓓 => (q.1 - (u : ℝ), q.2)) ⁻¹'
      ((fun q : ℝ × ℝ × 𝓓 => (q.1.toNNReal, q.2)) ⁻¹' A ∩ {q | 0 < q.1})) = ∅ := by
    refine eq_empty_of_forall_notMem fun q hq => ?_
    have h2 : 0 < -(q.1 : ℝ) - u := hq.2
    have := q.1.coe_nonneg; have := u.coe_nonneg
    linarith
  rw [e2, measure_empty, add_zero]
  congr 1
  ext q
  have h3 : (0 : ℝ) < (q.1 : ℝ) - u ↔ u < q.1 := by rw [sub_pos, NNReal.coe_lt_coe]
  simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, h3, ← NNReal.sub_def]

theorem down_join_zero {N : Measure (ℝ≥0 × ℝ × 𝓓)} (M : Measure (ℝ≥0 × ℝ × 𝓓)) (h : N {q | q.1 = 0} = 0) : down (joinList N M) = N := by
  have h1 := down_join N M 0
  have e : (fun q : ℝ × ℝ × 𝓓 => (q.1 - ((0 : ℝ≥0) : ℝ), q.2)) = id := by funext q; simp
  rw [e, Measure.map_id] at h1
  rw [h1]
  unfold shiftList
  have e' : (fun q : ℝ≥0 × ℝ × 𝓓 => (q.1 - 0, q.2)) = id := by funext q; simp
  rw [e', Measure.map_id]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  have h2 : ∀ᵐ q ∂N, ¬ q.1 = 0 := by rw [ae_iff]; simpa only [not_not] using h
  filter_upwards [h2] with q hq
  exact pos_iff_ne_zero.2 hq

theorem mark_zero (y : ℝ≥0 → ℝ) (d : ℝ≥0 → ℝ × 𝓓) : Lev.markMeasure {t | Lev.jump y t < 0} d {q | q.1 = 0} = 0 := by
  unfold Lev.markMeasure
  have hA : MeasurableSet {q : ℝ≥0 × ℝ × 𝓓 | q.1 = 0} := measurable_fst (measurableSet_singleton 0)
  rw [Measure.sum_apply _ hA, ENNReal.tsum_eq_zero]
  intro v
  rw [Measure.dirac_apply' _ hA, indicator_of_notMem]
  intro h
  have h1 : Lev.jump y v < 0 := v.2
  rw [show (v : ℝ≥0) = 0 from h, jump_at_zero] at h1
  exact lt_irrefl _ h1

end Lists

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-- The part of the code of a side after `0`, as a function on codes. -/
def after (s : Zip.SideCode γ) : Measure (ℝ≥0 × ℝ × For.RDisk γ) := down s.list

theorem measurable_after : Measurable (after (γ := γ)) := by
  have hc : Measurable fun s : Zip.SideCode γ => (s.path, s.list) := comap_measurable _
  exact measurable_down.comp (measurable_snd.comp hc)

/-- What the code of a figure says about the lists, on one side. -/
theorem after_code (hγ : Zip.Range γ) {F : (e : Side) → Ω → For.Forest γ e.opp} (H : Zip.Full γ P h c F) (u : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ e, after ((figOf h c F ω).code e) = Zip.cutList γ (h ω, c ω) e ∧
      after ((figOf h c F ω).code.shift u e) = shiftList u (Zip.cutList γ (h ω, c ω) e) := by
  obtain ⟨a1, a2, -⟩ := MoT.Sk33.n33_2 hγ H.setting
  have b1 : ∀ᵐ ω ∂P, ∀ e, IsCadlag (Zip.netPath γ (h ω, c ω) e) ∧ Zip.netPath γ (h ω, c ω) e 0 = 0 := by
    refine ae_all_iff.2 fun e => ?_
    filter_upwards [(a1 e).cadlag, (a1 e).zero] with ω h1 h2
    refine ⟨?_, neg_eq_zero.1 h2⟩
    have h3 : Zip.netPath γ (h ω, c ω) e = fun t => -Lev.path (fun u ω => -Zip.netPath γ (h ω, c ω) e u) ω t := funext fun t => (neg_neg _).symm
    rw [h3]
    exact ⟨fun t => (h1.1 t).neg, fun t => by obtain ⟨l, hl⟩ := h1.2 t; exact ⟨-l, hl.neg⟩⟩
  have b2 : ∀ᵐ ω ∂P, ∀ e, (F e ω).path 0 = 0 := by
    refine ae_all_iff.2 fun e => ?_
    exact Zip.HasLawOn.ae (S35Z2B.forest_law hγ H e) (MoT.S27FO.path_isPosStable (s := e.opp) hγ).zero
  filter_upwards [a2, b1, b2, S35Z2B.ae_cadlag hγ H] with ω k1 k2 k3 k4 e
  have hl : Zip.cutList γ (h ω, c ω) e = Lev.markMeasure {u | Lev.jump (Zip.netPath γ (h ω, c ω) e) u < 0}
      fun u => (-Lev.jump (Zip.netPath γ (h ω, c ω) e) u, Zip.markAt γ (h ω, c ω) e u) := k1 e
  have h1 := fallList_two (k2 e).1 (k4 e) ((k2 e).2.trans (k3 e).symm) (Zip.markAt γ (h ω, c ω) e) (F e ω).disk
  rw [← hl] at h1
  have h2 : ((figOf h c F ω).code e).list = joinList (Zip.cutList γ (h ω, c ω) e)
      (Lev.markMeasure (Lev.jumps (F e ω).path) fun t => (Lev.jump (F e ω).path t, (F e ω).disk t)) := by
    rw [S35Z2B.code_eq]; exact h1
  constructor
  · unfold after
    rw [h2]
    exact down_join_zero _ (by rw [hl]; exact mark_zero _ _)
  · have h3 : ((figOf h c F ω).code.shift u e).list = ((figOf h c F ω).code e).list.map fun q => (q.1 - (u : ℝ), q.2) :=
      fallList_shift ((figOf h c F ω).code e).path ((figOf h c F ω).code e).mark u
    unfold after
    rw [h3, h2, down_join]

/-- The lists are measurable for the law of the setting. -/
theorem aemeasurable_lists (hγ : Zip.Range γ) :
    AEMeasurable (lists γ) ((thickField γ (Zip.topW γ)).prod (adjLaw (Zip.ctr γ) 0 0)) := by
  have hP := Zip.isProb_chord (show 0 < Zip.ctr γ by linarith [(Zip.ctr_range hγ).1])
  have H : Zip.Setting γ ((thickField γ (Zip.topW γ)).prod (adjLaw (Zip.ctr γ) 0 0)) Prod.fst Prod.snd :=
    ⟨inferInstance, measurable_id.aemeasurable, Measure.map_id⟩
  exact (MoT.Sk33.n33_2 hγ H).2.2.2.2.2.2.1

theorem measurable_shiftList {S : Type} [MeasurableSpace S] (u : ℝ≥0) : Measurable (shiftList (S := S) u) :=
  (Measure.measurable_map _ ((measurable_fst.sub_const u).prodMk measurable_snd)).comp
    (meas_restrict (measurableSet_lt measurable_const measurable_fst))

/-- **The two lists after `u` have the joint law of the two lists.** -/
theorem lists_ident (hγ : Zip.Range γ) (H : Zip.Setting γ P h c) (u : ℝ≥0) :
    IdentDistrib (fun ω => Prod.map (shiftList u) (shiftList u) (lists γ (h ω, c ω))) (fun ω => lists γ (h ω, c ω)) P P := by
  set μ := (thickField γ (Zip.topW γ)).prod (adjLaw (Zip.ctr γ) 0 0) with hμ
  have hP := Zip.isProb_chord (show 0 < Zip.ctr γ by linarith [(Zip.ctr_range hγ).1])
  have hL := aemeasurable_lists hγ
  have hS : Measurable (Prod.map (shiftList (S := ℝ × For.RDisk γ) u) (shiftList (S := ℝ × For.RDisk γ) u)) :=
    (measurable_shiftList u).prodMap (measurable_shiftList u)
  -- a figure with this upper surface
  let Q := μ.prod ((For.forestLaw γ Side.left.opp).prod (For.forestLaw γ Side.right.opp))
  let F : (e : Side) → Fig γ → For.Forest γ e.opp := fun e q => q.low e
  have HF : Zip.Full γ Q (fun q : Fig γ => q.1.1) (fun q => q.1.2) F := ⟨inferInstance, measurable_id.aemeasurable, Measure.map_id⟩
  have hJ := (MoT.S35J1.code_law hγ HF).2.2.2.2 u
  have hA : Measurable fun s : Zip.Code γ => (after (s .left), after (s .right)) :=
    (measurable_after.comp (measurable_pi_apply Side.left)).prodMk (measurable_after.comp (measurable_pi_apply Side.right))
  have h1 := hJ.comp hA
  have h2 := after_code hγ HF u
  have e1 : Q.map (fun q => Prod.map (shiftList u) (shiftList u) (lists γ q.1)) = Q.map fun q => lists γ q.1 := by
    refine (Measure.map_congr ?_).trans (h1.map_eq.trans (Measure.map_congr ?_))
    · filter_upwards [h2] with q hq
      exact Prod.ext (hq .left).2.symm (hq .right).2.symm
    · filter_upwards [h2] with q hq
      exact Prod.ext (hq .left).1 (hq .right).1
  have hQ : HasLawOn Q (fun q : Fig γ => q.1) μ := (IsProj.fst μ _).law
  have g : AEMeasurable (fun x => Prod.map (shiftList u) (shiftList u) (lists γ x)) μ := hS.comp_aemeasurable hL
  have cm : ∀ {f : HField × Curve → Measure (ℝ≥0 × ℝ × For.RDisk γ) × Measure (ℝ≥0 × ℝ × For.RDisk γ)}, AEMeasurable f μ →
      AEMeasurable (fun ω => f (h ω, c ω)) P := fun hf => by
    rw [hμ, ← H.law.2] at hf; exact hf.comp_aemeasurable H.law.1
  refine ⟨cm g, cm hL, ?_⟩
  rw [map_comp H.law g, map_comp H.law hL, ← map_comp hQ g, ← map_comp hQ hL]
  exact e1

end MoT.S31B2A
