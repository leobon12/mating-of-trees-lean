import MoT.S24N6CB
import MoT.S04C2BA
import MoT.S33P3AC
import MoT.S24N6CN

/-!
# 24.N6b1, part C: everything read from the list is Borel

`hit`, `val` of part B are Borel in (list, end of the prefix, uniform variable); the length of the right bank is an s-finite kernel (`exists_bankKer`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N6C

open MoT.Lev MoT.Sk24

/-! ## Entries of a list -/

section Opt

variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]

theorem measurableSet_none : MeasurableSet ({none} : Set (Option X)) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)

theorem measurable_getD (d : X) : Measurable fun o : Option X => o.getD d := fun B hB => by
  have e : (fun o : Option X => o.getD d) ⁻¹' B = (if d ∈ B then {none} else ∅) ∪ some '' B := by
    ext o
    cases o with
    | none => split_ifs with h <;> simp [h]
    | some x => split_ifs with h <;> simp
  rw [e]
  refine MeasurableSet.union ?_ (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, hB, rfl⟩))
  split_ifs
  · exact measurableSet_none
  · exact .empty

theorem measurableSet_isSome : MeasurableSet {o : Option X | o.isSome} := by
  have e : {o : Option X | o.isSome} = {none}ᶜ := by ext o; cases o <;> simp
  rw [e]; exact measurableSet_none.compl

/-- A function of a parameter and of the object, `0` if there is none. -/
theorem measurable_elim₂ (d : X) {f : Θ → X → ℝ≥0∞} (hf : Measurable fun q : Θ × X => f q.1 q.2) :
    Measurable fun q : Θ × Option X => q.2.elim 0 (f q.1) := by
  have e : (fun q : Θ × Option X => q.2.elim 0 (f q.1)) = fun q => if q.2.isSome then f q.1 (q.2.getD d) else 0 := by
    funext q; obtain ⟨t, o⟩ := q; cases o <;> simp
  rw [e]
  exact Measurable.ite (measurable_snd measurableSet_isSome) (hf.comp (measurable_fst.prodMk ((measurable_getD d).comp measurable_snd)))
    measurable_const

end Opt

theorem measurable_entry (n : ℕ) : Measurable fun r : Lst => entry r n :=
  (measurable_getD _).comp ((measurable_option_map measurable_snd).comp (measurable_pi_apply n))

theorem measurable_lab (n : ℕ) : Measurable fun r : Lst => lab r n :=
  (measurable_getD _).comp ((measurable_option_map measurable_fst).comp (measurable_pi_apply n))

theorem measurableSet_occ (n : ℕ) : MeasurableSet {r : Lst | occ r n} := by
  have h : Measurable fun r : Lst => r n := measurable_pi_apply n
  exact h measurableSet_isSome

theorem measurable_len (γ : ℝ) (i : Side) (n : ℕ) : Measurable fun r : Lst => len γ i r n :=
  (measurable_bank γ i).comp (measurable_fst.comp (measurable_entry n))

theorem measurable_tot (γ : ℝ) (i : Side) : Measurable fun q : Lst × ℝ => tot γ i q.1 q.2 :=
  Measurable.tsum fun n => Measurable.ite ((measurable_fst (measurableSet_occ n)).inter
    (measurableSet_le ((measurable_lab n).comp measurable_fst) measurable_snd)) ((measurable_len γ i n).comp measurable_fst) measurable_const

theorem measurable_below (γ : ℝ) (i : Side) : Measurable fun q : Lst × ℝ => below (occ q.1) (lab q.1) (len γ i q.1) q.2 :=
  Measurable.tsum fun n => Measurable.ite ((measurable_fst (measurableSet_occ n)).inter
    (measurableSet_lt ((measurable_lab n).comp measurable_fst) measurable_snd)) ((measurable_len γ i n).comp measurable_fst) measurable_const

theorem measurable_beg (γ : ℝ) (n : ℕ) : Measurable fun r : Lst => beg γ r n :=
  (measurable_below γ .right).comp (measurable_id.prodMk (measurable_lab n))

theorem part_apply (r : Lst) (a b : ℝ) {A : Set (ℝ × Dec hWin 1)} (hA : MeasurableSet A) :
    part r a b A = ∑' n, (r n).elim 0 fun p => if (a < p.1 ∧ p.1 < b) ∧ (p.1 - a, p.2) ∈ A then 1 else 0 := by
  rw [part, S04C2B.pointMeasure_apply _ hA]
  refine tsum_congr fun n => ?_
  unfold between
  cases r n with
  | none => rfl
  | some p => by_cases h : a < p.1 ∧ p.1 < b <;> simp [h, Set.indicator]

theorem measurable_part : Measurable fun q : Lst × ℝ × ℝ => part q.1 q.2.1 q.2.2 := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [part_apply _ _ _ hA]
  refine Measurable.tsum fun n => ?_
  have h1 : Measurable fun q : (ℝ × ℝ) × (ℝ × Dec hWin 1) => (if (q.1.1 < q.2.1 ∧ q.2.1 < q.1.2) ∧ (q.2.1 - q.1.1, q.2.2) ∈ A then 1 else 0 : ℝ≥0∞) := by
    have m1 : Measurable fun q : (ℝ × ℝ) × (ℝ × Dec hWin 1) => q.1.1 := measurable_fst.fst
    have m2 : Measurable fun q : (ℝ × ℝ) × (ℝ × Dec hWin 1) => q.1.2 := measurable_fst.snd
    have m3 : Measurable fun q : (ℝ × ℝ) × (ℝ × Dec hWin 1) => q.2.1 := measurable_snd.fst
    exact Measurable.ite (((measurableSet_lt m1 m3).inter (measurableSet_lt m3 m2)).inter
      (((m3.sub m1).prodMk measurable_snd.snd) hA)) measurable_const measurable_const
  exact (measurable_elim₂ (0, (0, fun _ => default)) (f := fun (t : ℝ × ℝ) (p : ℝ × Dec hWin 1) =>
    (if (t.1 < p.1 ∧ p.1 < t.2) ∧ (p.1 - t.1, p.2) ∈ A then 1 else 0 : ℝ≥0∞)) h1).comp
    (measurable_snd.prodMk ((measurable_pi_apply n).comp measurable_fst))

/-! ## The length of the right bank -/

theorem measurable_bankLen (γ : ℝ) (i : Side) {A : Set ℝ} (hA : MeasurableSet A) : Measurable fun h : HField => bankLen γ h i A := by
  have hm : Measurable fun x : ℝ => i.sign * x := measurable_const_mul _
  have e : (fun h : HField => bankLen γ h i A) = fun h => qLen γ h ((fun x => i.sign * x) ⁻¹' (A ∩ Ioi 0)) := funext fun h => by
    rw [bankLen, Measure.restrict_apply hA, Measure.map_apply hm (hA.inter measurableSet_Ioi)]
  rw [e]
  exact (Measure.measurable_coe (hm (hA.inter measurableSet_Ioi))).comp (S33P1.measurable_qLen γ)

theorem exists_bankKer (γ : ℝ) : ∃ κ : Kernel HField ℝ, IsSFiniteKernel κ ∧ ∀ h, κ h = bankLen γ h .right := by
  obtain ⟨κ, h1, h2⟩ := S33P3A.exists_ker (S33P1.measurable_qLen γ) measurable_ringNo
  have hm : Measurable fun x : ℝ => Side.right.sign * x := measurable_const_mul _
  refine ⟨(κ.map fun x => Side.right.sign * x).restrict (measurableSet_Ioi (a := (0 : ℝ))), inferInstance, fun h => ?_⟩
  rw [Kernel.restrict_apply, Kernel.map_apply _ hm, h2 h fun n => ring_fin γ h n]
  rfl

/-- The position is Borel in the field and the length. -/
theorem measurable_quant (γ : ℝ) : Measurable fun q : HField × ℝ => quant (bankLen γ q.1 .right) q.2 := by
  have hq : ∀ x : ℝ, MeasurableSet {q : HField × ℝ | ENNReal.ofReal q.2 ≤ bankLen γ q.1 .right (Ioc 0 x)} := fun x =>
    measurableSet_le (ENNReal.measurable_ofReal.comp measurable_snd) ((measurable_bankLen γ .right measurableSet_Ioc).comp measurable_fst)
  refine measurable_of_Iio fun x => ?_
  have e : (fun q : HField × ℝ => quant (bankLen γ q.1 .right) q.2) ⁻¹' Iio x =
      (⋃ p : ℚ, ⋃ (_ : 0 < (p : ℝ) ∧ (p : ℝ) < x), {q | ENNReal.ofReal q.2 ≤ bankLen γ q.1 .right (Ioc 0 (p : ℝ))}) ∪
        ((⋂ p : ℚ, ⋂ (_ : 0 < (p : ℝ)), {q | ENNReal.ofReal q.2 ≤ bankLen γ q.1 .right (Ioc 0 (p : ℝ))}ᶜ) ∩ {_q | 0 < x}) := by
    ext q
    set S : Set ℝ := {y | 0 < y ∧ ENNReal.ofReal q.2 ≤ bankLen γ q.1 .right (Ioc 0 y)} with hS
    have hup : ∀ y ∈ S, ∀ w, y ≤ w → w ∈ S := fun y hy w hw => ⟨hy.1.trans_le hw, hy.2.trans (measure_mono (Ioc_subset_Ioc_right hw))⟩
    simp only [mem_preimage, mem_Iio, mem_union, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq, exists_prop]
    constructor
    · intro h
      by_cases hne : S.Nonempty
      · obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hne h
        obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hyx
        exact Or.inl ⟨p, ⟨hy.1.trans hp1, hp2⟩, (hup y hy p hp1.le).2⟩
      · refine Or.inr ⟨fun p hp hh => hne ⟨p, hp, hh⟩, ?_⟩
        have h' : sInf S < x := h
        rwa [not_nonempty_iff_eq_empty.1 hne, Real.sInf_empty] at h'
    · rintro (⟨p, ⟨hp0, hpx⟩, hp⟩ | ⟨h1, h2⟩)
      · exact (csInf_le ⟨0, fun y hy => hy.1.le⟩ (show (p : ℝ) ∈ S from ⟨hp0, hp⟩)).trans_lt hpx
      · have hne : S = ∅ := by
          refine eq_empty_of_forall_notMem fun y hy => ?_
          obtain ⟨p, hp1, -⟩ := exists_rat_btwn (lt_add_one y)
          exact h1 p (hy.1.trans hp1) (hup y hy p hp1.le).2
        show sInf S < x
        rwa [hne, Real.sInf_empty]
  rw [e]
  refine (MeasurableSet.iUnion fun p : ℚ => MeasurableSet.iUnion fun _ => hq p).union
    ((MeasurableSet.iInter fun p : ℚ => MeasurableSet.iInter fun _ => (hq p).compl).inter (.const _))

/-! ## The tag -/

theorem measurable_Y (γ : ℝ) (i : Side) : Measurable fun x : (Lst × ℝ≥0) × ℝ => (tot γ i x.1.1 x.1.2).toReal :=
  ((measurable_tot γ i).comp (measurable_fst.fst.prodMk (measurable_fst.snd.coe_nnreal_real))).ennreal_toReal

theorem measurableSet_hit (γ : ℝ) (n : ℕ) : MeasurableSet (hit γ n) := by
  have hr : Measurable fun x : (Lst × ℝ≥0) × ℝ => x.1.1 := measurable_fst.fst
  have hs : Measurable fun x : (Lst × ℝ≥0) × ℝ => (x.1.2 : ℝ) := measurable_fst.snd.coe_nnreal_real
  have hu : Measurable fun x : (Lst × ℝ≥0) × ℝ => x.2 * (tot γ .right x.1.1 x.1.2).toReal := measurable_snd.mul (measurable_Y γ .right)
  have hl := fun m => (measurable_lab m).comp hr
  refine (hr (measurableSet_occ n)).inter ((measurableSet_lt (hl n) hs).inter (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)))
  · have e : {x : (Lst × ℝ≥0) × ℝ | ∀ m, lab x.1.1 m ≠ x.1.2} = ⋂ m, {x | lab x.1.1 m = x.1.2}ᶜ := by ext; simp
    have h : MeasurableSet {x : (Lst × ℝ≥0) × ℝ | ∀ m, lab x.1.1 m ≠ x.1.2} := by
      rw [e]; exact MeasurableSet.iInter fun m => (measurableSet_eq_fun (hl m) hs).compl
    exact h
  · exact measurableSet_lt (((measurable_beg γ n).comp hr).ennreal_toReal) hu
  · exact measurableSet_lt hu (((measurable_tot γ .right).comp (hr.prodMk (hl n))).ennreal_toReal)

end MoT.S24N6C
