import MoT.S27FOA
import MoT.S33J2A
import MoT.POIHE

/-!
# Three obligations on the law of a forest, part B: the marks of the list of jumps

* `fieldKer`: the laws `diskAt γ 2 l` as a Markov kernel in `l`.
* `disk v r`: the field of the first entry of the list with the time `v`, a Borel function of time and list.
* `Reg r`: the points of the list are the jumps of its path; then every jump has just one entry (`Reg.exists_entry`, `Reg.unique`).
The path is a function of the first factor of the sample space, the fields are the second one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27FO

open MoT.For MoT.Pf.S27_F1

variable {γ : ℝ}

/-! ## The kernel -/

theorem range_mem (hγ : γ ∈ Ioo (√2) 2) : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩

/-- The laws of the disks as a kernel in the perimeter. -/
def fieldKer (hγ : γ ∈ Ioo 0 2) : Kernel ℝ HField where
  toFun := diskAt γ 2
  measurable' := by
    have := GEN.isProb_diskSeed hγ
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [diskAt_eq_resize, Measure.map_apply (S34J1.meas_fourth γ _) hs]
    exact measurable_measure_prodMk_left (S34J1.measurable_resize γ hs)

theorem fieldKer_apply (hγ : γ ∈ Ioo 0 2) (l : ℝ) : fieldKer hγ l = diskAt γ 2 l := rfl

instance (hγ : γ ∈ Ioo 0 2) : IsMarkovKernel (fieldKer hγ) := ⟨fun l => by
  have := GEN.isProb_diskSeed hγ
  exact (Measure.isProbabilityMeasure_map_iff (S34J1.meas_fourth γ l).aemeasurable).2 this⟩

/-! ## The entry at a time -/

/-- The entry `n` of the list has the time `v`. -/
def At (v : ℝ≥0) (r : RawForest) (n : ℕ) : Prop := ∃ q, r n = some q ∧ q.1.toNNReal = v

/-- The entry has the time `v`, or no entry has it. -/
def At' (n : ℕ) (x : ℝ≥0 × RawForest) : Prop := At x.1 x.2 n ∨ ¬ ∃ m, At x.1 x.2 m

theorem exists_at' (x : ℝ≥0 × RawForest) : ∃ n, At' n x := by
  by_cases h : ∃ m, At x.1 x.2 m
  · exact h.imp fun m => Or.inl
  · exact ⟨0, Or.inr h⟩

/-- The field of the entry `n`. -/
def fld (n : ℕ) (r : RawForest) : HField := (r n).elim 0 fun q => q.2.2

/-- The field of the list at the time `v`. -/
def disk (v : ℝ≥0) (r : RawForest) : HField := fld (Nat.find (exists_at' (v, r))) r

theorem measurableSet_at (n : ℕ) : MeasurableSet {x : ℝ≥0 × RawForest | At x.1 x.2 n} := by
  have h1 : Measurable fun o : Option (ℝ × ℝ × HField) => o.elim (0 : ℝ≥0∞) fun q => (q.1.toNNReal : ℝ≥0∞) + 1 :=
    S04J0.measurable_elim 0 (measurable_fst.real_toNNReal.coe_nnreal_ennreal.add_const _)
  have h2 : Measurable fun x : ℝ≥0 × RawForest => (x.1 : ℝ≥0∞) + 1 := measurable_fst.coe_nnreal_ennreal.add_const _
  have h3 := measurableSet_eq_fun (h1.comp ((measurable_pi_apply n).comp measurable_snd)) h2
  convert h3 using 1
  ext x
  simp only [At, mem_ofPred_eq, Function.comp_apply]
  cases x.2 n with
  | none => simpa using (ne_of_lt (show (0 : ℝ≥0∞) < (x.1 : ℝ≥0∞) + 1 by positivity))
  | some q => simp

theorem measurable_disk : Measurable fun x : ℝ≥0 × RawForest => disk x.1 x.2 := by
  refine Measurable.find (f := fun n (x : ℝ≥0 × RawForest) => fld n x.2) (p := At') (fun n => ?_) (fun n => ?_) exists_at'
  · exact (S04J0.measurable_elim (0 : HField) measurable_snd.snd).comp ((measurable_pi_apply n).comp measurable_snd)
  · have h : MeasurableSet {x : ℝ≥0 × RawForest | ∃ m, At x.1 x.2 m} := by
      rw [ofPred_exists]; exact .iUnion measurableSet_at
    exact (measurableSet_at n).union h.compl

/-! ## Regular lists -/

/-- The path of the list has right and left limits and its jumps are the points of the list. -/
def Reg (p : ℝ) (r : RawForest) : Prop :=
  IsCadlag (rawPath p r) ∧ points r = Lev.markMeasure (Lev.jumps (rawPath p r)) (Lev.jump (rawPath p r))

variable {p : ℝ} {r : RawForest} {v : ℝ≥0}

theorem point_mem (r : RawForest) {n : ℕ} {q : ℝ × ℝ × HField} (h : r n = some q) {B : Set (ℝ≥0 × ℝ)} (hB : MeasurableSet B) (hq : tf q ∈ B) :
    1 ≤ points r B := by
  rw [points_apply r hB]
  refine le_trans ?_ (ENNReal.le_tsum n)
  rw [h, Option.elim_some, indicator_of_mem hq, Pi.one_apply]

/-- An entry is a jump, with its size. -/
theorem Reg.entry (H : Reg p r) {n : ℕ} {q : ℝ × ℝ × HField} (h : r n = some q) :
    q.1.toNNReal ∈ Lev.jumps (rawPath p r) ∧ q.2.1 = Lev.jump (rawPath p r) q.1.toNNReal := by
  have h1 := point_mem r h (measurableSet_singleton (tf q)) rfl
  rw [H.2, S33J2.markMeasure_pos (measurableSet_singleton _)] at h1
  obtain ⟨u, hu, h2⟩ := h1
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (mem_singleton_iff.1 h2)
  have h3 : u = q.1.toNNReal := h3
  have h4 : Lev.jump (rawPath p r) u = q.2.1 := h4
  exact ⟨h3 ▸ hu, by rw [← h4, h3]⟩

/-- Every jump has an entry. -/
theorem Reg.exists_entry (H : Reg p r) (hv : v ∈ Lev.jumps (rawPath p r)) : ∃ n q, r n = some q ∧ q.1.toNNReal = v ∧ q.2.1 = Lev.jump (rawPath p r) v := by
  have hB : MeasurableSet ({v} ×ˢ univ : Set (ℝ≥0 × ℝ)) := (measurableSet_singleton v).prod .univ
  have h1 : 1 ≤ points r ({v} ×ˢ univ) := by
    rw [H.2, S33J2.markMeasure_pos hB]
    exact ⟨v, hv, rfl, mem_univ _⟩
  rw [points_apply r hB] at h1
  by_contra hn
  push Not at hn
  refine absurd h1 (not_le.2 (lt_of_eq_of_lt (ENNReal.tsum_eq_zero.2 fun n => ?_) zero_lt_one))
  cases hr : r n with
  | none => rfl
  | some q =>
    refine indicator_of_notMem (fun h => ?_) _
    have h2 : q.1.toNNReal = v := h.1
    exact hn n q hr h2 (h2 ▸ (H.entry hr).2)

/-- A jump has only one entry. -/
theorem Reg.unique (H : Reg p r) {n m : ℕ} {q q' : ℝ × ℝ × HField} (h : r n = some q) (h' : r m = some q')
    (he : q.1.toNNReal = q'.1.toNNReal) : n = m := by
  by_contra hne
  set v := q.1.toNNReal with hv
  have hB : MeasurableSet ({v} ×ˢ univ : Set (ℝ≥0 × ℝ)) := (measurableSet_singleton v).prod .univ
  have h1 : points r ({v} ×ˢ univ) ≤ 1 := by
    rw [H.2, POIH.mark_apply _ _ hB, tsum_eq_single (⟨v, (H.entry h).1⟩ : Lev.jumps (rawPath p r)) fun u hu => ?_]
    · exact indicator_le_self _ _ _
    · exact indicator_of_notMem (fun h2 => hu (Subtype.ext h2.1)) _
  have h2 := (ENNReal.sum_le_tsum ({n, m} : Finset ℕ)).trans ((points_apply r hB).symm.le.trans h1)
  rw [Finset.sum_pair hne, h, h', Option.elim_some, Option.elim_some, indicator_of_mem (show tf q ∈ ({v} ×ˢ univ : Set (ℝ≥0 × ℝ)) from ⟨rfl, mem_univ _⟩),
    indicator_of_mem (show tf q' ∈ ({v} ×ˢ univ : Set (ℝ≥0 × ℝ)) from ⟨he.symm, mem_univ _⟩), Pi.one_apply, Pi.one_apply] at h2
  exact absurd h2 (by norm_num)

theorem Reg.disk_eq (H : Reg p r) {n : ℕ} {q : ℝ × ℝ × HField} (h : r n = some q) (hv : q.1.toNNReal = v) : disk v r = q.2.2 := by
  have h1 : At v r (Nat.find (exists_at' (v, r))) := (Nat.find_spec (exists_at' (v, r))).resolve_right fun h2 => h2 ⟨n, q, h, hv⟩
  obtain ⟨q', h2, h3⟩ := h1
  have h4 := H.unique h h2 (hv.trans h3.symm)
  unfold disk fld
  rw [← h4, h, Option.elim_some]

/-- The disk of the record at a jump. -/
theorem Reg.toForest_disk (H : Reg (4 / γ ^ 2) r) (hv : v ∈ Lev.jumps (rawPath (4 / γ ^ 2) r)) (s : Side) :
    (toForest γ s r).disk v = RDisk.mk γ (disk v r) := by
  obtain ⟨n, q, h1, h2, -⟩ := H.exists_entry hv
  have h0 : 0 < v := pos_of_jump (ne_of_gt hv)
  have h3 : q.1 = v := by rw [← h2, Real.coe_toNNReal q.1 (le_of_lt (Real.toNNReal_pos.1 (h2 ▸ h0)))]
  have h4 : v ∈ Lev.jumps (rawPath (4 / γ ^ 2) r) ∧ ∃ q : ℝ × ℝ × HField, (∃ n, r n = some q) ∧ q.1 = v := ⟨hv, q, ⟨n, h1⟩, h3⟩
  unfold toForest
  simp only [dite_eq_left h4]
  obtain ⟨⟨m, h5⟩, h6⟩ := h4.2.choose_spec
  rw [H.disk_eq h5 (by rw [h6, Real.toNNReal_coe])]

end MoT.S27FO
