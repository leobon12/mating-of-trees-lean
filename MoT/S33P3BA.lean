import MoT.S32L6CF

/-!
# 33.P3b, part A: the list of a side as a Borel function of a marked point measure

A point `(v, l, δ, T, m)` is a bead with label `v`, perimeter `l`, disk `δ`, over which lies a segment of the forest with duration `T` and backward list
`m`. `val A n` is the number of the entries of the concatenated list in the set `A`; it is measurable in the point measure `n` (`measurable_val`) and
is the expected sum if `n` is locally finite (`val_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3B

open MoT.POIA MoT.S32L6C

variable {S : Type*} [MeasurableSpace S]

/-- Duration and list of a segment. -/
abbrev Seg (S : Type*) [MeasurableSpace S] : Type _ := ℝ≥0 × Measure (ℝ≥0 × ℝ × S)

/-- Label, perimeter, disk, segment. -/
abbrev Pnt (S : Type*) [MeasurableSpace S] : Type _ := ℝ≥0 × ℝ × S × Seg S

/-- The entries of size above `1/(n+1)` (and those which are not positive). -/
def cell0 (S : Type*) (n : ℕ) : Set (ℝ≥0 × ℝ × S) := {q | 1 / ((n : ℝ) + 1) < q.2.1 ∨ q.2.1 ≤ 0}

/-- The points of label at most `n` and perimeter above `1/(n+1)` (and those of no positive perimeter). -/
def block0 (S : Type*) [MeasurableSpace S] (n : ℕ) : Set (Pnt S) := {s | (s.1 ≤ n ∧ 1 / ((n : ℝ) + 1) < s.2.1) ∨ s.2.1 ≤ 0}

theorem measurableSet_cell0 (n : ℕ) : MeasurableSet (cell0 S n) := by
  have h : Measurable fun q : ℝ≥0 × ℝ × S => q.2.1 := by fun_prop
  exact (measurableSet_lt measurable_const h).union (measurableSet_le h measurable_const)

theorem measurableSet_block0 (n : ℕ) : MeasurableSet (block0 S n) := by
  have h1 : Measurable fun q : Pnt S => q.1 := by fun_prop
  have h2 : Measurable fun q : Pnt S => q.2.1 := by fun_prop
  exact ((measurableSet_le h1 measurable_const).inter (measurableSet_lt measurable_const h2)).union (measurableSet_le h2 measurable_const)

omit [MeasurableSpace S] in
theorem iUnion_cell0 : ⋃ n, cell0 S n = univ := by
  refine eq_univ_of_forall fun q => ?_
  rcases le_or_gt q.2.1 0 with h | h
  · exact mem_iUnion.2 ⟨0, Or.inr h⟩
  · obtain ⟨b, hb⟩ := exists_nat_one_div_lt h
    exact mem_iUnion.2 ⟨b, Or.inl hb⟩

theorem iUnion_block0 : ⋃ n, block0 S n = univ := by
  refine eq_univ_of_forall fun s => ?_
  rcases le_or_gt s.2.1 0 with h | h
  · exact mem_iUnion.2 ⟨0, Or.inr h⟩
  · obtain ⟨a, ha⟩ := exists_nat_ge s.1
    obtain ⟨b, hb⟩ := exists_nat_one_div_lt h
    refine mem_iUnion.2 ⟨max a b, Or.inl ⟨ha.trans (by exact_mod_cast le_max_left a b), lt_of_le_of_lt ?_ hb⟩⟩
    have : (b : ℝ) ≤ (max a b : ℕ) := by exact_mod_cast le_max_right a b
    gcongr

theorem mc (n : ℕ) : MeasurableSet (disjointed (cell0 S) n) := MeasurableSet.disjointed measurableSet_cell0 n
theorem mb (n : ℕ) : MeasurableSet (disjointed (block0 S) n) := MeasurableSet.disjointed measurableSet_block0 n

/-- The time at which the point `v` begins. -/
def dur (n : Measure (Pnt S)) (v : ℝ≥0) : ℝ≥0 := (integ mb n fun s => if s.1 < v then (s.2.2.2.1 : ℝ≥0∞) else 0).toNNReal

/-- The number of the entries of the concatenated list in `A`. -/
def val (A : Set (ℝ≥0 × ℝ × S)) (n : Measure (Pnt S)) : ℝ≥0∞ :=
  integ mb n (fun s => A.indicator 1 (dur n s.1 + s.2.2.2.1, s.2.1, s.2.2.1)) +
    integ mb n fun s => integ mc s.2.2.2.2 fun q => A.indicator 1 (dur n s.1 + (s.2.2.2.1 - q.1), q.2)

theorem measurable_dur : Measurable fun x : Measure (Pnt S) × ℝ≥0 => dur x.1 x.2 := by
  refine ENNReal.measurable_toNNReal.comp ?_
  refine measurable_integ mb measurable_fst (F := fun z : (Measure (Pnt S) × ℝ≥0) × Pnt S =>
    if z.2.1 < z.1.2 then (z.2.2.2.2.1 : ℝ≥0∞) else 0) ?_
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (measurable_coe_nnreal_ennreal.comp (by fun_prop)) measurable_const

theorem measurable_val {A : Set (ℝ≥0 × ℝ × S)} (hA : MeasurableSet A) : Measurable (val A) := by
  have h1 : Measurable (A.indicator (1 : ℝ≥0 × ℝ × S → ℝ≥0∞)) := measurable_one.indicator hA
  have hd : Measurable fun x : Measure (Pnt S) × Pnt S => dur x.1 x.2.1 :=
    measurable_dur.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  refine Measurable.add ?_ ?_
  · refine measurable_integ mb measurable_id
      (F := fun x : Measure (Pnt S) × Pnt S => A.indicator 1 (dur x.1 x.2.1 + x.2.2.2.2.1, x.2.2.1, x.2.2.2.1)) (h1.comp ?_)
    exact (hd.add (by fun_prop)).prodMk (by fun_prop)
  · refine measurable_integ mb measurable_id (F := fun x : Measure (Pnt S) × Pnt S =>
      integ mc x.2.2.2.2.2 fun q => A.indicator 1 (dur x.1 x.2.1 + (x.2.2.2.2.1 - q.1), q.2)) ?_
    refine measurable_integ mc (N := fun x : Measure (Pnt S) × Pnt S => x.2.2.2.2.2) (by fun_prop)
      (F := fun y : (Measure (Pnt S) × Pnt S) × ℝ≥0 × ℝ × S => A.indicator 1 (dur y.1.1 y.1.2.1 + (y.1.2.2.2.2.1 - y.2.1), y.2.2)) (h1.comp ?_)
    have h2 : Measurable fun y : (Measure (Pnt S) × Pnt S) × ℝ≥0 × ℝ × S => dur y.1.1 y.1.2.1 := hd.comp measurable_fst
    have h3 : Measurable fun y : (Measure (Pnt S) × Pnt S) × ℝ≥0 × ℝ × S => y.1.2.2.2.2.1 := by fun_prop
    exact (h2.add (h3.sub (by fun_prop))).prodMk (by fun_prop)

/-- A list with finitely many entries of each size. -/
def LFin (m : Measure (ℝ≥0 × ℝ × S)) : Prop := ∀ n, m (cell0 S n) ≠ ⊤

theorem measurableSet_LFin : MeasurableSet {m : Measure (ℝ≥0 × ℝ × S) | LFin m} := by
  have : {m : Measure (ℝ≥0 × ℝ × S) | LFin m} = ⋂ n, {m | m (cell0 S n) = ⊤}ᶜ := by ext m; simp [LFin]
  rw [this]
  exact .iInter fun n => (Measure.measurable_coe (measurableSet_cell0 n) (measurableSet_singleton ⊤)).compl

theorem integ_cell {m : Measure (ℝ≥0 × ℝ × S)} (hm : LFin m) (u : ℝ≥0 × ℝ × S → ℝ≥0∞) : integ mc m u = ∫⁻ q, u q ∂m :=
  integ_eq mc (disjoint_disjointed _) (by rw [iUnion_disjointed, iUnion_cell0])
    (fun n => ((measure_mono (disjointed_subset _ n)).trans_lt (hm n).lt_top).ne) u

theorem integ_block {n : Measure (Pnt S)} (hn : ∀ k, n (block0 S k) ≠ ⊤) (u : Pnt S → ℝ≥0∞) : integ mb n u = ∫⁻ s, u s ∂n :=
  integ_eq mb (disjoint_disjointed _) (by rw [iUnion_disjointed, iUnion_block0])
    (fun k => ((measure_mono (disjointed_subset _ k)).trans_lt (hn k).lt_top).ne) u

/-- The value for a locally finite family of points. -/
theorem val_eq {ι : Type*} (x : ι → Pnt S) (hn : ∀ k, (Measure.sum fun i => Measure.dirac (x i)) (block0 S k) ≠ ⊤)
    (hl : ∀ i, LFin (x i).2.2.2.2) {A : Set (ℝ≥0 × ℝ × S)} (hA : MeasurableSet A) {st : ι → ℝ≥0}
    (hst : ∀ i, st i = (∑' j, if (x j).1 < (x i).1 then ((x j).2.2.2.1 : ℝ≥0∞) else 0).toNNReal) :
    val A (Measure.sum fun i => Measure.dirac (x i)) =
      (∑' i, A.indicator (1 : ℝ≥0 × ℝ × S → ℝ≥0∞) (st i + (x i).2.2.2.1, (x i).2.1, (x i).2.2.1)) +
        ∑' i, ∫⁻ q, A.indicator (1 : ℝ≥0 × ℝ × S → ℝ≥0∞) (st i + ((x i).2.2.2.1 - q.1), q.2) ∂(x i).2.2.2.2 := by
  have hI : ∀ {u : Pnt S → ℝ≥0∞}, Measurable u → integ mb (Measure.sum fun i => Measure.dirac (x i)) u = ∑' i, u (x i) := fun hu => by
    rw [integ_block hn, lintegral_sum_measure]
    exact tsum_congr fun i => lintegral_dirac' _ hu
  generalize (Measure.sum fun i => Measure.dirac (x i)) = n at hI
  have hd : ∀ i, dur n (x i).1 = st i := fun i => by
    have h := hI (u := fun s : Pnt S => if s.1 < (x i).1 then (s.2.2.2.1 : ℝ≥0∞) else 0)
      (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (measurable_coe_nnreal_ennreal.comp (by fun_prop)) measurable_const)
    rw [hst, dur, h]
  have h1 : Measurable (A.indicator (1 : ℝ≥0 × ℝ × S → ℝ≥0∞)) := measurable_one.indicator hA
  have hd1 : Measurable fun s : Pnt S => dur n s.1 := measurable_dur.comp (measurable_const.prodMk measurable_fst)
  have k1 := hI (u := fun s : Pnt S => A.indicator 1 (dur n s.1 + s.2.2.2.1, s.2.1, s.2.2.1))
    (h1.comp ((hd1.add (by fun_prop)).prodMk (by fun_prop)))
  have k2 := hI (u := fun s : Pnt S => integ mc s.2.2.2.2 fun q => A.indicator 1 (dur n s.1 + (s.2.2.2.1 - q.1), q.2)) (by
    refine measurable_integ mc (N := fun x : Pnt S => x.2.2.2.2) (by fun_prop)
      (F := fun y : Pnt S × ℝ≥0 × ℝ × S => A.indicator 1 (dur n y.1.1 + (y.1.2.2.2.1 - y.2.1), y.2.2)) (h1.comp ?_)
    have h2 : Measurable fun y : Pnt S × ℝ≥0 × ℝ × S => dur n y.1.1 := hd1.comp measurable_fst
    exact (h2.add (Measurable.sub (by fun_prop) (by fun_prop))).prodMk (by fun_prop))
  rw [val, k1, k2]
  congr 1
  · exact tsum_congr fun i => by rw [hd]
  · exact tsum_congr fun i => by rw [hd, integ_cell (hl i)]

/-! ## Laws of random measures, seen through the numbers of points -/

/-- All numbers of points at once. -/
def vals (n : Measure (Pnt S)) (A : {A : Set (ℝ≥0 × ℝ × S) // MeasurableSet A}) : ℝ≥0∞ := val A.1 n

theorem measurable_vals : Measurable (vals (S := S)) := measurable_pi_iff.2 fun A => measurable_val A.2

/-- An event for a measure is an event for its values. -/
theorem event_vals {E : Type*} [MeasurableSpace E] {B : Set (Measure E)} (hB : MeasurableSet B) :
    ∃ B' : Set ({A : Set E // MeasurableSet A} → ℝ≥0∞), MeasurableSet B' ∧ ∀ m : Measure E, m ∈ B ↔ (fun A => m A.1) ∈ B' := by
  have h : MeasurableSet[MeasurableSpace.comap (fun (m : Measure E) (A : {A : Set E // MeasurableSet A}) => m A.1) MeasurableSpace.pi] B := by
    refine MeasurableSpace.le_def.1 ?_ B hB
    refine iSup₂_le fun A hA => ?_
    rintro _ ⟨C, hC, rfl⟩
    exact ⟨(fun f => f ⟨A, hA⟩) ⁻¹' C, measurable_pi_apply _ hC, rfl⟩
  obtain ⟨B', h1, h2⟩ := h
  exact ⟨B', h1, fun m => by rw [← h2]; rfl⟩

end MoT.S33P3B
