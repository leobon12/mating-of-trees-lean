import MoT.S31B2BA
import MoT.S35S4BB
import MoT.S34J1B

/-!
# Piece 31.B2b, part B: the entries of a list are read from the point measure

`disk_single`: the class of a disk with a good length is a measurable set of rooted disks: the affine charts of such a disk are all different, so
its orbit is the injective image of `ℝ × ℝ`. Hence an entry with such a disk is an atom of the list, and two lists which are equal as measures have the
same entries (`atom_fwd`, `atom_bwd`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B2B

open MoT.For MoT.Sk31

variable {γ : ℝ}

/-- Different affine charts of a disk with a good length are different fields. -/
theorem aff_inj {g : HField} (hg : S34J1.Nice γ g) {a b a' b' : ℝ} (ha : 0 < a) (ha' : 0 < a')
    (h : chg γ hWin (affChart a b) g = chg γ hWin (affChart a' b') g) : a = a' ∧ b = b' := by
  set ν := rootLen γ g with hν
  have key : ∀ {a b : ℝ}, 0 < a → ∀ y, rootLen γ (chg γ hWin (affChart a b) g) (Iic y) = ν (Iic (a * y + b)) := fun {a b} ha y => by
    rw [S34J1.aff_eq, hg.rule a b 0 1 (by simpa using ha), Measure.map_apply (S34J1.lineMob_meas _ _ _ _) measurableSet_Iic]
    congr 1
    ext x
    simp only [S34J1.lineMob, mem_preimage, mem_Iic]
    rw [neg_zero, zero_mul, zero_add, div_le_iff₀ ha]
    constructor <;> intro h <;> linarith
  have hlt : ∀ x y : ℝ, x < y → ν (Iic x) < ν (Iic y) := fun x y hxy => by
    have h1 : 0 < ν (Ioo x y) := hg.diffuse.2 _ (subset_univ _) isOpen_Ioo (nonempty_Ioo.2 hxy)
    have hf : ν (Iic x) ≠ ⊤ := ne_top_of_le_ne_top hg.fin.ne (measure_mono (subset_univ _))
    calc ν (Iic x) < ν (Iic x) + ν (Ioo x y) := ENNReal.lt_add_right hf h1.ne'
      _ = ν (Iic x ∪ Ioo x y) := (measure_union (disjoint_left.2 fun z hz hz' => not_lt.2 hz hz'.1) measurableSet_Ioo).symm
      _ ≤ ν (Iic y) := measure_mono (union_subset (Iic_subset_Iic.2 hxy.le) fun z hz => hz.2.le)
  have hinj : ∀ x y : ℝ, ν (Iic x) = ν (Iic y) → x = y := fun x y hxy => by
    rcases lt_trichotomy x y with h1 | h1 | h1
    · exact absurd hxy (hlt x y h1).ne
    · exact h1
    · exact absurd hxy (hlt y x h1).ne'
  have h2 : ∀ y, a * y + b = a' * y + b' := fun y => hinj _ _ (by rw [← key ha, ← key ha', h])
  have h0 := h2 0
  have h1 := h2 1
  constructor <;> linarith

theorem disk_single {g : HField} (hg : S34J1.Nice γ g) : MeasurableSet ({RDisk.mk γ g} : Set (RDisk γ)) := by
  show MeasurableSet (RDisk.mk γ ⁻¹' {RDisk.mk γ g})
  let f : ℝ × ℝ → HField := fun q => chg γ hWin (affChart (Real.exp q.1) q.2) g
  have hf : Measurable f := by
    have h1 := S34J1.measurable_aff (Ω := ℝ × ℝ) γ (a := fun q => Real.exp q.1) (b := fun q => q.2) (by fun_prop) (by fun_prop) fun _ => Real.exp_pos _
    have h2 : Measurable fun q : ℝ × ℝ => (g, q) := measurable_const.prodMk measurable_id
    have h3 := h1.comp h2
    simp only [Function.comp_def] at h3
    exact h3
  have hi : Function.Injective f := fun q q' h => by
    obtain ⟨h1, h2⟩ := aff_inj hg (Real.exp_pos _) (Real.exp_pos _) h
    exact Prod.ext (Real.exp_injective h1) h2
  have e : RDisk.mk γ ⁻¹' {RDisk.mk γ g} = range f := by
    ext h
    constructor
    · intro h1
      obtain ⟨a, b, ha, rfl⟩ := S35S4B.same_of_mk (show RDisk.mk γ g = RDisk.mk γ h from (show RDisk.mk γ h = RDisk.mk γ g from h1).symm)
      exact ⟨(Real.log a, b), by simp only [f, Real.exp_log ha]⟩
    · rintro ⟨q, rfl⟩
      exact (Quot.sound (⟨_, _, Real.exp_pos _, rfl⟩ : SameRooted γ g (f q))).symm
  rw [e]
  exact (hf.measurableEmbedding hi).measurableSet_range

/-! ## Atoms -/

theorem point_single {q : ℝ≥0 × ℝ × RDisk γ} (h : MeasurableSet ({q.2.2} : Set (RDisk γ))) : MeasurableSet ({q} : Set (ℝ≥0 × ℝ × RDisk γ)) := by
  have := (measurableSet_singleton q.1).prod ((measurableSet_singleton q.2.1).prod h)
  simpa using this

theorem mem_of_sum {ι κ S : Type*} [MeasurableSpace S] {f : ι → S} {g : κ → S}
    (h : Measure.sum (fun i => Measure.dirac (f i)) = Measure.sum fun j => Measure.dirac (g j)) (i : ι) (hm : MeasurableSet ({f i} : Set S)) :
    ∃ j, g j = f i := by
  by_contra hne
  push Not at hne
  have h1 := congrArg (fun m : Measure S => m {f i}) h
  simp only [Measure.sum_apply _ hm] at h1
  have h2 : ∑' j, Measure.dirac (g j) {f i} = 0 := ENNReal.tsum_eq_zero.2 fun j => by
    rw [Measure.dirac_apply' _ hm]; exact indicator_of_notMem (s := {f i}) (fun h3 => hne j h3) _
  rw [h2, ENNReal.tsum_eq_zero] at h1
  have h3 := h1 i
  rw [Measure.dirac_apply' _ hm, indicator_of_mem (mem_singleton _)] at h3
  exact one_ne_zero h3

variable {ι κ : Type*} {f : ι → ℝ≥0 × ℝ × RDisk γ} {g : κ → ℝ≥0 × ℝ × RDisk γ} {u : ℝ≥0}

/-- Every entry of the shifted list comes from an entry after `u`. -/
theorem atom_fwd (h : Measure.sum (fun j => Measure.dirac (g j)) = shiftList u (Measure.sum fun i => Measure.dirac (f i))) (j : κ)
    (hm : MeasurableSet ({(g j).2.2} : Set (RDisk γ))) : ∃ i, u < (f i).1 ∧ (f i).1 = u + (g j).1 ∧ (f i).2 = (g j).2 := by
  rw [shift_sum] at h
  obtain ⟨i, hi⟩ := mem_of_sum h j (point_single hm)
  have h1 : (f i).1 - u = (g j).1 := by have := congrArg Prod.fst hi; exact this
  have h2 : (f i).2 = (g j).2 := by have := congrArg Prod.snd hi; exact this
  refine ⟨i, i.2, ?_, h2⟩
  rw [← h1]
  exact (add_tsub_cancel_of_le i.2.le).symm

/-- Every entry after `u` is an entry of the shifted list. -/
theorem atom_bwd (h : Measure.sum (fun j => Measure.dirac (g j)) = shiftList u (Measure.sum fun i => Measure.dirac (f i))) (i : ι)
    (hm : MeasurableSet ({(f i).2.2} : Set (RDisk γ))) (hu : u < (f i).1) : ∃ j, (f i).1 = u + (g j).1 ∧ (f i).2 = (g j).2 := by
  rw [shift_sum] at h
  obtain ⟨j, hj⟩ := mem_of_sum h.symm ⟨i, hu⟩ (point_single (q := ((f i).1 - u, (f i).2)) hm)
  have h1 : (g j).1 = (f i).1 - u := by have := congrArg Prod.fst hj; exact this
  have h2 : (g j).2 = (f i).2 := by have := congrArg Prod.snd hj; exact this
  refine ⟨j, ?_, h2.symm⟩
  rw [h1]
  exact (add_tsub_cancel_of_le hu.le).symm

end MoT.S31B2B
