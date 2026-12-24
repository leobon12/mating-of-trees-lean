import MoT.Pf.S27_L1d

/-!
The areas of the disks of the record: from the areas of the raw forest, and the fact that the area of a rooted
disk can be read off the disk. The embedding `d.rep` of a disk is a choice, so the last fact is needed: there is a
Borel set of rooted disks, charged fully by every `diskAt γ 2 l`, on which the area of the chosen embedding is a
Borel function and is the area of the field one started with.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S27_L1

open MoT.For MoT.Pf.S27_F1

/-- Almost surely the label of every entry is a jump time of the path. -/
theorem ae_label_mem {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) : ∀ᵐ r ∂rawForest γ, ∀ n j, r n = some j →
    ∃ v ∈ Lev.jumps (rawPath (4 / γ ^ 2) r), j.1 = (v : ℝ) := by
  set p := 4 / γ ^ 2 with hp
  filter_upwards [ae_atoms (isPoisson_jumpPoints γ) measurable_jumpPoints one_pos (index_mem hγ),
    ae_label_nonneg γ] with r hr h0 n j hn
  obtain ⟨-, hatoms⟩ := hr
  have epath : (fun t => Phi 1 p (jumpPoints r) t) = rawPath p r := funext fun t => (rawPath_eq p r t).symm
  rw [← hp, epath] at hatoms
  set J := Lev.jumps (rawPath p r)
  set m := Lev.jump (rawPath p r)
  have hB : MeasurableSet ({labelSize j} : Set (ℝ≥0 × ℝ)) := measurableSet_singleton _
  have h1 : (1 : ℝ≥0∞) ≤ jumpPoints r {labelSize j} := by
    have h2 : (r n).elim 0 (fun j => Measure.dirac (labelSize j)) ≤ jumpPoints r :=
      Measure.le_sum (fun k => (r k).elim 0 fun j => Measure.dirac (labelSize j)) n
    have h3 := h2 {labelSize j}
    rw [hn] at h3
    change Measure.dirac (labelSize j) {labelSize j} ≤ _ at h3
    rwa [Measure.dirac_apply_of_mem (mem_singleton _)] at h3
  rw [hatoms] at h1
  unfold Lev.markMeasure at h1
  rw [Measure.sum_apply _ hB] at h1
  have h4 : ∑' v : J, Measure.dirac ((v : ℝ≥0), m v) {labelSize j} ≠ 0 :=
    fun h => by rw [h] at h1; exact not_lt.2 h1 zero_lt_one
  obtain ⟨v, hv⟩ := not_forall.1 fun h => h4 (ENNReal.tsum_eq_zero.2 h)
  rw [Measure.dirac_apply' _ hB] at hv
  have h5 := mem_of_indicator_ne_zero hv
  have h6 : (v : ℝ≥0) = j.1.toNNReal := congrArg Prod.fst (mem_singleton_iff.1 h5)
  refine ⟨v, v.2, ?_⟩
  rw [h6, Real.coe_toNNReal _ (h0 n j hn)]

theorem toForest_disk {γ : ℝ} {s : Side} {r : RawForest} (h : Nice (4 / γ ^ 2) r) {v : ℝ≥0}
    (hv : v ∈ Lev.jumps (rawPath (4 / γ ^ 2) r)) {n : ℕ} {j : ℝ × (ℝ × HField)} (hn : r n = some j)
    (hj : j.1 = (v : ℝ)) : (toForest γ s r).disk v = RDisk.mk γ j.2.2 := by
  have hex : v ∈ Lev.jumps (rawPath (4 / γ ^ 2) r) ∧ ∃ q : ℝ × ℝ × HField, (∃ n, r n = some q) ∧ q.1 = v :=
    ⟨hv, j, ⟨n, hn⟩, hj⟩
  show dite _ _ _ = _
  rw [dite_eq_left hex]
  obtain ⟨⟨m, hm⟩, hq⟩ := hex.2.choose_spec
  have hmn : m = n := h.uniq v m n ⟨_, hm, hq⟩ ⟨j, hn, hj⟩
  rw [hmn, hn] at hm
  rw [← Option.some.inj hm]

/-- The marked point measure of the record is that of the entries. -/
theorem markMeasure_toForest {γ : ℝ} {s : Side} {r : RawForest} (h : Nice (4 / γ ^ 2) r)
    (hmem : ∀ n j, r n = some j → ∃ v ∈ Lev.jumps (rawPath (4 / γ ^ 2) r), j.1 = (v : ℝ)) :
    Lev.markMeasure (Lev.jumps (toForest γ s r).path) (toForest γ s r).disk =
      Measure.sum fun n => (r n).elim 0 fun j => Measure.dirac (j.1.toNNReal, RDisk.mk γ j.2.2) := by
  set J := Lev.jumps (toForest γ s r).path with hJ
  have hJr : J = Lev.jumps (rawPath (4 / γ ^ 2) r) := rfl
  refine Measure.ext fun B hB => ?_
  unfold Lev.markMeasure
  rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB]
  have hdata : ∀ v : J, ∃ n j, r n = some j ∧ j.1 = ((v : ℝ≥0) : ℝ) := by
    intro v
    obtain ⟨n, j, hn, hj, -⟩ := h.mem v v.2
    exact ⟨n, j, hn, hj⟩
  choose N x hx hxa using hdata
  have hinj : Function.Injective N := by
    intro a b hab
    have h4 := hx a
    rw [hab, hx b] at h4
    have h5 : (x b).1 = (x a).1 := congrArg Prod.fst (Option.some.inj h4)
    rw [hxa, hxa, NNReal.coe_inj] at h5
    exact Subtype.ext h5.symm
  have hval : ∀ v : J, ((r (N v)).elim 0 fun j => Measure.dirac (j.1.toNNReal, RDisk.mk γ j.2.2)) B =
      Measure.dirac ((v : ℝ≥0), (toForest γ s r).disk v) B := by
    intro v
    rw [hx v]
    show Measure.dirac ((x v).1.toNNReal, RDisk.mk γ (x v).2.2) B = _
    rw [toForest_disk h (hJr ▸ v.2) (hx v) (hxa v), hxa, Real.toNNReal_coe]
  rw [← tsum_congr hval]
  refine hinj.tsum_eq (f := fun n => ((r n).elim 0 fun j => Measure.dirac (j.1.toNNReal, RDisk.mk γ j.2.2)) B) ?_
  intro n hn
  cases hrn : r n with
  | none =>
    refine absurd ?_ hn
    show ((r n).elim 0 fun j => Measure.dirac (j.1.toNNReal, RDisk.mk γ j.2.2)) B = 0
    rw [hrn]
    rfl
  | some j =>
    obtain ⟨v, hv, hjv⟩ := hmem n j hrn
    refine ⟨⟨v, hJr ▸ hv⟩, ?_⟩
    exact h.uniq v _ _ ⟨x ⟨v, hJr ▸ hv⟩, hx _, hxa _⟩ ⟨j, hrn, hjv⟩

/-- **The record is an a.e. measurable function of the raw forest**. -/
theorem aemeasurable_toForest {γ : ℝ} {s : Side} (hγ : γ ∈ Ioo (√2) 2) :
    AEMeasurable (toForest γ s) (rawForest γ) := by
  set c : Forest γ s → ((ℝ≥0 → ℝ) × Measure (ℝ≥0 × RDisk γ)) × Prop :=
    fun F => ((F.path, Lev.markMeasure (Lev.jumps F.path) F.disk), IsCadlag F.path) with hc
  set c' : RawForest → ((ℝ≥0 → ℝ) × Measure (ℝ≥0 × RDisk γ)) × Prop := fun r =>
    ((Lev.path (fun t r => rawPath (4 / γ ^ 2) r t) r,
      Measure.sum fun n => (r n).elim 0 fun j => Measure.dirac (j.1.toNNReal, RDisk.mk γ j.2.2)), True) with hc'
  have hc'm : Measurable c' := by
    refine Measurable.prodMk (Measurable.prodMk ?_ ?_) measurable_const
    · exact measurable_pi_iff.2 fun t => (l1_path hγ).1 t
    · have hg : Measurable fun j : ℝ × (ℝ × HField) => (j.1.toNNReal, RDisk.mk γ j.2.2) :=
        measurable_fst.real_toNNReal.prodMk ((RDisk.measurable_mk γ).comp (measurable_snd.comp measurable_snd))
      exact measurable_sum_dirac hg
  have hgood : ∀ᵐ r ∂rawForest γ, c (toForest γ s r) = c' r := by
    have hcad := (l1_path hγ).2.toIsLevy.cadlag
    filter_upwards [ae_nice hγ, ae_label_mem hγ, hcad] with r h1 h2 h3
    refine Prod.ext (Prod.ext rfl ?_) (eq_true ?_)
    · exact markMeasure_toForest h1 h2
    · exact h3
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  have heq : ∀ r ∉ N, c (toForest γ s r) = c' r := fun r hr => by
    by_contra h
    exact hr (hsub h)
  set g : RawForest → Forest γ s := fun r => if r ∈ N then default else toForest γ s r with hg
  have hgm : Measurable g := by
    refine measurable_comap_iff.2 ?_
    have e : c ∘ g = fun r => if r ∈ N then c default else c' r := by
      funext r
      by_cases hr : r ∈ N
      · simp only [Function.comp_apply, hg, ite_eq_left hr]
      · simp only [Function.comp_apply, hg, ite_eq_right hr, heq r hr]
    show Measurable (c ∘ g)
    rw [e]
    exact Measurable.ite hN measurable_const hc'm
  refine ⟨g, hgm, ?_⟩
  have h0 : ∀ᵐ r ∂rawForest γ, r ∉ N := compl_mem_ae_iff.2 hN0
  filter_upwards [h0] with r hr
  simp only [hg, ite_eq_right hr]

end MoT.Pf.S27_L1
