import MoT.S27F6F
import MoT.S34J1D
import MoT.ForOpen

/-!
# Piece 27.F6, part I: almost surely all disks of a forested line are regular

Each jump is the `n`-th one above a level `lev j` for some `j, n`; its time and size are Borel functions of the path. For one such label
`S27FO.disk_condIndep` applies with a set of rooted disks which is Borel and does not depend on the chart (`S34J1.exists_full`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27F6

open MoT.Lev MoT.For MoT.S34J1 MoT.Pf.S27_F1

variable {γ : ℝ} {s : Side} {A : Set HField}

/-! ## Sets of rooted disks -/

/-- Rooted disks with an embedding in `A` and perimeter in `J`. -/
def dset (γ : ℝ) (A : Set HField) (J : Set ℝ≥0∞) : Set (RDisk γ) := {d | ∃ g ∈ A, RDisk.mk γ g = d ∧ rootLen γ g univ ∈ J}

theorem mass_aff (hγ : γ ∈ Ioo 0 2) {f : HField} (H : Full2 γ f) {a : ℝ} (b : ℝ) (ha : 0 < a) :
    rootLen γ (chg γ hWin (affChart a b) f) univ = rootLen γ f univ := by
  have h := (H.nice hγ).rule a b 0 1 (by simpa using ha)
  rw [aff_eq, h, Measure.map_apply (lineMob_meas _ _ _ _) MeasurableSet.univ, preimage_univ]

theorem same_disk (hγ : γ ∈ Ioo 0 2) (h1 : ∀ f ∈ A, Full2 γ f) (h2 : ∀ a b : ℝ, 0 < a → ∀ f, chg γ hWin (affChart a b) f ∈ A ↔ f ∈ A)
    {g g' : HField} (h : RDisk.mk γ g = RDisk.mk γ g') (hg : g ∈ A) : g' ∈ A ∧ rootLen γ g' univ = rootLen γ g univ := by
  let L : RDisk γ → Prop × ℝ≥0∞ := Quot.lift (fun g => (g ∈ A, if g ∈ A then rootLen γ g univ else 0)) (by
    rintro g _ ⟨a, b, ha, rfl⟩
    have e : (chg γ hWin (affChart a b) g ∈ A) = (g ∈ A) := propext (h2 a b ha g)
    refine Prod.ext e.symm ?_
    show (if g ∈ A then rootLen γ g univ else 0) = if chg γ hWin (affChart a b) g ∈ A then _ else 0
    by_cases hg : g ∈ A
    · rw [ite_eq_left hg, ite_eq_left ((h2 a b ha g).2 hg), mass_aff hγ (h1 g hg) b ha]
    · rw [ite_eq_right hg, ite_eq_right (fun h => hg ((h2 a b ha g).1 h))])
  have h3 : (g ∈ A, if g ∈ A then rootLen γ g univ else 0) = (g' ∈ A, if g' ∈ A then rootLen γ g' univ else 0) := congrArg L h
  have h4 : g' ∈ A := (congrArg Prod.fst h3).mp hg
  have h5 := congrArg Prod.snd h3
  simp only [ite_eq_left hg, ite_eq_left h4] at h5
  exact ⟨h4, h5.symm⟩

theorem dset_pre (hγ : γ ∈ Ioo 0 2) (h1 : ∀ f ∈ A, Full2 γ f) (h2 : ∀ a b : ℝ, 0 < a → ∀ f, chg γ hWin (affChart a b) f ∈ A ↔ f ∈ A)
    (J : Set ℝ≥0∞) : RDisk.mk γ ⁻¹' dset γ A J = A ∩ {g | rootLen γ g univ ∈ J} := by
  ext g
  constructor
  · rintro ⟨g', hg', he, hJ⟩
    obtain ⟨h3, h4⟩ := same_disk hγ h1 h2 he hg'
    exact ⟨h3, by rw [mem_ofPred_eq, h4]; exact hJ⟩
  · rintro ⟨h3, h4⟩
    exact ⟨g, h3, rfl, h4⟩

theorem dset_meas (hγ : γ ∈ Ioo 0 2) (hA : MeasurableSet A) (h1 : ∀ f ∈ A, Full2 γ f)
    (h2 : ∀ a b : ℝ, 0 < a → ∀ f, chg γ hWin (affChart a b) f ∈ A ↔ f ∈ A) {J : Set ℝ≥0∞} (hJ : MeasurableSet J) : MeasurableSet (dset γ A J) := by
  have h : MeasurableSet (RDisk.mk γ ⁻¹' dset γ A J) := by
    rw [dset_pre hγ h1 h2]
    exact hA.inter (((Measure.measurable_coe MeasurableSet.univ).comp (measurable_rootLen γ)) hJ)
  exact h

theorem rooted_null (hγ₂ : γ ∈ Ioo (√2) 2) (hA : MeasurableSet A) (h1 : ∀ f ∈ A, Full2 γ f)
    (h2 : ∀ a b : ℝ, 0 < a → ∀ f, chg γ hWin (affChart a b) f ∈ A ↔ f ∈ A) (h3 : ∀ c f, IGBlueprint.shift f c ∈ A ↔ f ∈ A)
    (h4 : ∀ᵐ f ∂diskSeed γ, f ∈ A) {J : Set ℝ≥0∞} (hJ : MeasurableSet J) {l : ℝ} (hl : 0 < l) (hlJ : ENNReal.ofReal l ∈ J) :
    rootedAt γ l (dset γ A J)ᶜ = 0 := by
  have hγ : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ₂.1, hγ₂.2⟩
  have hm : Measurable (resize γ l) := (measurable_resize γ).comp measurable_prodMk_left
  have h5 : ∀ᵐ f ∂diskAt γ 2 l, f ∈ A := by
    rw [diskAt_eq_resize]
    exact (ae_map_iff hm.aemeasurable hA).2 (h4.mono fun f hf => (h3 _ _).2 hf)
  rw [rootedAt, Measure.map_apply (RDisk.measurable_mk γ) (dset_meas hγ hA h1 h2 hJ).compl, preimage_compl, dset_pre hγ h1 h2]
  filter_upwards [h5, MoT.Sk27.ae_rootLen hγ₂ hl] with f h6 h7
  exact ⟨h6, by rw [mem_ofPred_eq, h7.2.1]; exact hlJ⟩

/-! ## All jumps -/

/-- Every jump has a label. -/
theorem exists_label {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {v : ℝ≥0} (hv : v ∈ jumps x) :
    ∃ j n : ℕ, tm (lev j) n x = v ∧ sz (lev j) n x = jump x v := by
  have h1 : Psi x {(v, jump x v)} ≠ 0 := by
    rw [Psi_eq hx, markMeasure, Measure.sum_apply _ (measurableSet_singleton _)]
    refine fun h => ?_
    have := ENNReal.tsum_eq_zero.1 h ⟨v, hv⟩
    rw [Measure.dirac_apply' _ (measurableSet_singleton _), indicator_of_mem (mem_singleton _)] at this
    exact one_ne_zero this
  rw [Psi_apply x (measurableSet_singleton _)] at h1
  obtain ⟨p, hp⟩ : ∃ p : ℕ × ℕ, {x | p ∈ idx x}.indicator
      (fun x => ({(v, jump x v)} : Set (ℝ≥0 × ℝ)).indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) (tm (lev p.1) p.2 x, sz (lev p.1) p.2 x)) x ≠ 0 := by
    by_contra h
    push Not at h
    refine h1 (ENNReal.tsum_eq_zero.2 fun p => ?_)
    have h2 := h p
    by_cases hp : x ∈ {x | p ∈ idx x}
    · rw [indicator_of_mem hp] at h2 ⊢; exact h2
    · rw [indicator_of_notMem hp]
  by_cases hp' : x ∈ {x | p ∈ idx x}
  · rw [indicator_of_mem hp'] at hp
    have h2 := mem_of_indicator_ne_zero hp
    have h3 := mem_singleton_iff.1 h2
    exact ⟨p.1, p.2, congrArg Prod.fst h3, congrArg Prod.snd h3⟩
  · rw [indicator_of_notMem hp'] at hp; exact absurd rfl hp

theorem measurable_path (γ : ℝ) (s : Side) : Measurable (Forest.path : Forest γ s → ℝ≥0 → ℝ) :=
  measurable_fst.comp (measurable_fst.comp (comap_measurable fun F : Forest γ s => ((F.path, markMeasure (jumps F.path) F.disk), IsCadlag F.path)))

/-- Perimeters between `a` and `b`. -/
def win (a b : ℚ) : Set ℝ≥0∞ := {e | e ≠ ⊤ ∧ e.toReal ∈ Ioo (a : ℝ) b}

theorem win_meas (a b : ℚ) : MeasurableSet (win a b) :=
  (measurableSet_singleton ⊤).compl.inter (ENNReal.measurable_toReal measurableSet_Ioo)

theorem one_label (hγ : γ ∈ Ioo (√2) 2) (hA : MeasurableSet A) (h1 : ∀ f ∈ A, Full2 γ f)
    (h2 : ∀ a b : ℝ, 0 < a → ∀ f, chg γ hWin (affChart a b) f ∈ A ↔ f ∈ A) (h3 : ∀ c f, IGBlueprint.shift f c ∈ A ↔ f ∈ A)
    (h4 : ∀ᵐ f ∂diskSeed γ, f ∈ A) (j n : ℕ) (a b : ℚ) :
    ∀ᵐ F : Forest γ s ∂forestLaw γ s, sz (lev j) n F.path ∈ Ioo (a : ℝ) b → F.disk (tm (lev j) n F.path) ∈ dset γ A (win a b) := by
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have k1 : ∀ᵐ F : Forest γ s ∂forestLaw γ s, tm (lev j) n F.path ∈ jumps F.path ∧ sz (lev j) n F.path = jump F.path (tm (lev j) n F.path) := by
    filter_upwards [ae_total (index_range hγ) (MoT.S27FO.path_isPosStable (s := s) hγ) (lev_pos j)] with F hF
    obtain ⟨hc, ht⟩ : IsCadlag F.path ∧ total (lev j) F.path = ⊤ := hF
    obtain ⟨r, hr0, hr, -, he⟩ := exists_nth hc (lev_pos j) (n := n) (by rw [ht]; exact le_top)
    exact ⟨by rw [he]; exact (lev_pos j).trans hr, by rw [he]; exact sz_eq hc hr0 he⟩
  set G : Set (Forest γ s) := {F | sz (lev j) n F.path ∈ Ioo (a : ℝ) b} with hG
  have hGp : MeasurableSet[MeasurableSpace.comap Forest.path MeasurableSpace.pi] G := ⟨_, measurable_sz (lev j) n measurableSet_Ioo, rfl⟩
  have hGm : MeasurableSet G := (measurable_sz (lev j) n).comp (measurable_path γ s) measurableSet_Ioo
  have hD := dset_meas hγ' hA h1 h2 (win_meas a b)
  have k2 := MoT.S27FO.disk_condIndep (s := s) hγ 1 (fun _ (F : Forest γ s) => tm (lev j) n F.path)
    (fun _ => (measurable_tm (lev j) n).comp (comap_measurable _)) (k1.mono fun F hF _ => hF.1)
    (Eventually.of_forall fun F i i' _ => Subsingleton.elim i i') G hGp (fun _ => (dset γ A (win a b))ᶜ) fun _ => hD.compl
  have k3 : ∫⁻ F in G, ∏ _i : Fin 1, rootedAt γ (jump F.path (tm (lev j) n F.path)) (dset γ A (win a b))ᶜ ∂forestLaw γ s = 0 := by
    refine (lintegral_congr_ae ((ae_restrict_iff' hGm).2 ?_)).trans lintegral_zero
    filter_upwards [k1] with F hF hFG
    have h5 : jump F.path (tm (lev j) n F.path) ∈ Ioo (a : ℝ) b := by rw [← hF.2]; exact hFG
    have h6 : 0 < jump F.path (tm (lev j) n F.path) := hF.1
    simp only [Finset.univ_unique, Finset.prod_const, Finset.card_singleton, pow_one]
    exact rooted_null hγ hA h1 h2 h3 h4 (win_meas a b) h6 ⟨ENNReal.ofReal_ne_top, by rw [ENNReal.toReal_ofReal h6.le]; exact h5⟩
  rw [k3] at k2
  refine measure_mono_null (fun F hF => ?_) k2
  simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp] at hF
  exact ⟨hF.1, fun _ => hF.2⟩

/-- **Almost surely the disk at every jump is regular, with the size of the jump as perimeter.** -/
theorem ae_disks (hγ : γ ∈ Ioo (√2) 2) :
    ∀ᵐ F : Forest γ s ∂forestLaw γ s, ∀ v ∈ jumps F.path, Loop (rootLen γ (F.disk v).rep) (jump F.path v) := by
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have hP := MoT.GEN.isProb_diskSeed hγ'
  obtain ⟨A, hA, h1, h4, h2, h3⟩ := exists_full (μ := diskSeed γ) hγ' (seed_full2 hγ)
  have k1 : ∀ᵐ F : Forest γ s ∂forestLaw γ s, ∀ j n : ℕ, ∀ a b : ℚ,
      sz (lev j) n F.path ∈ Ioo (a : ℝ) b → F.disk (tm (lev j) n F.path) ∈ dset γ A (win a b) :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun n => ae_all_iff.2 fun a => ae_all_iff.2 fun b => one_label hγ hA h1 h2 h3 h4 j n a b
  filter_upwards [k1, ae_good (s := s) hγ] with F hF hg v hv
  obtain ⟨j, n, e1, e2⟩ := exists_label hg.1.cadlag hv
  have k2 : ∀ a b : ℚ, jump F.path v ∈ Ioo (a : ℝ) b → (F.disk v).rep ∈ A ∧ rootLen γ (F.disk v).rep univ ∈ win a b := fun a b hab => by
    have h5 := hF j n a b (by rw [e2]; exact hab)
    rw [e1] at h5
    obtain ⟨g, hg, he, hJ⟩ := h5
    obtain ⟨h6, h7⟩ := same_disk hγ' h1 h2 (he.trans (RDisk.mk_rep _).symm) hg
    exact ⟨h6, by rw [h7]; exact hJ⟩
  obtain ⟨a, ha⟩ := exists_rat_lt (jump F.path v)
  obtain ⟨b, hb⟩ := exists_rat_gt (jump F.path v)
  obtain ⟨k3, k4⟩ := k2 a b ⟨ha, hb⟩
  have hn := (h1 _ k3).nice hγ'
  refine ⟨hv, ?_, hn.diffuse⟩
  have k5 : (rootLen γ (F.disk v).rep univ).toReal = jump F.path v := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨c, c1, c2⟩ := exists_rat_btwn h
      exact lt_asymm c1 (k2 c b ⟨c2, hb⟩).2.2.1
    · obtain ⟨c, c1, c2⟩ := exists_rat_btwn h
      exact lt_asymm c2 (k2 a c ⟨ha, c1⟩).2.2.2
  rw [← k5, ENNReal.ofReal_toReal k4.1]

end MoT.S27F6
