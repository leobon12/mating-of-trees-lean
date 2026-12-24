import MoT.S33P3BK
import MoT.S33P3A
import MoT.S33P3BH
import MoT.S33P3BJ

/-!
# 33.P3b, part L: the list by disconnection, in law

`side_event`: the law of the list of one side is that of `vals` of the marked list `chainM` under the exterior wedge and independent samples of the
forest, one for each bead.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3B

open MoT.Lev MoT.S32L6C MoT.Zip MoT.Sk33 MoT.S33P1 MoT.Anc For

variable {γ : ℝ} {e : Side} {c : RawChain HField}

theorem weight_range (hγ : Range γ) : 0 < γ ^ 2 - 2 ∧ γ ^ 2 - 2 < γ ^ 2 / 2 := by
  have h2 : (2 : ℝ) < γ ^ 2 := by have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num); nlinarith [hγ.1, Real.sqrt_nonneg 2]
  have hγ' := range_mem hγ
  exact ⟨by linarith, by nlinarith [hγ'.1, hγ'.2]⟩

theorem ae_GC (hγ : Range γ) (e : Side) : ∀ᵐ c ∂thinRaw γ (γ ^ 2 - 2), GC γ e c := by
  filter_upwards [ae_goodF hγ e, MoT.GEN.ae_thin (range_mem hγ) (weight_range hγ).1 (weight_range hγ).2] with c h1 h2
  refine ⟨h1, h1.ext (range_mem hγ), fun i hi => (h2.1 i hi).1, fun T => ?_⟩
  have h3 := ENNReal.add_lt_top.2 ⟨(h2.2.2.2 .left).1 T, (h2.2.2.2 .right).1 T⟩
  rw [← ENNReal.tsum_add] at h3
  refine lt_of_eq_of_lt (tsum_congr fun j => ?_) h3
  split_ifs with h
  · rw [nb_eq (h1.nice j h.1), nb_eq (h1.nice j h.1)]
  · simp

/-- The path of 27.L1. -/
abbrev Xr (γ : ℝ) (t : ℝ≥0) (r : RawForest) : ℝ := rawPath (4 / γ ^ 2) r t

/-- What 27.L1 gives. -/
structure Forest27 (γ : ℝ) (K : Kernel ℝ HField) (D : ℝ≥0 → RawForest → HField) : Prop where
  ker : ∀ l : ℝ, 0 < l → K l = diskAt γ 2 l
  marks : Sec27.HasMarks K (Xr γ) D (rawForest γ)
  disk : ∀ᵐ r ∂rawForest γ, ∀ v ∈ jumps (rawPath (4 / γ ^ 2) r), ∀ s : Side, (toForest γ s r).disk v = RDisk.mk γ (D v r)

/-- **One chain**: the list by disconnection is the concatenation of the segments read backwards. -/
theorem side_fixed (hγ : Range γ) {K : Kernel ℝ HField} {D : ℝ≥0 → RawForest → HField} (H : Forest27 γ K D) (h : GC γ e c) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᵐ r ∂rawForest γ, (fun A : {A : Set (ℝ≥0 × ℝ × RDisk γ) // MeasurableSet A} => sideList γ e c (toForest γ e r) A.1) =
      vals (pts γ κ c fun i => dn (RDisk.mk γ) (backRec (path (Xr γ) r) (path D r) (stL γ e c i) (glA γ e (fieldAt c i)))) := by
  filter_upwards [layout (index_range hγ) (MoT.S27FO.l1_path hγ).2 h hκ, H.disk] with r h1 h2
  funext A
  have hA := A.2
  rw [vals, pts, h1.glue (RDisk.measurable_mk γ) (path D r) (fun i => glL γ (fieldAt c i)) (fun i => RDisk.mk γ (fieldAt c i))
    (fun k => h.block hκ _ k) hA, sideList, Measure.add_apply, Measure.sum_apply _ hA, Measure.sum_apply _ hA]
  congr 1
  · refine tsum_congr fun v => ?_
    rw [Measure.dirac_apply' _ hA, h2 v v.2 e]
    rfl
  · refine tsum_congr fun i => ?_
    rw [Measure.dirac_apply' _ hA, GC.stL_add, glL_eq (h.good.nice i i.2)]
    rfl

/-- **One chain, in law**: independent forward segments. -/
theorem law_fixed (hγ : Range γ) {K : Kernel ℝ HField} [IsMarkovKernel K] {D : ℝ≥0 → RawForest → HField} (H : Forest27 γ K D) (h : GC γ e c)
    {κ : ℝ} (hκ : 0 < κ) {Z : ℝ × RawForest → Seg (RDisk γ)} (hZ : Measurable Z)
    (hZ' : ∀ a : ℝ, 0 < a → ∀ᵐ r ∂rawForest γ, Z (a, r) = dn (RDisk.mk γ) (fwdRec (path (Xr γ) r) (path D r) 0 a))
    {B : Set ({A : Set (ℝ≥0 × ℝ × RDisk γ) // MeasurableSet A} → ℝ≥0∞)} (hB : MeasurableSet B) :
    rawForest γ {r | (fun A : {A : Set (ℝ≥0 × ℝ × RDisk γ) // MeasurableSet A} => sideList γ e c (toForest γ e r) A.1) ∈ B} =
      (Measure.infinitePi fun _ : ℕ => rawForest γ) {ω | vals (pts γ κ c fun i => Z (glA γ e (fieldAt c i), ω i)) ∈ B} := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have h1 := segs_law (index_range hγ) (MoT.S27FO.l1_path hγ).2 K H.marks (RDisk.measurable_mk γ) (I := Ix c) (l := fun i => stL γ e c i)
    (a := fun i => glA γ e (fieldAt c i)) (fun i => by rw [h.stL_eq]; exact ENNReal.toReal_nonneg) h.glA_pos h.disj hZ hZ' Subtype.val_injective
  have h2 := (h1.comp (measurable_vals.comp (measurable_pts γ κ c))).measure_mem_eq hB
  refine Eq.trans (measure_congr ?_) h2
  filter_upwards [side_fixed hγ H h hκ] with r h3
  exact congrArg (· ∈ B) h3

/-- The points of the marked list, as points of part A. -/
def toP (γ κ : ℝ) (y : (ℝ × HField) × Seg (RDisk γ)) : Pnt (RDisk γ) := ((κ * y.1.1).toNNReal, glL γ y.1.2, RDisk.mk γ y.1.2, y.2)

theorem measurable_toP (γ κ : ℝ) : Measurable (toP γ κ) := by
  have h1 : Measurable fun y : (ℝ × HField) × Seg (RDisk γ) => y.1.2 := measurable_snd.comp measurable_fst
  have h2 : Measurable fun y : (ℝ × HField) × Seg (RDisk γ) => (κ * y.1.1).toNNReal :=
    ((measurable_fst.comp measurable_fst).const_mul κ).real_toNNReal
  exact h2.prodMk (((measurable_glL γ).comp h1).prodMk (((RDisk.measurable_mk γ).comp h1).prodMk measurable_snd))

/-- The mark of a bead: the forward segment of its glued length. -/
def segZ (γ : ℝ) (e : Side) (Z : ℝ × RawForest → Seg (RDisk γ)) (y : (ℝ × HField) × RawForest) : Seg (RDisk γ) := Z (glA γ e y.1.2, y.2)

theorem measurable_segZ {Z : ℝ × RawForest → Seg (RDisk γ)} (hZ : Measurable Z) : Measurable (segZ γ e Z) :=
  hZ.comp (((measurable_glA γ e).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)

theorem map_chain (κ : ℝ) (Z : ℝ × RawForest → Seg (RDisk γ)) (q : RawChain HField × (ℕ → RawForest)) :
    (chainM (segZ γ e Z) q).map (toP γ κ) = pts γ κ q.1 fun i => Z (glA γ e (fieldAt q.1 i), q.2 i) := by
  have hm := measurable_toP γ κ
  rw [chainM, Measure.map_sum hm.aemeasurable]
  refine Measure.ext fun A hA => ?_
  rw [pts, Measure.sum_apply _ hA, Measure.sum_apply _ hA]
  refine Eq.trans (tsum_subtype_eq_of_support_subset (s := {n | (q.1 n).isSome}) fun n hn => ?_).symm (tsum_congr fun i => ?_)
  · by_contra hc
    refine hn ?_
    have : q.1 n = none := Option.not_isSome_iff_eq_none.1 hc
    simp [this]
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 i.2
    simp only [fieldAt, lab, hs, Option.elim, Option.map_some, Option.getD_some]
    rw [Measure.map_dirac' hm]
    rfl

/-- **The law of the list of one side.** -/
theorem side_event (hγ : Range γ) (e : Side) {K : Kernel ℝ HField} [IsMarkovKernel K] {D : ℝ≥0 → RawForest → HField} (H : Forest27 γ K D)
    {κ : ℝ} (hκ : 0 < κ) {Z : ℝ × RawForest → Seg (RDisk γ)} (hZ : Measurable Z)
    (hZ' : ∀ a : ℝ, 0 < a → ∀ᵐ r ∂rawForest γ, Z (a, r) = dn (RDisk.mk γ) (fwdRec (path (Xr γ) r) (path D r) 0 a)) :
    AEMeasurable (fun q : RawChain HField × Forest γ e => sideList γ e q.1 q.2) ((rawWedge γ (γ ^ 2 - 2)).prod (forestLaw γ e)) ∧
    ∀ (B : Set (Measure (ℝ≥0 × ℝ × RDisk γ))) (B' : Set ({A : Set (ℝ≥0 × ℝ × RDisk γ) // MeasurableSet A} → ℝ≥0∞)), MeasurableSet B →
      MeasurableSet B' → (∀ m : Measure (ℝ≥0 × ℝ × RDisk γ), m ∈ B ↔ (fun A : {A : Set (ℝ≥0 × ℝ × RDisk γ) // MeasurableSet A} => m A.1) ∈ B') →
      ((rawWedge γ (γ ^ 2 - 2)).prod (forestLaw γ e)) {q | sideList γ e q.1 q.2 ∈ B} =
        ((thinRaw γ (γ ^ 2 - 2)).prod (Measure.infinitePi fun _ : ℕ => rawForest γ)) {q | vals ((chainM (segZ γ e Z) q).map (toP γ κ)) ∈ B'} := by
  have hw : rawWedge γ (γ ^ 2 - 2) = thinRaw γ (γ ^ 2 - 2) := by rw [rawWedge, ite_eq_right (not_le.2 (weight_range hγ).2)]
  have : IsProbabilityMeasure (thinRaw γ (γ ^ 2 - 2)) := hw ▸ inferInstance
  obtain ⟨G, hG, hG'⟩ := S33P3A.side_list hγ e
  have hpb := measurable_plainBeads γ
  have h1 : ∀ᵐ q ∂(rawWedge γ (γ ^ 2 - 2)).prod (forestLaw γ e), sideList γ e q.1 q.2 = G (plainBeads γ q.1, q.2) := by
    have h2 := hG' _ (good_ext hγ e)
    have h3 : (wedge γ (γ ^ 2 - 2)).prod (forestLaw γ e) =
        ((rawWedge γ (γ ^ 2 - 2)).prod (forestLaw γ e)).map (Prod.map (plainBeads γ) id) := by
      rw [← Measure.map_prod_map _ _ hpb measurable_id, Measure.map_id]
      rfl
    rw [h3] at h2
    exact (ae_of_ae_map (hpb.prodMap measurable_id).aemeasurable h2).mono fun q h => h q.1 rfl
  have hGm : Measurable fun q : RawChain HField × Forest γ e => G (plainBeads γ q.1, q.2) := hG.comp ((hpb.comp measurable_fst).prodMk measurable_snd)
  refine ⟨hGm.aemeasurable.congr (h1.mono fun q h => h.symm), fun B B' hB hB' hBB => ?_⟩
  have hS := hGm hB
  have e1 : ((rawWedge γ (γ ^ 2 - 2)).prod (forestLaw γ e)) {q | sideList γ e q.1 q.2 ∈ B} =
      ((rawWedge γ (γ ^ 2 - 2)).prod (forestLaw γ e)) ((fun q => G (plainBeads γ q.1, q.2)) ⁻¹' B) := by
    refine measure_congr ?_
    filter_upwards [h1] with q h
    exact congrArg (· ∈ B) h
  have hT : MeasurableSet {q : RawChain HField × (ℕ → RawForest) | vals ((chainM (segZ γ e Z) q).map (toP γ κ)) ∈ B'} :=
    (measurable_vals.comp ((Measure.measurable_map _ (measurable_toP γ κ)).comp (measurable_chainM (measurable_segZ hZ)))) hB'
  rw [e1, Measure.prod_apply hS, Measure.prod_apply hT, hw]
  rw [hw] at h1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_GC hγ e, Measure.ae_ae_of_ae_prod h1] with c h2 h3
  have hf := MoT.Pf.S27_L1.aemeasurable_toForest (s := e) hγ
  rw [forestLaw, Measure.map_apply_of_aemeasurable hf (measurable_prodMk_left hS)]
  have h4 := ae_of_ae_map hf h3
  refine Eq.trans (measure_congr ?_) ((law_fixed hγ H h2 hκ hZ hZ' hB').trans ?_)
  · filter_upwards [h4] with r h5
    refine propext ?_
    exact (Iff.of_eq (congrArg (· ∈ B) h5.symm)).trans (hBB _)
  · congr 1
    ext ω
    exact iff_of_eq (congrArg (fun n => vals n ∈ B') (map_chain κ Z (c, ω)).symm)

end MoT.S33P3B
