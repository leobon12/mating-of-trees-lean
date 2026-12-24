import MoT.S27FO
import MoT.S34J1D

/-!
# Piece 35.J2, part A: the perimeters of the disks of a forest are the sizes of the jumps

`forest_perim`: for almost every forest, for all jumps at once, every chart of the disk of the jump `v` has the perimeter `jump v`. On the list of
jumps this holds since the marked jumps are a Poisson process (27.F1, 27.L1): the set of the points with a wrong perimeter has intensity zero. To
pass to the record `Forest`, whose σ-algebra sees sizes and disks in two separate point measures, these two measures are compared on a countable
basis of open sets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35J2

open MoT.For MoT.Zip MoT.S34J1

variable {γ : ℝ}

theorem measurable_perim (γ : ℝ) : Measurable (perim γ) :=
  ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_rootLen γ)).ennreal_toReal

/-- An affine chart does not change the perimeter. -/
theorem perim_aff {g : HField} (hg : Nice γ g) {a : ℝ} (b : ℝ) (ha : 0 < a) : perim γ (chg γ hWin (affChart a b) g) = perim γ g := by
  have h1 := hg.rule a b 0 1 (by simpa using ha)
  rw [← aff_eq] at h1
  unfold perim
  rw [h1, Measure.map_apply (lineMob_meas _ _ _ _) MeasurableSet.univ, preimage_univ]

/-- **The perimeter as a Borel function of the rooted disk**; it is right on an invariant set of fields which carries all disks. -/
theorem exists_size (hγ : Range γ) : ∃ (A : Set HField) (f : RDisk γ → ℝ), MeasurableSet A ∧ Measurable f ∧
    (∀ g, f (RDisk.mk γ g) = if g ∈ A then perim γ g else 0) ∧ ∀ l : ℝ, 0 < l → ∀ᵐ g ∂diskAt γ 2 l, g ∈ A ∧ perim γ g = l := by
  have hγ' := Zrange hγ
  have := MoT.GEN.isProb_diskSeed hγ'
  obtain ⟨A, a1, a2, a3, a4, a5⟩ := exists_full hγ' (seed_full2 hγ)
  refine ⟨A, Quot.lift (fun g => if g ∈ A then perim γ g else 0) ?_, a1, ?_, fun g => rfl, fun l hl => ?_⟩
  · rintro g _ ⟨a, b, ha, rfl⟩
    by_cases h : g ∈ A
    · simp only [h, (a4 a b ha g).2 h, ite_true]
      exact (perim_aff ((a2 g h).nice hγ') b ha).symm
    · have h' : chg γ hWin (affChart a b) g ∉ A := fun h' => h ((a4 a b ha g).1 h')
      simp only [h, h', ite_false]
  · intro B hB
    exact (Measurable.ite a1 (measurable_perim γ) measurable_const) hB
  · have h1 : ∀ᵐ g ∂diskAt γ 2 l, g ∈ A := by
      rw [diskAt_eq_resize]
      exact (ae_map_iff (meas_fourth γ l).aemeasurable a1).2 (a3.mono fun g hg => (a5 _ _).2 hg)
    filter_upwards [h1, MoT.Sk27.ae_rootLen hγ hl] with g k1 k2
    exact ⟨k1, by unfold perim; rw [k2.2.1, ENNReal.toReal_ofReal hl.le]⟩

/-- On the list of jumps. -/
theorem raw_perim (hγ : Range γ) {A : Set HField} {f : RDisk γ → ℝ} (hA : MeasurableSet A)
    (hf : ∀ g, f (RDisk.mk γ g) = if g ∈ A then perim γ g else 0) (hl : ∀ l : ℝ, 0 < l → ∀ᵐ g ∂diskAt γ 2 l, g ∈ A ∧ perim γ g = l) (s : Side) :
    ∀ᵐ r ∂rawForest γ, ∀ v ∈ Lev.jumps (toForest γ s r).path, f ((toForest γ s r).disk v) = Lev.jump (toForest γ s r).path v := by
  obtain ⟨K, hK, D, k1, k2, k3⟩ := MoT.S27FO.l1_hasMarks hγ
  have hN := Pf.S27_F1.f1_marked_poisson (index_range hγ) (MoT.S27FO.l1_path hγ).2 k2
  set B : Set (ℝ≥0 × ℝ × HField) := {q | 0 < q.2.1 ∧ ¬ (q.2.2 ∈ A ∧ perim γ q.2.2 = q.2.1)} with hB
  have hC : MeasurableSet {q : ℝ × HField | 0 < q.1 ∧ ¬ (q.2 ∈ A ∧ perim γ q.2 = q.1)} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurable_snd hA).inter (measurableSet_eq_fun ((measurable_perim γ).comp measurable_snd) measurable_fst)).compl
  have hBm : MeasurableSet B := measurable_snd hC
  have h0 : (Lev.leb.prod (Sec27.levyUp (4 / γ ^ 2) ⊗ₘ K)) B = 0 := by
    have h1 : (Sec27.levyUp (4 / γ ^ 2) ⊗ₘ K) {q : ℝ × HField | 0 < q.1 ∧ ¬ (q.2 ∈ A ∧ perim γ q.2 = q.1)} = 0 := by
      rw [Measure.compProd_apply hC, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hC)]
      refine Eventually.of_forall fun l => ?_
      by_cases h : 0 < l
      · show K l {g | 0 < l ∧ ¬ (g ∈ A ∧ perim γ g = l)} = 0
        rw [k1 l h]
        exact measure_mono_null (fun g hg => hg.2) (ae_iff.1 (hl l h))
      · show K l {g | 0 < l ∧ ¬ (g ∈ A ∧ perim γ g = l)} = 0
        simp [h]
    have h2 : B = univ ×ˢ {q : ℝ × HField | 0 < q.1 ∧ ¬ (q.2 ∈ A ∧ perim γ q.2 = q.1)} := by ext q; simp [hB]
    rw [h2, Measure.prod_prod, h1, mul_zero]
  have h1 : ∀ᵐ r ∂rawForest γ, Lev.markMeasure (Lev.jumps (Lev.path (fun t (r : RawForest) => rawPath (4 / γ ^ 2) r t) r))
      (fun v => (Lev.jump (Lev.path (fun t (r : RawForest) => rawPath (4 / γ ^ 2) r t) r) v, D v r)) B = 0 := by
    have h2 := hN.law B hBm (by rw [h0]; exact ENNReal.zero_ne_top)
    have h3 : ∀ᵐ x ∂(poissonMeasure (0 : ℝ≥0)).map (fun k : ℕ => (k : ℝ≥0∞)), x = 0 := by
      refine (ae_map_iff (measurable_of_countable _).aemeasurable (measurableSet_singleton 0)).2 ?_
      rw [ae_iff_of_countable]
      intro k hk
      by_contra hne
      have hk0 : k ≠ 0 := fun h => hne (by subst h; exact Nat.cast_zero)
      exact hk (by simp [poissonMeasure_singleton, hk0])
    rw [h0, ENNReal.toNNReal_zero] at h2
    exact ae_of_ae_map h2.aemeasurable (h2.map_eq.symm ▸ h3)
  filter_upwards [h1, k3] with r r1 r2 v hv
  have hv' : v ∈ Lev.jumps (rawPath (4 / γ ^ 2) r) := hv
  rw [r2 v hv' s, hf]
  rw [POIH.mark_apply _ _ hBm, ENNReal.tsum_eq_zero] at r1
  have r3 : B.indicator (1 : ℝ≥0 × ℝ × HField → ℝ≥0∞) (v, Lev.jump (rawPath (4 / γ ^ 2) r) v, D v r) = 0 := r1 ⟨v, hv'⟩
  have r4 : D v r ∈ A ∧ perim γ (D v r) = Lev.jump (rawPath (4 / γ ^ 2) r) v := by
    by_contra h
    rw [indicator_of_mem (show ((v, Lev.jump (rawPath (4 / γ ^ 2) r) v, D v r) : ℝ≥0 × ℝ × HField) ∈ B from ⟨hv', h⟩)] at r3
    exact one_ne_zero r3
  rw [ite_eq_left r4.1, r4.2]
  rfl

theorem mark_congr {S : Type*} [MeasurableSpace S] {J : Set ℝ≥0} {m m' : ℝ≥0 → S} (h : ∀ v ∈ J, m v = m' v) :
    Lev.markMeasure J m = Lev.markMeasure J m' := by
  unfold Lev.markMeasure
  exact congrArg _ (funext fun v => by rw [h v v.2])

/-- Two markings of the jumps which have the same number of points in each set of a countable basis are the same. -/
theorem mark_eq {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {f : ℝ≥0 → ℝ}
    (h : ∀ B ∈ TopologicalSpace.countableBasis (ℝ≥0 × ℝ),
      Lev.markMeasure (Lev.jumps x) (Lev.jump x) B = Lev.markMeasure (Lev.jumps x) f B) : ∀ v ∈ Lev.jumps x, f v = Lev.jump x v := by
  intro v hv
  by_contra hne
  have hv0 : 0 < Lev.jump x v := hv
  have hb := TopologicalSpace.isBasis_countableBasis (ℝ≥0 × ℝ)
  have hm : ∀ B ∈ TopologicalSpace.countableBasis (ℝ≥0 × ℝ), MeasurableSet B := fun B hB => (hb.isOpen hB).measurableSet
  -- a basis set with finitely many points
  obtain ⟨B, hB, hvB, hBU⟩ := hb.exists_subset_of_mem_open
    (show ((v, Lev.jump x v) : ℝ≥0 × ℝ) ∈ Iio (v + 1) ×ˢ Ioi (Lev.jump x v / 2) from ⟨lt_add_one v, half_lt_self hv0⟩)
    (isOpen_Iio.prod isOpen_Ioi)
  have hfin : {w : Lev.jumps x | ((w : ℝ≥0), Lev.jump x w) ∈ B}.Finite := by
    refine Finite.of_finite_image ((Pf.S27_F1.finite_jumps hx (half_pos hv0) (v + 1)).subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨w, hw, rfl⟩
    have := hBU hw
    exact ⟨this.1.le, lt_of_lt_of_le this.2 (le_abs_self _)⟩
  have hfin' : {w : Lev.jumps x | ((w : ℝ≥0), f w) ∈ B}.Finite := by
    refine POIH.mark_finite (hm B hB) ?_
    rw [← h B hB, POIH.mark_apply _ _ (hm B hB), tsum_eq_sum (s := hfin.toFinset) fun w hw => indicator_of_notMem (by simpa using hw) _]
    exact (ENNReal.sum_lt_top.2 fun w _ => by unfold indicator; split_ifs <;> simp).ne
  -- a smaller one without the points of the second marking
  set T : Set (ℝ≥0 × ℝ) := (fun w : Lev.jumps x => ((w : ℝ≥0), f w)) '' {w : Lev.jumps x | ((w : ℝ≥0), f w) ∈ B} with hT
  have hvT : ((v, Lev.jump x v) : ℝ≥0 × ℝ) ∉ T := by
    rintro ⟨w, -, hw⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hw
    have h1 : (w : ℝ≥0) = v := h1
    have h2 : f w = Lev.jump x v := h2
    rw [h1] at h2; exact hne h2
  obtain ⟨C, hC, hvC, hCU⟩ := hb.exists_subset_of_mem_open (show ((v, Lev.jump x v) : ℝ≥0 × ℝ) ∈ B ∩ Tᶜ from ⟨hvB, hvT⟩)
    ((hb.isOpen hB).inter (hfin'.image _).isClosed.isOpen_compl)
  have h0 : Lev.markMeasure (Lev.jumps x) f C = 0 := by
    rw [POIH.mark_apply _ _ (hm C hC), ENNReal.tsum_eq_zero]
    exact fun w => indicator_of_notMem (fun hw => (hCU hw).2 ⟨w, (hCU hw).1, rfl⟩) _
  rw [← h C hC, POIH.mark_apply _ _ (hm C hC), ENNReal.tsum_eq_zero] at h0
  have := h0 ⟨v, hv⟩
  rw [indicator_of_mem (show ((v, Lev.jump x v) : ℝ≥0 × ℝ) ∈ C from hvC)] at this
  exact one_ne_zero this

/-- **The disks of almost every forest have the sizes of the jumps as perimeters**, in every chart `(ℍ; ∞)`. -/
theorem forest_perim (hγ : Range γ) (s : Side) :
    ∀ᵐ F : Forest γ s ∂forestLaw γ s, ∀ v ∈ Lev.jumps F.path, ∀ g, RDisk.mk γ g = F.disk v → perim γ g = Lev.jump F.path v := by
  obtain ⟨A, f, a1, a2, a3, a4⟩ := exists_size hγ
  obtain ⟨N, n1, -, n3⟩ := Pf.S27_F1.stable_jumps (MoT.S27FO.path_isPosStable (s := s) hγ) (index_range hγ) one_pos
  have hφ : Measurable (Prod.map id f : ℝ≥0 × RDisk γ → ℝ≥0 × ℝ) := measurable_id.prodMap a2
  have hM : Measurable fun F : Forest γ s => Lev.markMeasure (Lev.jumps F.path) F.disk :=
    measurable_snd.comp (measurable_fst.comp
      (comap_measurable fun F : Forest γ s => ((F.path, Lev.markMeasure (Lev.jumps F.path) F.disk), IsCadlag F.path)))
  have hpre : ∀ (F : Forest γ s) {B : Set (ℝ≥0 × ℝ)}, MeasurableSet B →
      Lev.markMeasure (Lev.jumps F.path) F.disk (Prod.map id f ⁻¹' B) = Lev.markMeasure (Lev.jumps F.path) (fun v => f (F.disk v)) B := fun F B hB => by
    rw [POIH.mark_apply _ _ (hφ hB), POIH.mark_apply _ _ hB]; rfl
  have hm : ∀ B ∈ TopologicalSpace.countableBasis (ℝ≥0 × ℝ), MeasurableSet B := fun B hB =>
    ((TopologicalSpace.isBasis_countableBasis (ℝ≥0 × ℝ)).isOpen hB).measurableSet
  have hT := MoT.Pf.S27_L1.aemeasurable_toForest (s := s) hγ
  have key : ∀ᵐ F ∂forestLaw γ s, ∀ B ∈ TopologicalSpace.countableBasis (ℝ≥0 × ℝ),
      N F B = Lev.markMeasure (Lev.jumps F.path) F.disk (Prod.map id f ⁻¹' B) := by
    refine (ae_ball_iff (TopologicalSpace.countable_countableBasis _)).2 fun B hB => ?_
    refine (ae_map_iff hT (measurableSet_eq_fun ((Measure.measurable_coe (hm B hB)).comp n1)
      ((Measure.measurable_coe (hφ (hm B hB))).comp hM))).2 ?_
    filter_upwards [ae_of_ae_map hT n3, raw_perim hγ a1 a3 a4 s] with r r1 r2
    show N (toForest γ s r) B = Lev.markMeasure (Lev.jumps (toForest γ s r).path) (toForest γ s r).disk (Prod.map id f ⁻¹' B)
    rw [r1.2.2.2, hpre _ (hm B hB)]
    exact congrArg (fun μ : Measure (ℝ≥0 × ℝ) => μ B) (mark_congr fun v hv => (r2 v hv).symm)
  filter_upwards [n3, key] with F k1 k2 v hv g hg
  have h1 := mark_eq (f := fun v => f (F.disk v)) k1.1 (fun B hB =>
    ((congrArg (fun μ : Measure (ℝ≥0 × ℝ) => μ B) k1.2.2.2).symm.trans (k2 B hB)).trans (hpre F (hm B hB))) v hv
  have hv0 : 0 < Lev.jump F.path v := hv
  have h1 : f (F.disk v) = Lev.jump F.path v := h1
  rw [← hg, a3] at h1
  split_ifs at h1 with h2
  · exact h1
  · exact absurd h1 hv0.ne

end MoT.S35J2
