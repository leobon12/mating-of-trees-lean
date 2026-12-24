/-
23.T2 for the Euclidean clock: the topology of the images of intervals of the contour parametrized
by area (node T2 of `docs/reading/section-23.md`).
-/
import MoT.Sec23Words
import IGBlueprint.Lib.N32_2Closed
import IGBlueprint.Lib.N32_2FinLaw
import IGBlueprint.Lib.N32_2FinAsm

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin
open scoped NNReal ENNReal Real

namespace MoT.Sec23

/-- Every closed interval image of `η` is the closure of its interior. -/
def Solid (η : ℝ → ℂ) : Prop :=
  ∀ a b : ℝ, a < b → η '' Icc a b = closure (interior (η '' Icc a b))

/-- It is enough to know this at the times of a dense set. -/
theorem solid_of_dense {η : ℝ → ℂ} (hc : Continuous η) {D : Set ℝ} (hD : Dense D)
    (h : ∀ s ∈ D, ∀ t ∈ D, s < t → ∀ q ∈ D, q ∈ Ioo s t →
      η q ∈ closure (interior (η '' Icc s t))) : Solid η := by
  intro a b hab
  have hK : IsClosed (η '' Icc a b) := (isCompact_Icc.image hc).isClosed
  refine Subset.antisymm ?_ (hK.closure_subset_iff.2 interior_subset)
  have h1 : η '' (Ioo a b ∩ D) ⊆ closure (interior (η '' Icc a b)) := by
    rintro _ ⟨q, ⟨hq, hqD⟩, rfl⟩
    obtain ⟨s, hsD, hs⟩ := hD.exists_between hq.1
    obtain ⟨t, htD, ht⟩ := hD.exists_between hq.2
    exact closure_mono (interior_mono (image_mono (Icc_subset_Icc hs.1.le ht.2.le)))
      (h s hsD t htD (hs.2.trans ht.1) q hqD ⟨hs.2, ht.1⟩)
  have h2 : Icc a b ⊆ closure (Ioo a b ∩ D) := by
    rw [← closure_Ioo hab.ne]
    exact closure_minimal (hD.open_subset_closure_inter isOpen_Ioo) isClosed_closure
  exact (image_mono h2).trans ((image_closure_subset_closure_image hc).trans
    (closure_minimal h1 isClosed_closure))

/-- The property survives an increasing change of time. -/
theorem Solid.comp {η : ℝ → ℂ} (h : Solid η) (τ : ℝ ≃o ℝ) : Solid (η ∘ τ) := fun a b hab => by
  rw [image_comp, τ.image_Icc]
  exact h _ _ (τ.strictMono hab)

/-! ### The property as a measurable event -/

/-- The same property read at rational times and points of a countable dense set. -/
def SolidRead (η : ℝ → ℂ) : Prop :=
  ∀ s t : ℚ, (s : ℝ) < t → ∀ q : ℚ, (q : ℝ) ∈ Ioo (s : ℝ) t → ∀ n : ℕ, ∃ i m : ℕ,
    dist (η q) (TopologicalSpace.denseSeq ℂ i) < 1 / (n + 1) ∧
      ∀ j, dist (TopologicalSpace.denseSeq ℂ j) (TopologicalSpace.denseSeq ℂ i) < 1 / (m + 1) →
        IGBlueprint.Lib.N32_2Fin.Hit η s t (TopologicalSpace.denseSeq ℂ j)

theorem solidRead_iff {η : ℝ → ℂ} (hc : Continuous η) : SolidRead η ↔ Solid η := by
  set d := TopologicalSpace.denseSeq ℂ with hd
  have hdd : DenseRange d := TopologicalSpace.denseRange_denseSeq ℂ
  have hK : ∀ s t : ℝ, IsClosed (η '' Icc s t) := fun s t => (isCompact_Icc.image hc).isClosed
  constructor
  · intro h
    refine solid_of_dense hc (Rat.denseRange_cast (𝕜 := ℝ)) ?_
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hst _ ⟨q, rfl⟩ hq
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨i, m, h1, h2⟩ := h s t hst q hq n
    refine ⟨d i, ?_, h1.trans hn⟩
    refine mem_interior.2 ⟨ball (d i) (1 / (m + 1)), ?_, isOpen_ball,
      mem_ball_self (by positivity)⟩
    refine (hdd.open_subset_closure_inter isOpen_ball).trans ((hK s t).closure_subset_iff.2 ?_)
    rintro _ ⟨hw, j, rfl⟩
    exact (hit_iff hc hst _).1 (h2 j hw)
  · intro h s t hst q hq n
    have hmem : η q ∈ closure (interior (η '' Icc (s : ℝ) t)) :=
      h s t hst ▸ mem_image_of_mem η (Ioo_subset_Icc_self hq)
    have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
    obtain ⟨y, hy, hqy⟩ := Metric.mem_closure_iff.1 hmem _ (half_pos hn)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
    obtain ⟨i, hi⟩ := hdd.exists_dist_lt y (lt_min (half_pos hn) (half_pos hε))
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨i, m, ?_, fun j hj => (hit_iff hc hst _).2 (interior_subset (hball ?_))⟩
    · have := dist_triangle (η q) y (d i)
      linarith [hi.trans_le (min_le_left _ _)]
    · rw [mem_ball]
      have := dist_triangle (d j) (d i) y
      rw [dist_comm (d i) y] at this
      linarith [hi.trans_le (min_le_right _ _)]

theorem measurableSet_solid : MeasurableSet {c : Contour | Continuous c.η ∧ Solid c.η} := by
  have h1 : Measurable fun c : Contour => SolidRead c.η := by
    refine Measurable.forall fun s => Measurable.forall fun t => Measurable.forall fun _ =>
      Measurable.forall fun q => Measurable.forall fun _ => Measurable.forall fun n =>
      Measurable.exists fun i => Measurable.exists fun m => Measurable.and ?_
        (Measurable.forall fun j => Measurable.forall fun _ => meas_hit_at _ _ _)
    exact measurableSet_setOfPred.1
      (measurableSet_lt ((meas_eval q).dist measurable_const) measurable_const)
  have h2 : {c : Contour | Continuous c.η ∧ Solid c.η} =
      {c | Continuous c.η} ∩ {c | SolidRead c.η} := by
    ext c
    exact and_congr_right fun h => (solidRead_iff h).symm
  rw [h2]
  exact meas_cont.inter (measurableSet_setOfPred.2 h1)

/-! ### Almost every contour -/

/-- A contour with the frozen properties for a list of seeds has the property. -/
theorem solid_of_realizes {k : ℝ} {c : Contour} {z : SeedList} {L R : Tree}
    (h : c.realizes k z L R) : Solid c.η := by
  obtain ⟨-, -, hu, hm, hcell⟩ := h
  obtain ⟨hcont, T, hTd, -, hlt, hval⟩ := hu.1
  have hthr : ∀ i, c.through (z i) = T i := fun i => by
    have h1 : T i ∈ c.η ⁻¹' {z i} := hval i
    rw [hm i] at h1
    exact (mem_singleton_iff.1 h1).symm
  refine solid_of_dense hcont hTd ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij q _ hq
  have h1 := (hcell i j ((hlt i j).2 hij)).1
  unfold Contour.interval at h1
  rw [hthr i, hthr j] at h1
  exact h1 ▸ mem_image_of_mem _ (Ioo_subset_Icc_self hq)

/-- **23.T2, the property of the random curve.** Almost surely the contour parametrized by area is
proper, onto, in area time, and every closed interval image is the closure of its interior. -/
theorem t23_2 (k : ℝ) (hk : flowing k) : ∀ᵐ c ∂contourLaw k, c.atArea ∧ Solid c.η := by
  have key := IGBlueprint.Lib.N32_2Fin.n32_2 k hk
  obtain ⟨z, L, R, ht⟩ := exists_trees hk
  have h12 := key.1.2 (plaw (sd k)) z id L R ht
  have h13 : (plaw (sd k)).map (reduceField (period k)) = wpField (period k) := by
    have := reduce_law hk
    rw [IGBlueprint.Lib.N29_11Fin.sd_r hk] at this
    exact this
  have hG : MeasurableSet ({c : Contour | c.atArea ∧ c.centered} ∩
      {c | Continuous c.η ∧ Solid c.η}) := MeasurableSet.inter lawStep measurableSet_solid
  have h14 : ∀ᵐ c ∂contourLaw k, c ∈ {c : Contour | c.atArea ∧ c.centered} ∩
      {c | Continuous c.η ∧ Solid c.η} := by
    unfold contourLaw
    rw [ae_map_iff key.1.1.aemeasurable (by exact hG), ← h13]
    refine (ae_map_iff (IGBlueprint.Lib.N21_2.measurable_reduce _).aemeasurable
      (key.1.1 hG)).2 ?_
    filter_upwards [h12] with y hy
    exact ⟨⟨hy.1, hy.2.1⟩, hy.1.1.1, solid_of_realizes hy⟩
  filter_upwards [h14] with c hc using ⟨hc.1.1, hc.2.2⟩

/-! ### The topology of the interval images -/

theorem isProperMap_of_atArea {c : Contour} (hc : c.atArea) : IsProperMap c.η := by
  have hp := hc.1
  have hcoc : Tendsto c.η (atBot ⊔ atTop) (cocompact ℂ) := by
    rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]
    exact hp.2.1.sup hp.2.2
  refine isProperMap_iff_tendsto_cocompact.2 ⟨hp.1, ?_⟩
  rwa [cocompact_eq_atBot_atTop]

theorem solid_Iic {c : Contour} (hc : c.atArea) (hs : Solid c.η) (a : ℝ) :
    c.η '' Iic a = closure (interior (c.η '' Iic a)) := by
  refine Subset.antisymm ?_ (((isProperMap_of_atArea hc).isClosedMap _ isClosed_Iic
    ).closure_subset_iff.2 interior_subset)
  rintro _ ⟨t, ht, rfl⟩
  have ht' : t ≤ a := ht
  have h1 : c.η t ∈ closure (interior (c.η '' Icc (t - 1) a)) :=
    hs (t - 1) a (by linarith) ▸ mem_image_of_mem _ ⟨by linarith, ht'⟩
  exact closure_mono (interior_mono (image_mono Icc_subset_Iic_self)) h1

theorem solid_Ici {c : Contour} (hc : c.atArea) (hs : Solid c.η) (b : ℝ) :
    c.η '' Ici b = closure (interior (c.η '' Ici b)) := by
  refine Subset.antisymm ?_ (((isProperMap_of_atArea hc).isClosedMap _ isClosed_Ici
    ).closure_subset_iff.2 interior_subset)
  rintro _ ⟨t, ht, rfl⟩
  have ht' : b ≤ t := ht
  have h1 : c.η t ∈ closure (interior (c.η '' Icc b (t + 1))) :=
    hs b (t + 1) (by linarith) ▸ mem_image_of_mem _ ⟨ht', by linarith⟩
  exact closure_mono (interior_mono (image_mono Icc_subset_Ici_self)) h1

/-- The past and the future of two times in order share a set of area zero. -/
theorem volume_past_inter_future {c : Contour} (hc : c.atArea) {a b : ℝ} (hab : a ≤ b) :
    volume (c.η '' Iic a ∩ c.η '' Ici b) = 0 := by
  have hvol : ∀ s t, s ≤ t → volume (c.η '' Icc s t) = ENNReal.ofReal (t - s) := hc.2.2
  have hsub : c.η '' Iic a ∩ c.η '' Ici b ⊆
      ⋃ n : ℕ, c.η '' Icc (a - n) a ∩ c.η '' Icc b (b + n) := by
    rintro z ⟨⟨s, hs, rfl⟩, t, ht, hts⟩
    have hs' : s ≤ a := hs
    have ht' : b ≤ t := ht
    obtain ⟨n, hn⟩ := exists_nat_ge (max (a - s) (t - b))
    have h1 := le_of_max_le_left hn
    have h2 := le_of_max_le_right hn
    exact mem_iUnion.2 ⟨n, mem_image_of_mem _ ⟨by linarith, hs'⟩, t, ⟨ht', by linarith⟩, hts⟩
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  set A := c.η '' Icc (a - n) a with hA
  set C := c.η '' Icc a b with hC
  set B := c.η '' Icc b (b + n) with hB
  have hBm : MeasurableSet B := (isCompact_Icc.image hc.1.1).measurableSet
  have hall : A ∪ C ∪ B = c.η '' Icc (a - n) (b + n) := by
    rw [hA, hB, hC, ← image_union, ← image_union, Icc_union_Icc_eq_Icc (by linarith) hab,
      Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
  have h1 : ENNReal.ofReal (n + n) + ENNReal.ofReal (b - a) ≤
      volume (A ∪ B) + ENNReal.ofReal (b - a) := by
    calc ENNReal.ofReal (n + n) + ENNReal.ofReal (b - a)
        = volume (A ∪ C ∪ B) := by
          rw [hall, hvol _ _ (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1; ring
      _ ≤ volume (A ∪ B) + volume C := by
          rw [union_right_comm]; exact measure_union_le _ _
      _ = volume (A ∪ B) + ENNReal.ofReal (b - a) := by rw [hC, hvol _ _ hab]
  have h2 : ENNReal.ofReal (n + n) ≤ volume (A ∪ B) :=
    (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h1
  have h3 : volume (A ∪ B) + volume (A ∩ B) = ENNReal.ofReal (n + n) := by
    rw [measure_union_add_inter _ hBm, hA, hB, hvol _ _ (by linarith), hvol _ _ (by linarith),
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  have h4 : ENNReal.ofReal (n + n) + volume (A ∩ B) ≤ ENNReal.ofReal (n + n) + 0 := by
    rw [add_zero]
    exact (add_le_add h2 le_rfl).trans h3.le
  exact nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 h4)

theorem disjoint_past_future {c : Contour} (hc : c.atArea) {a b : ℝ} (hab : a ≤ b) :
    Disjoint (interior (c.η '' Iic a)) (interior (c.η '' Ici b)) := by
  refine disjoint_iff_inter_eq_empty.2 ?_
  refine (isOpen_interior.inter isOpen_interior).eq_empty_of_measure_zero (μ := volume) ?_
  exact measure_mono_null (inter_subset_inter interior_subset interior_subset)
    (volume_past_inter_future hc hab)

theorem interior_past_eq {c : Contour} (hc : c.atArea) (hs : Solid c.η) (a : ℝ) :
    interior (c.η '' Iic a) = ⋃ n : ℕ, interior (c.η '' Icc (a - n) a) := by
  refine Subset.antisymm (fun z hz => ?_)
    (iUnion_subset fun n => interior_mono (image_mono Icc_subset_Iic_self))
  have hF : IsClosed (c.η '' Ici a) := (isProperMap_of_atArea hc).isClosedMap _ isClosed_Ici
  have hzF : z ∉ c.η '' Ici a := fun h => by
    rw [solid_Ici hc hs a] at h
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 h _ isOpen_interior hz
    exact disjoint_left.1 (disjoint_past_future hc le_rfl) hw hw'
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter hF.isOpen_compl) z ⟨hz, hzF⟩
  have hsub : closedBall z (r / 2) ⊆ interior (c.η '' Iic a) ∩ (c.η '' Ici a)ᶜ :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hcpt := (isProperMap_of_atArea hc).isCompact_preimage (isCompact_closedBall z (r / 2))
  obtain ⟨m, hm⟩ := hcpt.bddBelow
  obtain ⟨n, hn⟩ := exists_nat_ge (a - m)
  refine mem_iUnion.2 ⟨n, mem_interior.2 ⟨ball z (r / 2), fun w hw => ?_, isOpen_ball,
    mem_ball_self (half_pos hr)⟩⟩
  obtain ⟨t, rfl⟩ := hc.2.1 w
  have ht : t ∈ c.η ⁻¹' closedBall z (r / 2) := ball_subset_closedBall hw
  have hta : t ≤ a :=
    le_of_not_ge fun h => (hsub ht).2 (mem_image_of_mem _ h)
  have := hm ht
  exact mem_image_of_mem _ ⟨by linarith, hta⟩

theorem interior_future_eq {c : Contour} (hc : c.atArea) (hs : Solid c.η) (b : ℝ) :
    interior (c.η '' Ici b) = ⋃ n : ℕ, interior (c.η '' Icc b (b + n)) := by
  refine Subset.antisymm (fun z hz => ?_)
    (iUnion_subset fun n => interior_mono (image_mono Icc_subset_Ici_self))
  have hP : IsClosed (c.η '' Iic b) := (isProperMap_of_atArea hc).isClosedMap _ isClosed_Iic
  have hzP : z ∉ c.η '' Iic b := fun h => by
    rw [solid_Iic hc hs b] at h
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 h _ isOpen_interior hz
    exact disjoint_left.1 (disjoint_past_future hc le_rfl) hw' hw
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter hP.isOpen_compl) z ⟨hz, hzP⟩
  have hsub : closedBall z (r / 2) ⊆ interior (c.η '' Ici b) ∩ (c.η '' Iic b)ᶜ :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hcpt := (isProperMap_of_atArea hc).isCompact_preimage (isCompact_closedBall z (r / 2))
  obtain ⟨m, hm⟩ := hcpt.bddAbove
  obtain ⟨n, hn⟩ := exists_nat_ge (m - b)
  refine mem_iUnion.2 ⟨n, mem_interior.2 ⟨ball z (r / 2), fun w hw => ?_, isOpen_ball,
    mem_ball_self (half_pos hr)⟩⟩
  obtain ⟨t, rfl⟩ := hc.2.1 w
  have ht : t ∈ c.η ⁻¹' closedBall z (r / 2) := ball_subset_closedBall hw
  have htb : b ≤ t :=
    le_of_not_ge fun h => (hsub ht).2 (mem_image_of_mem _ h)
  have := hm ht
  exact mem_image_of_mem _ ⟨htb, by linarith⟩

/-- **23.T2, the topology of the past, an interval and the future.** -/
theorem t23_2_topology {c : Contour} (hc : c.atArea) (hs : Solid c.η) {a b : ℝ} (hab : a < b) :
    c.η '' Icc a b = closure (interior (c.η '' Icc a b)) ∧
    c.η '' Iic a = closure (interior (c.η '' Iic a)) ∧
    c.η '' Ici b = closure (interior (c.η '' Ici b)) ∧
    interior (c.η '' Icc a b) = (c.η '' Iic a ∪ c.η '' Ici b)ᶜ ∧
    Disjoint (interior (c.η '' Iic a)) (interior (c.η '' Icc a b)) ∧
    Disjoint (interior (c.η '' Icc a b)) (interior (c.η '' Ici b)) ∧
    Disjoint (interior (c.η '' Iic a)) (interior (c.η '' Ici b)) ∧
    volume (c.η '' Iic a ∩ c.η '' Ici b) = 0 ∧
    interior (c.η '' Iic a) = ⋃ n : ℕ, interior (c.η '' Icc (a - n) a) ∧
    interior (c.η '' Ici b) = ⋃ n : ℕ, interior (c.η '' Icc b (b + n)) := by
  have h := interior_eq_compl hc hab.le
  refine ⟨hs a b hab, solid_Iic hc hs a, solid_Ici hc hs b, h, ?_, ?_,
    disjoint_past_future hc hab.le, volume_past_inter_future hc hab.le,
    interior_past_eq hc hs a, interior_future_eq hc hs b⟩
  · rw [h]
    exact disjoint_left.2 fun z hz hz' => hz' (Or.inl (interior_subset hz))
  · rw [h]
    exact disjoint_left.2 fun z hz hz' => hz (Or.inr (interior_subset hz'))

/-- **23.T2, the components.** Each component of the interior of an interval image is simply
connected and is not the plane. -/
theorem t23_2_component {c : Contour} (hc : c.atArea) {a b : ℝ} {x : ℂ}
    (hx : x ∈ interior (c.η '' Icc a b)) :
    IsSimplyConnected (connectedComponentIn (interior (c.η '' Icc a b)) x) ∧
      connectedComponentIn (interior (c.η '' Icc a b)) x ≠ univ := by
  have hab : a ≤ b := nonempty_Icc.1 (image_nonempty.1 ⟨x, interior_subset hx⟩)
  set U := connectedComponentIn (interior (c.η '' Icc a b)) x with hU
  have hUo : IsOpen U := isOpen_interior.connectedComponentIn
  have hne : U ≠ univ := fun h => by
    have hsub : (univ : Set ℂ) ⊆ c.η '' Icc a b :=
      h ▸ (connectedComponentIn_subset _ _).trans interior_subset
    exact noncompact_univ ℂ
      ((isCompact_Icc.image hc.1.1).of_isClosed_subset isClosed_univ hsub)
  refine ⟨?_, hne⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo x (mem_connectedComponentIn hx)
  have hy : x + (ε / 2 : ℝ) ∈ U := hball (by
    rw [mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
    exact half_lt_self hε)
  have hxy : x + (ε / 2 : ℝ) ≠ x := fun h =>
    (half_pos hε).ne' (Complex.ofReal_eq_zero.1 (by simpa using h))
  obtain ⟨φ, hφd, hφi, hφim, -⟩ := exists_chart hc hab hx hy hxy
  set e := QuantumZipper.CA.univalentOPH isOpen_ball hφd hφi with he
  have : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  have hsrc : e.source = ball 0 1 := rfl
  have htgt : e.target = U := hφim
  have h1 : ContractibleSpace U :=
    ((Homeomorph.setCongr hsrc.symm).trans
      (e.toHomeomorphSourceTarget.trans (Homeomorph.setCongr htgt))).symm.contractibleSpace
  change SimplyConnectedSpace U
  infer_instance

/-- **23.T2, the labels.** The times of a dense set are dense inside, and a point visited only once
at a time of `(a, b)` lies inside. -/
theorem t23_2_labels {c : Contour} (hc : c.atArea) {a b : ℝ} (hab : a < b) {Q : Set ℝ}
    (hQ : Dense Q) :
    interior (c.η '' Icc a b) ⊆ closure (c.η '' (Q ∩ Ioo a b)) ∧
      ∀ q ∈ Ioo a b, c.η ⁻¹' {c.η q} = {q} → c.η q ∈ interior (c.η '' Icc a b) := by
  constructor
  · have h2 : Icc a b ⊆ closure (Q ∩ Ioo a b) := by
      rw [← closure_Ioo hab.ne, inter_comm]
      exact closure_minimal (hQ.open_subset_closure_inter isOpen_Ioo) isClosed_closure
    exact interior_subset.trans
      ((image_mono h2).trans (image_closure_subset_closure_image hc.1.1))
  · intro q hq h1
    rw [interior_eq_compl hc hab.le]
    rintro (⟨t, ht, htq⟩ | ⟨t, ht, htq⟩)
    · have : t = q := (Set.ext_iff.1 h1 t).1 htq
      exact absurd (this ▸ ht : q ≤ a) (not_le.2 hq.1)
    · have : t = q := (Set.ext_iff.1 h1 t).1 htq
      exact absurd (this ▸ ht : b ≤ q) (not_le.2 hq.2)

end MoT.Sec23
