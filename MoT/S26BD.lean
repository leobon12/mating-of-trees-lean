import MoT.S26BC
import MoT.S26BA

/-!
# 26.B, part D: the timed disk of an interval which is read in a closed chart with the root at `∞`

`Lift.timed`: if the first point is `∞`, the last one on the boundary, and the area is an area measure of 24.N10, then the median chart gives the timed
disk; if almost every time is the only visit of its point, its curve is a curve of the closed disk. Deterministic.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib Metric
open scoped NNReal ENNReal Real Classical

namespace MoT.S26B

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Pf.S24_N10

variable {γ : ℝ} {h : PlaneField} {c : Contour} {A B : ℝ} {F : SphereMap} {g : HField} {β : ℝ → Sph}

/-- The affine automorphism `z ↦ a z + t` of the sphere. -/
def affH (a t : ℝ) (ha : 0 < a) : Sph ≃ₜ Sph :=
  (HydroBdry.mulH (a : ℂ) (Complex.ofReal_ne_zero.2 ha.ne')).trans (SphereRiemann.shiftH (t : ℂ))

theorem affH_pt {a t : ℝ} (ha : 0 < a) (z : ℂ) : affH a t ha (pt z) = pt (chart a t z) := rfl
theorem affH_pole {a t : ℝ} (ha : 0 < a) : affH a t ha pole = pole := rfl

theorem bij_chart {a : ℝ} (t : ℝ) (ha : 0 < a) : BijOn (chart a t) (points hWin) (points hWin) :=
  ⟨(conf_chart t ha).maps, (conf_chart t ha).inj, fun w hw => by
    have h1 := chart_inv t ha w
    refine ⟨_, ?_, h1.1⟩
    show 0 < (chart a⁻¹ (-t / a) w).im
    rw [chart_im]; exact mul_pos (inv_pos.2 ha) hw⟩

/-- `leb` of a set of times counted from `A`. -/
theorem leb_shift {p : Sph → Prop} {q : C(ℝ≥0, Sph)} (hp : MeasurableSet {x | p x})
    (hq : ∀ u ∈ Icc A B, q (u - A).toNNReal = β u) : leb {u : ℝ≥0 | (u : ℝ) ≤ B - A ∧ p (q u)} = volume {u | u ∈ Icc A B ∧ p (β u)} := by
  have hm : MeasurableSet {u : ℝ≥0 | (u : ℝ) ≤ B - A ∧ p (q u)} :=
    (measurableSet_le measurable_subtype_coe measurable_const).inter (q.continuous.measurable hp)
  rw [leb, Measure.map_apply measurable_real_toNNReal hm, Measure.restrict_apply (measurable_real_toNNReal hm),
    ← measure_preimage_add_right volume (-A)]
  congr 1
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ici, mem_Icc, ← sub_eq_add_neg]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [Real.coe_toNNReal _ h3] at h1
    have hu : u ∈ Icc A B := ⟨by linarith, by linarith⟩
    exact ⟨hu, hq u hu ▸ h2⟩
  · rintro ⟨hu, h2⟩
    have h3 : 0 ≤ u - A := by linarith [hu.1]
    rw [Real.coe_toNNReal _ h3, hq u hu]
    exact ⟨⟨by linarith [hu.2], h2⟩, h3⟩

theorem meas_half : MeasurableSet IGBlueprint.half := (OnePoint.isOpenMap_coe _ hWin.isOpen).measurableSet

/-- The median chart. -/
theorem Lift.median (hγ : γ ∈ Ioo 0 2) (H : Lift γ h c A B F g β) (h0 : β A = pole) (hl : β B ∈ frontier IGBlueprint.half)
    (hh : IsHalfArea (qArea γ g)) : ∃ (F' : SphereMap) (g' : HField) (β' : ℝ → Sph), Lift γ h c A B F' g' β' ∧ β' A = pole ∧
      β' B ∈ frontier IGBlueprint.half ∧ IsHalfArea (qArea γ g') ∧ IsBalanced (qArea γ g') := by
  obtain ⟨hd, hb, -⟩ := existsUnique_chart (qArea γ g) hh
  have hK := homeo_half (K := affH (medIm (qArea γ g)) (medRe (qArea γ g)) hd) (bij_chart (medRe (qArea γ g)) hd) fun z _ => rfl
  have hA := area_aff hγ H.good (medRe (qArea γ g)) hd
  refine ⟨_, _, _, H.change hγ (affH (medIm (qArea γ g)) (medRe (qArea γ g)) hd) (conf_chart (medRe (qArea γ g)) hd).diff
    (bij_chart (medRe (qArea γ g)) hd) fun z _ => rfl, ?_, ?_, ?_, ?_⟩
  · show (affH (medIm (qArea γ g)) (medRe (qArea γ g)) hd).symm (β A) = pole
    rw [h0, Homeomorph.symm_apply_eq]; rfl
  · have h1 : (affH (medIm (qArea γ g)) (medRe (qArea γ g)) hd).symm '' frontier IGBlueprint.half = frontier IGBlueprint.half := by
      conv_lhs => rw [← hK]
      rw [← Homeomorph.image_frontier, ← image_comp]; simp
    rw [← h1]; exact mem_image_of_mem _ hl
  · rw [hA]; exact isHalfArea_map hh (inv_pos.2 hd)
  · rw [hA]; exact hb

/-- The curve as a function of the time since `A`, constant after `B - A`. -/
theorem Lift.path (H : Lift γ h c A B F g β) : ∃ q : C(ℝ≥0, Sph), (∀ u : ℝ≥0, (u : ℝ) ≤ B - A → q u = β (A + u)) ∧
    (∀ u : ℝ≥0, B - A ≤ u → q u = β B) := by
  have hAB : 0 ≤ B - A := sub_nonneg.2 H.lt.le
  have hmem : ∀ u : ℝ≥0, A + min (u : ℝ) (B - A) ∈ Icc A B := fun u =>
    ⟨le_add_of_nonneg_right (le_min u.2 hAB), by linarith [min_le_right (u : ℝ) (B - A)]⟩
  refine ⟨⟨fun u => β (A + min (u : ℝ) (B - A)), H.cont.comp_continuous (by fun_prop) hmem⟩, fun u hu => ?_, fun u hu => ?_⟩
  · show β (A + min (u : ℝ) (B - A)) = _
    rw [min_eq_left hu]
  · show β (A + min (u : ℝ) (B - A)) = _
    rw [min_eq_right hu, add_sub_cancel]

/-- The timed disk, if the chart is centred. -/
theorem Lift.disk (H : Lift γ h c A B F g β) (h0 : β A = pole) (hl : β B ∈ frontier IGBlueprint.half)
    (hh : IsHalfArea (qArea γ g)) (hb : IsBalanced (qArea γ g)) : ∃ q, IsTimedDisk γ h c A B q := by
  have hAB : 0 ≤ B - A := sub_nonneg.2 H.lt.le
  obtain ⟨q, hq1, hq2⟩ := H.path
  have hq3 : ∀ u ∈ Icc A B, q (u - A).toNNReal = β u := fun u hu => by
    have h1 : ((u - A).toNNReal : ℝ) = u - A := Real.coe_toNNReal _ (sub_nonneg.2 hu.1)
    rw [hq1 _ (by rw [h1]; linarith [hu.2]), h1, add_sub_cancel]
  have hend : q (B - A).toNNReal = β B := hq2 _ (Real.coe_toNNReal _ hAB).ge
  refine ⟨(g, q), ⟨H.lt, ⟨F, H.chart, H.field, fun u hu => ?_⟩, ?_, fun u hu => ?_, ?_, ?_, hh, hb, fun S hS hSm => ?_, ?_⟩⟩
  · show F (q u) = _
    rw [hq1 u hu]
    exact H.lift _ ⟨le_add_of_nonneg_right u.2, by linarith⟩
  · show q 0 = pole
    rw [hq1 0 (by simpa using hAB), NNReal.coe_zero, add_zero, h0]
  · show q u = q _
    rw [hq2 u hu, hend]
  · show q '' _ = _
    rw [← H.onto]
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨A + u, ⟨le_add_of_nonneg_right u.2, by linarith [show (u : ℝ) ≤ B - A from hu]⟩, (hq1 u hu).symm⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(u - A).toNNReal, ?_, hq3 u hu⟩
      show ((u - A).toNNReal : ℝ) ≤ B - A
      rw [Real.coe_toNNReal _ (sub_nonneg.2 hu.1)]; linarith [hu.2]
  · show q _ ∈ _
    rw [hend]; exact hl
  · rw [← H.occ S hS hSm]
    exact leb_shift (p := fun x => x ∈ pt '' S) (OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.2 hSm) hq3
  · rw [← H.bdry]
    exact leb_shift (p := fun x => x ∉ IGBlueprint.half) meas_half.compl hq3

/-- **The timed disk.** -/
theorem Lift.timed (hγ : γ ∈ Ioo 0 2) (H : Lift γ h c A B F g β) (h0 : β A = pole) (hl : β B ∈ frontier IGBlueprint.half)
    (hh : IsHalfArea (qArea γ g)) : ∃ q, IsTimedDisk γ h c A B q := by
  obtain ⟨F', g', β', H', a, b, d, e⟩ := H.median hγ h0 hl hh
  exact H'.disk a b d e

/-- The Cayley map of the frontier. -/
theorem norm_frontier {p : Sph} (hp : p ∈ frontier IGBlueprint.half) : ‖cayley p‖ = 1 := by
  have hc : p ∈ closure IGBlueprint.half := frontier_subset_closure hp
  refine le_antisymm (N5_3Fin.norm_toRound hc) (not_lt.1 fun hlt => ?_)
  have h1 : N5_3Fin.ofRound (N5_3Fin.toRound p) ∈ IGBlueprint.half := N5_3Fin.ofRound_mem_half (mem_ball_zero_iff.2 hlt)
  rw [N5_3Fin.ofRound_toRound hc] at h1
  have ho : IsOpen IGBlueprint.half := OnePoint.isOpenMap_coe _ hWin.isOpen
  exact (ho.frontier_eq ▸ hp).2 h1

/-- **The curve of a timed disk is a curve of the closed disk**, if almost every time is the only visit of its point of the plane. -/
theorem diskCurve {q : TDisk} (H : IsTimedDisk γ h c A B q) (ho : ∀ᵐ t : ℝ, c.η ⁻¹' {c.η t} = {t}) : DiskCurve (B - A) 0 (B - A) q.curve := by
  have hz : 0 < B - A := sub_pos.2 H.lt
  have hc : ∀ u ∈ Icc 0 (B - A), q.2 u.toNNReal ∈ closure IGBlueprint.half := fun u hu =>
    H.onto ▸ mem_image_of_mem q.2 (show (u.toNNReal : ℝ) ≤ B - A by rw [Real.coe_toNNReal _ hu.1]; exact hu.2)
  have hcont : ContinuousOn q.curve (Icc 0 (B - A)) :=
    N5_3Fin.continuousOn_toRound.comp (q.2.continuous.comp continuous_real_toNNReal).continuousOn hc
  obtain ⟨G, -, -, hG⟩ := H.chart
  refine ⟨le_rfl, hz, le_rfl, hcont, ?_, fun t ht => ?_, fun t ht => ?_, ?_, ?_, ?_, ?_⟩
  · ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact mem_closedBall_zero_iff.2 (N5_3Fin.norm_toRound (hc u hu))
    · intro hw
      have h1 := N5_3Fin.ofRound_mem (mem_closedBall_zero_iff.1 hw)
      rw [← H.onto] at h1
      obtain ⟨u, hu, h2⟩ := h1
      refine ⟨u, ⟨u.2, hu⟩, ?_⟩
      show N5_3Fin.toRound (q.2 (u : ℝ).toNNReal) = w
      rw [Real.toNNReal_coe, h2, N5_3Fin.toRound_ofRound]
  · rw [show t = 0 from le_antisymm ht.2 ht.1]
  · rw [show t = B - A from le_antisymm ht.2 ht.1]
  · show ‖cayley (q.2 (0 : ℝ).toNNReal)‖ = 1
    rw [Real.toNNReal_zero, H.start]; simp [cayley, pole]
  · exact norm_frontier H.last
  · -- the only visit
    have h1 : ∀ᵐ t : ℝ, c.η ⁻¹' {c.η (A + t)} = {A + t} := (measurePreserving_add_left volume A).quasiMeasurePreserving.ae ho
    filter_upwards [h1] with t ht h2 s hs he
    have h3 : q.2 s.toNNReal = q.2 t.toNNReal := N5_3Fin.injOn_toRound (hc s hs) (hc t h2) he
    have h4 : ∀ u ∈ Icc 0 (B - A), G (q.2 u.toNNReal) = pt (c.η (A + u)) := fun u hu => by
      have e := Real.coe_toNNReal _ hu.1
      rw [hG _ (by rw [e]; exact hu.2), e]
    have h5 : c.η (A + s) = c.η (A + t) := OnePoint.coe_injective ((h4 s hs).symm.trans ((congrArg G h3).trans (h4 t h2)))
    have h6 : A + s ∈ c.η ⁻¹' {c.η (A + t)} := h5
    rw [ht] at h6
    exact add_left_cancel h6
  · -- the times in the open disk are dense
    have h1 : volume {u : ℝ | u ∈ Icc 0 (B - A) ∧ q.2 u.toNNReal ∉ IGBlueprint.half} = 0 := by
      have h2 := leb_shift (A := 0) (B := B - A) (β := fun u => q.2 u.toNNReal) (q := q.2) (p := fun x => x ∉ IGBlueprint.half) meas_half.compl
        fun u _ => by rw [sub_zero]
      rw [← h2, sub_zero]; exact H.bdry
    refine (closure_Ioo hz.ne).symm.subset.trans (closure_minimal (fun w hw => mem_closure_iff.2 fun V hV hwV => ?_) isClosed_closure)
    by_contra hne
    have h3 : V ∩ Ioo 0 (B - A) ⊆ {u : ℝ | u ∈ Icc 0 (B - A) ∧ q.2 u.toNNReal ∉ IGBlueprint.half} := fun u hu =>
      ⟨Ioo_subset_Icc_self hu.2, fun h4 => hne ⟨u, hu.1, Ioo_subset_Icc_self hu.2, mem_ball_zero_iff.1 (N5_3Fin.toRound_mem_ball h4)⟩⟩
    exact ((hV.inter isOpen_Ioo).measure_pos volume ⟨w, hwV, hw⟩).ne' (measure_mono_null h3 h1)

end MoT.S26B
