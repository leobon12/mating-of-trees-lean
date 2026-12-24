import MoT.S26DAD
import MoT.S26DAB

/-!
# 26.D, part F: the timed disk from one chart with its lifted curve

`Raw` collects what a component gives in any closed chart `ψ` with the root at `∞`: the lifted curve `κ` on the times `[a,b]`. The class is closed under
`z ↦ a z + t`; so the chart may be centred, and then `Raw` is a timed disk whose curve in the unit disk is a `DiskCurve`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26DA

open MoT.Sfc IGBlueprint.Lib
open MoT.Pf.S24_N10 (chart medIm medRe medianChart IsHalfArea IsBalanced)

/-- `ψ` is a closed chart of the interior of `η [a,b]`, not containing the mark `0`, and `κ` is the curve in this chart, from the root to the root. -/
structure Raw (γ : ℝ) (h : PlaneField) (η : Contour) (a b : ℝ) (ψ : SphereMap) (κ : ℝ → Sph) : Prop where
  lt : a < b
  ext : Extended ψ half (onSphere (win (η.interval a b)))
  cont : ContinuousOn κ (Icc a b)
  onto : κ '' Icc a b = closure half
  left : κ a = pole
  right : κ b = pole
  lift : ∀ u ∈ Icc a b, ψ (κ u) = pt (η.η u)
  occ : (volume.restrict (Icc a b)).map η.η = (planeArea γ h).restrict (pt ⁻¹' onSphere (win (η.interval a b)))
  off : pt 0 ∉ onSphere (win (η.interval a b))
  dense : Icc a b ⊆ closure {u ∈ Icc a b | κ u ∈ half}

variable {γ : ℝ} {h : PlaneField} {η : Contour} {a b : ℝ} {ψ : SphereMap} {κ : ℝ → Sph}

theorem pole_off (S : Window) : pole ∉ onSphere S := by
  rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w hw

theorem Raw.conf (R : Raw γ h η a b ψ κ) : Conf (localCoord ψ) hWin deletedPlane :=
  chart_conf R.ext (pole_off _) fun w hw => (S25FL3.mem_del w).2 fun h0 => R.off (h0 ▸ hw)

theorem Raw.val (R : Raw γ h η a b ψ κ) {z : ℂ} (hz : z ∈ points hWin) : pt (localCoord ψ z) = ψ (pt z) := by
  have hz' : z ∈ IGBlueprint.H := N4_1.points_hWin ▸ hz
  refine pt_val fun h0 => pole_off (win (η.interval a b)) ?_
  have h1 : ψ (pt z) ∈ onSphere (win (η.interval a b)) := R.ext.1.2.2.1.mapsTo ⟨z, hz', rfl⟩
  have h2 : ψ (pt z) = pole := h0
  rwa [h2] at h1

theorem Raw.half_iff (R : Raw γ h η a b ψ κ) {u : ℝ} (hu : u ∈ Icc a b) : κ u ∈ half ↔ pt (η.η u) ∈ onSphere (win (η.interval a b)) := by
  rw [← R.lift u hu]
  refine ⟨fun h => R.ext.1.2.2.1.mapsTo h, fun h => by_contra fun hn => ?_⟩
  exact N77_3Fin.Sup.ext_out R.ext (R.onto ▸ mem_image_of_mem κ hu) hn h

/-- The visits of a set of the chart, seen in the plane. -/
theorem Raw.mem_iff (R : Raw γ h η a b ψ κ) {B : Set ℂ} (hB : B ⊆ points hWin) {u : ℝ} (hu : u ∈ Icc a b) :
    κ u ∈ pt '' B ↔ η.η u ∈ localCoord ψ '' B := by
  constructor
  · rintro ⟨z, hz, e⟩
    refine ⟨z, hz, OnePoint.coe_injective ?_⟩
    show pt (localCoord ψ z) = pt (η.η u)
    rw [R.val (hB hz), e, R.lift u hu]
  · rintro ⟨z, hz, e⟩
    have hzh : pt z ∈ half := ⟨z, N4_1.points_hWin ▸ hB hz, rfl⟩
    have h1 : ψ (pt z) = pt (η.η u) := by rw [← R.val (hB hz), e]
    have h2 : κ u ∈ half := (R.half_iff hu).2 (h1 ▸ R.ext.1.2.2.1.mapsTo hzh)
    exact ⟨z, hz, R.ext.1.2.2.1.injOn hzh h2 (h1.trans (R.lift u hu).symm)⟩

theorem Raw.meas (R : Raw γ h η a b ψ κ) {B : Set ℂ} (hB : B ⊆ points hWin) (hBm : MeasurableSet B) :
    MeasurableSet (localCoord ψ '' B) :=
  hBm.image_of_continuousOn_injOn (R.conf.diff.continuousOn.mono hB) (R.conf.inj.mono hB)

/-- **The clock is the area of the chart.** -/
theorem Raw.area (R : Raw γ h η a b ψ κ) (hγ : γ ∈ Ioo 0 2) (hg : Sk03.AreaGood γ (restrictField deletedPlane h)) (hη : Continuous η.η) :
    Sk03.AreaGood γ (chg γ hWin (localCoord ψ) h) ∧ ∀ B ⊆ points hWin, MeasurableSet B →
      qArea γ (chg γ hWin (localCoord ψ) h) B = volume (Icc a b ∩ η.η ⁻¹' (localCoord ψ '' B)) := by
  obtain ⟨h1, h2⟩ := S03A4.area_chart hγ hg R.conf
  rw [S03S2.chg_rest γ R.conf le_top] at h1 h2
  refine ⟨h1, fun B hB hBm => ?_⟩
  have hm := R.meas hB hBm
  have hs : localCoord ψ '' B ⊆ pt ⁻¹' onSphere (win (η.interval a b)) := by
    rintro _ ⟨z, hz, rfl⟩
    show pt (localCoord ψ z) ∈ onSphere (win (η.interval a b))
    rw [R.val (hB hz)]; exact R.ext.1.2.2.1.mapsTo ⟨z, N4_1.points_hWin ▸ hB hz, rfl⟩
  have h3 := DFunLike.congr_fun R.occ (localCoord ψ '' B)
  rw [Measure.map_apply hη.measurable hm, Measure.restrict_apply (hη.measurable hm), Measure.restrict_apply hm,
    inter_eq_self_of_subset_left hs] at h3
  rw [h2 B hB hBm, inter_comm]
  exact h3.symm

theorem Raw.finite (R : Raw γ h η a b ψ κ) (hγ : γ ∈ Ioo 0 2) (hg : Sk03.AreaGood γ (restrictField deletedPlane h)) (hη : Continuous η.η) :
    qArea γ (chg γ hWin (localCoord ψ) h) univ < ⊤ := by
  have h0 := (Pf.S24_N11.qArea_props γ (chg γ hWin (localCoord ψ) h)).1
  rw [← union_compl_self (points hWin)]
  refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, by rw [h0]; exact ENNReal.zero_lt_top⟩)
  rw [(R.area hγ hg hη).2 _ subset_rfl hWin.isOpen.measurableSet]
  refine (measure_mono inter_subset_left).trans_lt ?_
  rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top

theorem Raw.null (R : Raw γ h η a b ψ κ) (hη : Continuous η.η) :
    volume (Icc a b ∩ η.η ⁻¹' (pt ⁻¹' onSphere (win (η.interval a b)))ᶜ) = 0 := by
  have hO : MeasurableSet (pt ⁻¹' onSphere (win (η.interval a b))) := (R.ext.1.2.1.1.preimage OnePoint.continuous_coe).measurableSet
  have h3 := DFunLike.congr_fun R.occ (pt ⁻¹' onSphere (win (η.interval a b)))ᶜ
  rw [Measure.map_apply hη.measurable hO.compl, Measure.restrict_apply (hη.measurable hO.compl), Measure.restrict_apply hO.compl,
    compl_inter_self, measure_empty] at h3
  rw [inter_comm]; exact h3

/-- Another affine chart. -/
theorem Raw.aff (R : Raw γ h η a b ψ κ) {r : ℝ} (t : ℝ) (hr : 0 < r) :
    Raw γ h η a b (ψ ∘ atInfinity (chart r⁻¹ (-t / r))) (atInfinity (chart r t) ∘ κ) := by
  have hh : IsRegion half := R.ext.1.1
  obtain ⟨g1, -⟩ := aff_ext (-t / r) (inv_pos.2 hr) hh
  obtain ⟨f1, -⟩ := aff_ext t hr hh
  have e : ∀ x, atInfinity (chart r⁻¹ (-t / r)) (atInfinity (chart r t) x) = x := fun x => by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => exact congrArg pt (chart_inv t hr z).2
  have hm : MapsTo κ (Icc a b) (closure half) := fun u hu => R.onto ▸ mem_image_of_mem κ hu
  refine ⟨R.lt, ?_, f1.2.comp R.cont hm, ?_, by rw [Function.comp, R.left]; rfl, by rw [Function.comp, R.right]; rfl, fun u hu => ?_, R.occ, R.off, ?_⟩
  · have h1 := ext_comp R.ext (pole_off _) g1 subset_rfl
    rwa [R.ext.1.2.2.1.image_eq] at h1
  · rw [image_comp, R.onto]; exact image_closure f1
  · show ψ (atInfinity _ (atInfinity _ (κ u))) = _
    rw [e, R.lift u hu]
  · exact R.dense.trans (closure_mono fun u hu => ⟨hu.1, f1.1.2.2.1.mapsTo hu.2⟩)

end MoT.S26DA
