import MoT.S24N1CA
import MoT.S09D2I
import MoT.S03A6B

/-!
# 24.N1b1, part B: the area of a block is the length of its time interval

The plane area is the image of the time and the cut is null; `S03A4.area_chart` carries the area of the component to the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Lev MoT.Sfc
open scoped NNReal ENNReal

namespace MoT.S24N1C

variable {γ : ℝ}

/-- The area of a block in its chart is the area of the component in the plane. -/
theorem block_area (hγ : γ ∈ Ioo 0 2) {h : PlaneField} (H : Sk03.AreaGood γ (restrictField deletedPlane h)) {A : Curve} {V : Region}
    {p : Dec hWin 1} (hb : IsBlock γ h A V p) (hV : pole ∉ V) (h0 : pt 0 ∉ V) : qArea γ p.1 univ = planeArea γ h (pt ⁻¹' V) := by
  obtain ⟨f, x, y, hf, h1, -⟩ := hb
  obtain ⟨-, d1, d2⟩ := S13C0.chart_fin hf hV
  have hH : points hWin = IGBlueprint.H := Lib.N4_1.points_hWin
  have hc : Conf (localCoord f) hWin deletedPlane := by
    refine ⟨by rw [hH]; exact d1, by rw [hH]; exact d2.injOn, fun z hz => ?_⟩
    rw [hH] at hz
    have h2 : localCoord f z ≠ 0 := fun e => h0 (by have := d2.mapsTo hz; rwa [mem_preimage, e] at this)
    show localCoord f z ∈ interior _
    rw [isOpen_compl_singleton.interior_eq]
    exact h2
  rw [h1, S09D2.area_half hγ H hc MeasurableSet.univ, univ_inter, hH, d2.image_eq]

/-- **The area of a block is the length of its interval.** -/
theorem area_block (hγ : γ ∈ Ioo 0 2) {h : PlaneField} {η : Contour} {F : Set ℝ≥0} (G : Frame η F) (root : η.η 0 = 0)
    (area : planeArea γ h = volume.map η.η) (good : Sk03.AreaGood γ (restrictField deletedPlane h)) {V : Region}
    (hV : IsComp (Half η) V) {p : Dec hWin 1} (hb : IsBlock γ h (outward η 0 .right) V p) :
    qArea γ p.1 univ = ((sSup (Tm η V) - sInf (Tm η V) : ℝ≥0) : ℝ≥0∞) := by
  have h0 : pt 0 ∉ V := root ▸ G.zero_not_mem hV
  have hm : MeasurableSet (pt ⁻¹' V : Set ℂ) := ((comp_open hV).preimage OnePoint.continuous_coe).measurableSet
  rw [block_area hγ good hb (pole_not_mem hV) h0, area, Measure.map_apply G.proper.1.measurable hm]
  exact G.vol_mem hV

/-- The cone field is good for the area off the mark `0`. -/
theorem good_cone (hγ : γ ∈ Ioo 0 2) (w : ℝ) : ∀ᵐ h ∂coneField γ w, Sk03.AreaGood γ (restrictField deletedPlane h) := by
  have hc : Anc.LocGFF deletedPlane ((coneField γ w).map (restrictField deletedPlane)) := by
    have h := (S03S2.marked_cone γ w).1
    rwa [S03A6B.off_eq] at h
  refine ae_of_ae_map (Lib.N2_3R.measurable_restrictField (le_top : deletedPlane ≤ ⊤)).aemeasurable ?_
  filter_upwards [S03A2.area_class hγ _ _ hc, S03A2M.class_test.1 _ _ hc] with h h1 h2
  exact ⟨h1.self.lim, h1.self.bands, h2⟩

end MoT.S24N1C
