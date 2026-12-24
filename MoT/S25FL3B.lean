import MoT.Sk25Def
import MoT.S25FL4A
import MoT.Pf.S17_N1a

/-!
# 25.Fl3, part B: the filling interval lasts the area

If the area is the occupation measure of the curve and the boundary of the component has no area, then the times at which the curve is in the
component are the filling interval, up to a null set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S25FL3

open MoT.Sfc MoT.Sec25Comp MoT.Sk25

theorem comp_closed {X : Type} [TopologicalSpace X] [LocallyConnectedSpace X] {O A : Set X} (hO : IsOpen O) (hA : IsComp O A) {y : X}
    (hy : y ∈ closure A) (hyO : y ∈ O) : y ∈ A := by
  obtain ⟨z, hz, rfl⟩ := hA
  obtain ⟨w, hwy, hwA⟩ := mem_closure_iff_nhds.1 hy _ (hO.connectedComponentIn.mem_nhds (mem_connectedComponentIn hyO))
  rw [connectedComponentIn_eq hwA, ← connectedComponentIn_eq hwy]
  exact mem_connectedComponentIn hyO

/-- The chord stays where the filling is. -/
theorem trace_sub {A Γ : Curve} {T : ℝ → ℝ} (hT : A.collapse half pole Γ T) : Γ.trace ⊆ A.trace := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, hs, hsx, -, hf⟩ := S25FL4.first_time hT.1 hx
  exact ⟨s, hs, by rw [(hT.2.2.2 s hs).2.1 hf, hsx]⟩

theorem trace_readIn {p : Dec hWin 1} (hp : (p.2 0).trace = closure half) : (readIn p).trace ⊆ closure half := by
  unfold readIn turnEnds
  rw [Lib.N30_2Trace.trace_map _ Lib.N17_2Rev.continuous_exchange, Lib.N14_1.trace_rev_eq, hp]
  rintro _ ⟨y, hy, rfl⟩
  exact Lib.N16_1Fin.mob_exchange.closed hy

variable {c : Contour} {a : ℝ} {D : Region}

theorem isOpen_openHalf (c : Contour) (a : ℝ) : IsOpen (openHalf c a) := OnePoint.isOpenMap_coe _ isOpen_interior

/-- The times at which the curve is in an open bead are in its closed traversal interval. -/
theorem time_mem (hD : IsComp (openHalf c a) D) {t : ℝ} (ht : pt (c.η t) ∈ D) :
    t - a ∈ SkB.beadTimes c a .right D := by
  have h1 : D ⊆ openHalf c a := by obtain ⟨z, -, rfl⟩ := hD; exact connectedComponentIn_subset _ _
  refine subset_closure ?_
  show pt (c.η (a + Side.sign .right * (t - a))) ∈ D
  rw [show a + Side.sign .right * (t - a) = t by simp [Side.sign]]
  exact ht

/-- The boundary of the closed bead lies on the cut. -/
theorem bdry_cut (hc : ContourFacts c) (hD : IsComp (openHalf c a) D) {F : SphereMap} (hF : Extended F half D) {y : Sph}
    (hy : y ∈ closure half) (hy' : y ∉ half) {w : ℂ} (hw : pt w = F y) : w ∈ Sfc.cut c a := by
  have h1 : D ⊆ openHalf c a := by obtain ⟨z, -, rfl⟩ := hD; exact connectedComponentIn_subset _ _
  have h2 : F y ∈ closure D := by
    have h := ((hF.2 y hy).mono subset_closure).mem_closure_image hy
    rwa [hF.1.2.2.1.image_eq] at h
  have h3 : pt w ∉ D := hw ▸ Lib.N77_3Fin.Sup.ext_out hF hy hy'
  have h4 : pt w ∉ openHalf c a := fun h => h3 (comp_closed (isOpen_openHalf c a) hD (hw ▸ h2) h)
  have h5 : w ∈ closure (pt ⁻¹' D) := OnePoint.isOpenMap_coe.preimage_closure_subset_closure_preimage (show pt w ∈ closure D from hw ▸ h2)
  have h6 : pt ⁻¹' D ⊆ interior (future c a) := fun z hz => by
    obtain ⟨z', hz', e⟩ := h1 hz
    exact (OnePoint.coe_injective e : z' = z) ▸ hz'
  rw [hc.cut_future a]
  exact ⟨closure_mono (h6.trans interior_subset) h5, fun h => h4 ⟨w, h, rfl⟩⟩

/-- **The occupation formula on one component.** -/
theorem occupation {μ : Measure ℂ} (hη : Continuous c.η) (hμ : μ = volume.map c.η) {F : SphereMap} (hF : Extended F half D) (hD : pole ∉ D)
    {β : ℝ → Sph} {I : Set ℝ} (hI : IsClosed I) (hin : ∀ u, β u ∈ closure half) (hlift : ∀ u ∈ I, F (β u) = pt (c.η (a + u)))
    (htime : ∀ t, pt (c.η t) ∈ D → t - a ∈ I) {V : Region} (hV : V ⊆ half) (hVo : IsOpen V) (hB : IsBlock β V) (hVI : β ⁻¹' V ⊆ I)
    (hnull : μ (pt ⁻¹' (F '' (closure V \ V))) = 0) :
    μ (pt ⁻¹' (F '' V)) = ENNReal.ofReal (fillEnd β V - fillStart β V) ∧
      (volume.restrict (Icc (fillStart β V) (fillEnd β V))).map (fun u => c.η (a + u)) = μ.restrict (pt ⁻¹' (F '' V)) := by
  set J := Icc (fillStart β V) (fillEnd β V) with hJ
  set O : Set ℂ := pt ⁻¹' (F '' V) with hO
  have hOo : IsOpen O := (S25FL4.plane_open hF hD hV hVo).2.preimage OnePoint.continuous_coe
  have hg : Measurable fun u => c.η (a + u) := (hη.comp (by fun_prop)).measurable
  have hμ' : μ = volume.map fun u => c.η (a + u) := by
    have h := (measurePreserving_add_left (volume : Measure ℝ) a).map_eq
    rw [hμ, ← h, Measure.map_map hη.measurable (measurable_const_add a), h]; rfl
  have hJI : J ⊆ I := by rw [hJ, ← hB.dense]; exact closure_minimal hVI hI
  -- the curve is in the image of `V` only in the filling interval
  have h1 : (fun u => c.η (a + u)) ⁻¹' O ⊆ J := by
    intro u hu
    have hu' : pt (c.η (a + u)) ∈ F '' V := hu
    have huI : u ∈ I := by
      have h := htime (a + u) ((image_mono hV).trans hF.1.2.2.1.image_eq.subset hu')
      rwa [add_sub_cancel_left] at h
    rw [← hlift u huI] at hu'
    have h2 : β u ∈ V := S25FL4.plane_visits hF hV (hin u) hu'
    rw [hJ, ← hB.dense]; exact subset_closure h2
  -- and at almost all of its times
  have h2 : volume (J \ (fun u => c.η (a + u)) ⁻¹' O) = 0 := by
    have h3 : volume ((fun u => c.η (a + u)) ⁻¹' (pt ⁻¹' (F '' (closure V \ V)))) = 0 :=
      Measure.preimage_null_of_map_null hg.aemeasurable (hμ' ▸ hnull)
    refine measure_mono_null (fun u hu => ?_) h3
    have h4 : β u ∈ closure V := hB.image ▸ mem_image_of_mem β hu.1
    refine ⟨β u, ⟨h4, fun h => hu.2 ⟨β u, h, hlift u (hJI hu.1)⟩⟩, hlift u (hJI hu.1)⟩
  have h3 : ((fun u => c.η (a + u)) ⁻¹' O : Set ℝ) =ᵐ[volume] J :=
    (LE.le.eventuallySubset h1).antisymm (ae_le_set.2 h2)
  have h4 : (volume.restrict J).map (fun u => c.η (a + u)) = μ.restrict O := by
    rw [hμ', Measure.restrict_map hg hOo.measurableSet, Measure.restrict_congr_set h3]
  refine ⟨?_, h4⟩
  rw [hμ', Measure.map_apply hg hOo.measurableSet, measure_congr h3, hJ, Real.volume_Icc]

end MoT.S25FL3
