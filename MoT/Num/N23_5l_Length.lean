import MoT.Num.N23_5l_Edge
import MoT.S11M2E

/-! # Lemma 23.5, local form: the length under additions, its uniqueness, and the case of the half-plane

Nothing random. A continuous addition `φ` on the window multiplies the length by `e^{γφ/2}` (`IsLengthIn.add`); the length is unique, because
countably many arcs cover the times which a side sees (`IsLengthIn.unique`); and for a field on the whole plane the common length of
`Sfc.IsCommonLength` is the length in the window `ℍ` (`IsLengthIn.of_plane`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Anc

namespace MoT.N23.Local

/-- At the times in `V` the point of the chord depends continuously on the time and lies in `V`. -/
theorem point_cont (A : Curve) {V : Window} : ContinuousOn (point A) (timesIn A V) ∧ MapsTo (point A) (timesIn A V) (points V) := by
  constructor
  · rintro t ⟨-, z, -, e⟩
    exact ((Piece.continuousAt_value_of (p := A.run t) (e ▸ OnePoint.coe_ne_infty z)).comp
      (IGBlueprint.Lib.N17_2Window.continuous_run A).continuousAt).continuousWithinAt
  · rintro t ⟨-, z, hz, e⟩
    show value (A.run t) ∈ points V
    rw [← e]; exact hz

/-- The density `e^{γφ/2}` of the new length, as a function of the time. -/
def dens (γ : ℝ) (A : Curve) (V : Window) (φ : ℂ → ℝ) : ℝ → ℝ≥0∞ :=
  (timesIn A V).piecewise (fun t => ENNReal.ofReal (Real.exp (γ / 2 * φ (point A t)))) 0

theorem meas_dens (γ : ℝ) (A : Curve) {V : Window} {φ : ℂ → ℝ} (hφ : ContinuousOn φ (points V)) : Measurable (dens γ A V φ) := by
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const (isOpen_timesIn A V).measurableSet
  exact ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (hφ.comp (point_cont A).1 (point_cont A).2)))

/-- A density on the image, read before the map. -/
theorem map_dens {E : Type} [MeasurableSpace E] {μ : Measure ℝ} {u : ℝ → E} (hu : AEMeasurable u μ) {Φ : E → ℝ≥0∞} (hΦ : Measurable Φ)
    {w : ℝ → ℝ≥0∞} (hw : ∀ᵐ x ∂μ, Φ (u x) = w x) : (μ.map u).withDensity Φ = (μ.withDensity w).map u := by
  refine Measure.ext fun s hs => ?_
  have hu' : AEMeasurable u (μ.withDensity w) := hu.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [withDensity_apply _ hs, Measure.map_apply_of_aemeasurable hu' hs, Measure.restrict_map_of_aemeasurable hu hs,
    lintegral_map' hΦ.aemeasurable hu.restrict, withDensity_apply₀ _ (hu.nullMeasurableSet_preimage hs)]
  exact lintegral_congr_ae (ae_restrict_of_ae hw)

/-- **The length after a continuous addition** on the window. -/
theorem IsLengthIn.add {γ : ℝ} {A : Curve} (hA : OpenChord A) {V : Window} {k : Fld V} {ν : Measure ℝ} {φ : ℂ → ℝ}
    (hφ : ContinuousOn φ (points V)) (H : IsLengthIn γ k A ν) :
    IsLengthIn γ (k + regular V φ) A (ν.withDensity (dens γ A V φ)) := by
  refine ⟨withDensity_absolutelyContinuous _ _ H.supp, fun i => withDensity_absolutelyContinuous _ _ (H.seen i),
    fun i F J u hF hJ => ?_⟩
  obtain ⟨h1, h2⟩ := H.chart i F J u hF hJ
  have hfl := (chartWin_flat hA hF hJ).1
  have h3 := edge_add hfl (chartWin_cont hA hF hJ hφ) h1
  have hf : chg γ (chartWin F V) (localCoord F) (k + regular V φ) =
      chg γ (chartWin F V) (localCoord F) k + regular (chartWin F V) fun z => φ (localCoord F z) :=
    S03S2.chg_add γ (chartWin_conf hA hF V) k hφ
  rw [hf]
  have h4 := edge_unique hfl h3
  have hJm := hF.isOpen.measurableSet
  refine ⟨h4 ▸ h3, ?_⟩
  rw [h4, restrict_withDensity hF.isOpen_image.measurableSet, h2, restrict_withDensity hJm]
  refine map_dens (hF.cont.aemeasurable hJm) (meas_dens γ A hφ) ?_
  filter_upwards [ae_restrict_mem hJm] with x hx
  rw [dens, piecewise_eq_of_mem _ _ _ (hJ (mem_image_of_mem u hx))]
  show ENNReal.ofReal (Real.exp (γ / 2 * φ (value (A.run (u x))))) = _
  rw [← hF.value x hx]; rfl

/-- Inside an open set of times each point of an arc has an interval which is an arc again. -/
theorem small_arc {A : Curve} {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ} (hF : Sfc.ShoreChart A i F J u) {T : Set ℝ}
    (hT : IsOpen T) {x : ℝ} (hx : x ∈ J) (hxT : u x ∈ T) :
    ∃ I : Set ℝ, x ∈ I ∧ I ⊆ J ∧ u '' I ⊆ T ∧ Sfc.ShoreChart A i F I u := by
  have ho : IsOpen (J ∩ u ⁻¹' T) := hF.cont.isOpen_inter_preimage hF.isOpen hT
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ho x ⟨hx, hxT⟩
  refine ⟨Metric.ball x r, Metric.mem_ball_self hr, fun y hy => (hb hy).1, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩; exact (hb hy).2
  · refine hF.restrict Metric.isOpen_ball ?_ fun y hy => (hb hy).1
    rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo

/-- **There is only one length** of the chord in a window. -/
theorem IsLengthIn.unique {γ : ℝ} {A : Curve} {V : Window} {k : Fld V} {ν ν' : Measure ℝ}
    (H : IsLengthIn γ k A ν) (H' : IsLengthIn γ k A ν') : ν = ν' := by
  let S := {p : SphereMap × Set ℝ × (ℝ → ℝ) // Sfc.ShoreChart A .left p.1 p.2.1 p.2.2 ∧ p.2.2 '' p.2.1 ⊆ timesIn A V}
  let O : S → Set ℝ := fun p => p.1.2.2 '' p.1.2.1
  have ho : ∀ p : S, IsOpen (O p) := fun p => p.2.1.isOpen_image
  obtain ⟨T, hT, hTe⟩ := TopologicalSpace.isOpen_iUnion_countable O ho
  have hcov : timesIn A V ∩ Sfc.seen A .left ⊆ ⋃ p ∈ T, O p := by
    rw [hTe]
    rintro t ⟨ht, F, J, u, hF, x, hx, rfl⟩
    obtain ⟨I, hxI, -, hI, hFI⟩ := small_arc hF (isOpen_timesIn A V) hx ht
    exact mem_iUnion.2 ⟨⟨(F, I, u), hFI, hI⟩, x, hxI, rfl⟩
  have h0 : ∀ {μ : Measure ℝ}, IsLengthIn γ k A μ → μ (⋃ p ∈ T, O p)ᶜ = 0 := fun {μ} h => by
    refine measure_mono_null (compl_subset_compl.2 hcov) ?_
    rw [compl_inter]
    exact measure_union_null h.supp (h.seen .left)
  have hm : MeasurableSet (⋃ p ∈ T, O p) := .biUnion hT fun p _ => (ho p).measurableSet
  have h1 : ν.restrict (⋃ p ∈ T, O p) = ν'.restrict (⋃ p ∈ T, O p) := by
    rw [Measure.restrict_biUnion_congr hT]
    exact fun p _ => (H.chart _ _ _ _ p.2.1 p.2.2).2.trans (H'.chart _ _ _ _ p.2.1 p.2.2).2.symm
  rw [← Measure.restrict_add_restrict_compl (μ := ν) hm, ← Measure.restrict_add_restrict_compl (μ := ν') hm, h1,
    Measure.restrict_eq_zero.2 (h0 H), Measure.restrict_eq_zero.2 (h0 H')]

/-- The common length of the chord for a field on the plane is the length in the window `ℍ`, if the limits exist in all shore charts. -/
theorem IsLengthIn.of_plane {γ : ℝ} {A : Curve} (hA : OpenChord A) {g : PlaneField} {ν : Measure ℝ}
    (hν : Sfc.IsCommonLength γ g A ν)
    (hR : ∀ i F J u, Sfc.ShoreChart A i F J u → EdgeRule γ hWin J (chg γ hWin (localCoord F) g)) :
    IsLengthIn γ (restrictField hWin g) A ν := by
  have ht : timesIn A hWin = Ioo 0 1 := subset_antisymm (fun t h => h.1) fun t h => ⟨h, hA.inside ⟨t, h, rfl⟩⟩
  refine ⟨?_, fun i => (hν i).1, fun i F J u hF hJ => ?_⟩
  · rw [ht]; exact measure_mono_null (compl_subset_compl.2 (Sfc.seen_subset A .left)) (hν .left).1
  have h0 := (hR i F J u hF (fun _ => 0) continuousOn_const hWin id J id (S11M2.chart_id hF.isOpen)).1
  rw [IGBlueprint.Lib.N25_2.regular_zero, add_zero, chg_id] at h0
  have hfl := (chartWin_flat hA hF hJ).1
  have h1 := edge_down (chartWin_le F hWin) hfl subset_rfl h0
  rw [S03S2.rest_chg γ (Piece.shore_conf hA hF) (chartWin_le F hWin), ← S03S2.chg_rest γ (chartWin_conf hA hF hWin) le_top] at h1
  have h2 := edge_unique hfl h1
  refine ⟨h2 ▸ h1, ?_⟩
  rw [h2, Measure.restrict_restrict hF.isOpen.measurableSet, inter_self, (hν i).2 F J u hF, edgeLen_half]

end MoT.N23.Local
