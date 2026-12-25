import MoT.Num.N23_5l_Def
import MoT.Num.N23_5_lenD
import MoT.Pf.S18_N4wb

/-! # Lemma 23.5, local form: the length in a window

Nothing random. The length on an edge is unique (`edge_unique`), changes by a density under a continuous addition (`edge_add`) and passes to
smaller windows (`edge_down`). The window `chartWin F V` in a shore chart `F` has the arc on its boundary (`chartWin_flat`). The result: the
length of the chord in `V`, restricted to the times in `W`, is the length in the smaller window `W` (`IsLengthIn.restrict`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Anc

namespace MoT.N23.Local

/-- The length on the edge is the limit, if there is one. -/
theorem edge_unique {γ : ℝ} {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) {k : Fld U} {κ : Measure ℝ}
    (H : QuantumZipper.IsVagueLimitOnR J (edgeSeq γ k) κ) : edgeLen γ J k = κ :=
  (S03A2.edgeLen_spec H).unique hJ.1 H

/-- The length on the edge after a continuous addition to the field. -/
theorem edge_add {γ : ℝ} {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) {k : Fld U} {κ : Measure ℝ} {u : ℂ → ℝ}
    (hu : ContinuousOn u (points U ∪ onLine J)) (H : QuantumZipper.IsVagueLimitOnR J (edgeSeq γ k) κ) :
    QuantumZipper.IsVagueLimitOnR J (edgeSeq γ (k + regular U u))
      (κ.withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x))) :=
  S03A2.Rep.weyl (S03A2.edgeS_fits γ hJ) hu (S03A2.edge_rep γ k J) (S03A2.edge_rep γ _ J) H

/-- The length on a smaller edge, of the field on a smaller window. -/
theorem edge_down {γ : ℝ} {U V : Window} {I J : Set ℝ} (hVU : V ≤ U) (hI : FlatEdge V I) (hIJ : I ⊆ J) {k : Fld U} {κ : Measure ℝ}
    (H : QuantumZipper.IsVagueLimitOnR J (edgeSeq γ k) κ) :
    QuantumZipper.IsVagueLimitOnR I (edgeSeq γ (restrictField V k)) (κ.restrict I) :=
  (S03A2.Vg.restrict H hI.1 hIJ).congr (S03A2.Rep.window hVU (S03A2.edgeS_fits γ hI) hIJ (S03A2.edge_rep γ k J) (S03A2.edge_rep γ _ I))

theorem chartWin_le (F : SphereMap) (V : Window) : chartWin F V ≤ hWin := fun _ hz => (interior_subset hz).1

theorem chartWin_mono (F : SphereMap) {W V : Window} (h : W ≤ V) : chartWin F W ≤ chartWin F V :=
  interior_mono (inter_subset_inter_right _ (preimage_mono h))

theorem chartWin_conf {A : Curve} (hA : OpenChord A) {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ}
    (hF : Sfc.ShoreChart A i F J u) (V : Window) : MoT.Conf (localCoord F) (chartWin F V) V := by
  have h := S03S2.conf_mono (Piece.shore_conf hA hF) (chartWin_le F V)
  exact ⟨h.diff, h.inj, fun z hz => (interior_subset hz).2⟩

theorem openChord_times {A : Curve} (hA : OpenChord A) : A.times pole = {1} := by
  refine eq_singleton_iff_unique_mem.2 ⟨⟨⟨zero_le_one, le_rfl⟩, hA.finish⟩, fun t ht => ?_⟩
  exact hA.simple ht.1 ⟨zero_le_one, le_rfl⟩ (ht.2.trans hA.finish.symm)

/-- The window in the chart contains a half-disk at each point of an arc whose times are in `V`. -/
theorem chartWin_flat {A : Curve} (hA : OpenChord A) {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ}
    (hF : Sfc.ShoreChart A i F J u) {V : Window} (hV : u '' J ⊆ timesIn A V) :
    FlatEdge (chartWin F V) J ∧ MapsTo (localCoord F) (points (chartWin F V) ∪ onLine J) (points V) := by
  have hc := Pf.S18_N4wa.chart_cont hA.finish (openChord_times hA) hF
  have hval : ∀ x ∈ J, localCoord F (x : ℂ) ∈ points V := fun x hx => by
    obtain ⟨-, z, hz, e⟩ := hV (mem_image_of_mem u hx)
    have : localCoord F (x : ℂ) = z := by
      show value (F (realPt x)) = z
      rw [hF.value x hx, ← e]; rfl
    rwa [this]
  refine ⟨⟨hF.isOpen, fun x hx => ?_⟩, ?_⟩
  · have h1 := hc x (Or.inr ⟨x, hx, rfl⟩) (V.isOpen.mem_nhds (hval x hx))
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨r, hr, ?_⟩
    ext z
    constructor
    · exact fun hz => ⟨hz.2, (interior_subset hz.1).1⟩
    · intro hz
      refine ⟨?_, hz.1⟩
      have ho : IsOpen (Metric.ball (x : ℂ) r ∩ points hWin) := Metric.isOpen_ball.inter hWin.isOpen
      exact interior_maximal (s := IGBlueprint.H ∩ localCoord F ⁻¹' points V) (fun w hw => ⟨hw.2, hb ⟨hw.1, Or.inl hw.2⟩⟩) ho hz
  · rintro z (hz | ⟨x, hx, rfl⟩)
    · exact (interior_subset hz).2
    · exact hval x hx

theorem chartWin_cont {A : Curve} (hA : OpenChord A) {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ}
    (hF : Sfc.ShoreChart A i F J u) {V : Window} (hV : u '' J ⊆ timesIn A V) {φ : ℂ → ℝ} (hφ : ContinuousOn φ (points V)) :
    ContinuousOn (fun z => φ (localCoord F z)) (points (chartWin F V) ∪ onLine J) :=
  hφ.comp ((Pf.S18_N4wa.chart_cont hA.finish (openChord_times hA) hF).mono (union_subset_union_left _ (chartWin_le F V)))
    (chartWin_flat hA hF hV).2

/-- The field in the chart, on a smaller window. -/
theorem chart_field {γ : ℝ} {A : Curve} (hA : OpenChord A) {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ}
    (hF : Sfc.ShoreChart A i F J u) {W V : Window} (hW : W ≤ V) (k : Fld V) :
    chg γ (chartWin F W) (localCoord F) (restrictField W k) =
      restrictField (chartWin F W) (chg γ (chartWin F V) (localCoord F) k) := by
  rw [S03S2.chg_rest γ (chartWin_conf hA hF W) hW, S03S2.rest_chg γ (chartWin_conf hA hF V) (chartWin_mono F hW)]

theorem isOpen_timesIn (A : Curve) (V : Window) : IsOpen (timesIn A V) := by
  have h : IsOpen (A.run ⁻¹' onSphere V) :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ V.isOpen).preimage (IGBlueprint.Lib.N17_2Window.continuous_run A)
  exact isOpen_Ioo.inter h

/-- **The length passes to smaller windows.** -/
theorem IsLengthIn.restrict {γ : ℝ} {A : Curve} (hA : OpenChord A) {W V : Window} (hW : W ≤ V) {k : Fld V} {ν : Measure ℝ}
    (H : IsLengthIn γ k A ν) : IsLengthIn γ (restrictField W k) A (ν.restrict (timesIn A W)) := by
  have hm := (isOpen_timesIn A W).measurableSet
  refine ⟨by rw [Measure.restrict_apply hm.compl, compl_inter_self, measure_empty],
    fun i => le_antisymm ((Measure.restrict_apply_le _ _).trans (H.seen i).le) zero_le, fun i F J u hF hJ => ?_⟩
  have hJV : u '' J ⊆ timesIn A V := hJ.trans fun t ht => ⟨ht.1, image_mono hW ht.2⟩
  obtain ⟨h1, h2⟩ := H.chart i F J u hF hJV
  have h3 := edge_down (chartWin_mono F hW) (chartWin_flat hA hF hJ).1 subset_rfl h1
  rw [← chart_field hA hF hW k] at h3
  have h4 := edge_unique (chartWin_flat hA hF hJ).1 h3
  refine ⟨h4 ▸ h3, ?_⟩
  rw [Measure.restrict_restrict_of_subset hJ, h2, h4, Measure.restrict_restrict hF.isOpen.measurableSet, inter_self]

end MoT.N23.Local
