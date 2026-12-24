import MoT.SfcCone
import MoT.Pf.S23_I1ra
import MoT.Pf.S17_N17_3b

/-! # 19.N19.5, the area of a block is the area of its bead

The first clause of the reading of a block. The cone field has the rule of the area on the whole plane
(`cone_rule`): one event carries every conformal chart, so also the charts of the blocks. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N5ra

open MoT MoT.Sfc MoT.Anc

/-- The chart of a chordal chart is conformal from the upper half-plane into the plane, and its image is the block in the
plane. -/
theorem chart_conf {f : SphereMap} {V : Region} {x y : Sph} (hf : ChordChart f V x y) (hV : pole ∉ V) :
    Conf (localCoord f) hWin ⊤ ∧ localCoord f '' points hWin = pt ⁻¹' V := by
  obtain ⟨⟨⟨-, -, hbij, -, hdiff⟩, -⟩, -, -⟩ := hf
  have hH : ∀ z ∈ points hWin, pt z ∈ half := fun z hz =>
    mem_image_of_mem _ (show z ∈ H from hz)
  have hpt : ∀ z ∈ points hWin, f (pt z) = pt (localCoord f z) := by
    intro z hz
    have h1 : f (pt z) ∈ V := hbij.mapsTo (hH z hz)
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (fun e => hV (by rw [show pole = f (pt z) from e.symm]; exact h1))
    change f (pt z) = pt (value (f (pt z)))
    rw [← hw]; rfl
  refine ⟨⟨fun z hz => ?_, fun a ha b hb e => ?_, fun _ _ => trivial⟩, ?_⟩
  · refine (hdiff z (hH z hz) fun e => hV ?_).differentiableWithinAt
    rw [← e]; exact hbij.mapsTo (hH z hz)
  · have h1 : f (pt a) = f (pt b) := by rw [hpt a ha, hpt b hb, e]
    exact OnePoint.coe_injective (hbij.injOn (hH a ha) (hH b hb) h1)
  · have hP : points hWin = H := rfl
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_preimage, ← hpt z hz]
      exact hbij.mapsTo (hH z hz)
    · intro hw
      obtain ⟨u, ⟨z, hz, rfl⟩, hu⟩ := hbij.surjOn hw
      have hz' : z ∈ points hWin := by rw [hP]; exact hz
      exact ⟨z, hz', OnePoint.coe_injective ((hpt z hz').symm.trans hu)⟩

/-- The area on the plane without the origin is the area on the plane. -/
theorem planeArea_eq_of_rule {γ : ℝ} {h : PlaneField} (hr : AreaReadings γ h) (B : Set ℂ) (hB : MeasurableSet B) :
    planeArea γ h B = qArea γ h B := by
  have hid : chg γ deletedPlane id h = restrictField deletedPlane h := by
    unfold chg
    rw [Lib.N21_2Fin.pullAdd_congr_window (b := fun _ => 0) h (fun _ _ => rfl)
      (fun z _ => by simp [corr, deriv_id]), Lib.N21_2.pullAdd_id_restrict le_top]
  have hD : points deletedPlane = ({0} : Set ℂ)ᶜ := (isOpen_compl_singleton).interior_eq
  have hc : Conf id deletedPlane ⊤ := ⟨differentiableOn_id, injOn_id _, fun _ _ => trivial⟩
  have h0 : qArea γ h {0} = 0 := hr.diffuse.1 0
  have h0' : planeArea γ h {0} = 0 := by
    have := MoT.Pf.S17_N17_3b.qArea_compl γ (restrictField deletedPlane h)
    rwa [hD, compl_compl] at this
  have key := hr.chart deletedPlane id hc (B ∩ points deletedPlane) inter_subset_right
    (hB.inter deletedPlane.isOpen.measurableSet)
  rw [hid, image_id] at key
  have e : B ∩ points deletedPlane = B \ {0} := by rw [hD]; rfl
  rw [e] at key
  rw [← measure_sdiff_null h0, ← measure_sdiff_null h0']
  exact key

/-- **The area of a block is the area of its bead**, on every field which has the rule of the area. -/
theorem block_area {γ : ℝ} {h : PlaneField} (hr : AreaRule γ ⊤ h) {A : Curve} {V : Region} {p : Dec hWin 1}
    (hV : pole ∉ V) (hb : IsBlock γ h A V p) : planeArea γ h (pt ⁻¹' V) = qArea γ p.1 univ := by
  obtain ⟨f, x, y, hf, hp, -⟩ := hb
  obtain ⟨hc, himg⟩ := chart_conf hf hV
  have hR := hr.readings
  have hVo : IsOpen (pt ⁻¹' V) := hf.1.1.2.1.1.preimage OnePoint.continuous_coe
  have key := hR.chart hWin (localCoord f) hc (points hWin) Subset.rfl hWin.isOpen.measurableSet
  rw [himg, ← hp] at key
  have h1 : qArea γ p.1 (points hWin) = qArea γ p.1 univ := by
    have := measure_inter_conull (s := univ) (MoT.Pf.S17_N17_3b.qArea_compl γ p.1)
    rwa [univ_inter] at this
  rw [← h1, key]
  exact planeArea_eq_of_rule hR _ hVo.measurableSet

/-- A component of the image of a window does not contain the point at infinity. -/
theorem pole_notMem {U : Window} {V : Region} (hV : IsComp (onSphere U) V) : pole ∉ V := by
  obtain ⟨z, -, rfl⟩ := hV
  intro hp
  obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ hp
  exact OnePoint.coe_ne_infty w hw

/-- The first clause of the reading of a block. -/
theorem areas (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) (e : Side) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ V p, IsComp (onSphere (win (halfImage η a e))) V → IsBlock γ (h x) (outward η a e) V p →
        planeArea γ (h x) (pt ⁻¹' V) = qArea γ p.1 univ := by
  have := hC.prob
  have hr : ∀ᵐ x ∂P, AreaRule γ ⊤ (h x) := by
    have hc := MoT.Pf.S23_I1r.cone_rule hγ
    rw [← hC.field.2] at hc
    exact ae_of_ae_map hC.field.1 hc
  filter_upwards [hr] with x hx
  intro η V p hV hb
  exact block_area hx (pole_notMem hV) hb

end MoT.Pf.S19_N5ra
