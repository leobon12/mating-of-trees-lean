import MoT.S26DAF

/-!
# 26.D, part I: a component of the chord of a bead gives a `Raw`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26DA

open MoT.Sfc MoT.Sec25Comp MoT.Sk25 IGBlueprint.Lib

variable {γ : ℝ} {h : PlaneField} {η : Contour} {D : Region} {p : Dec hWin 1} {F : SphereMap} {o e : ℝ≥0} {β : ℝ → Sph} {V : Region} {χ : SphereMap}

/-- The root of the closed chart is the root of the block. -/
theorem root_eq (hs : (inChord p).singleBirths) (hV : V ∈ (inChord p).faces) (H : RootChart (inChord p) V χ) {s : Side} {φ : SphereMap} {u : HField}
    {K : ℝ} (hw : IsSwallowed K (inChord p) (readIn p) V s φ u) (hr : fillRoot β V = φ pole) : β (fillStart β V) = χ pole := by
  obtain ⟨t, h1, h2⟩ := H.root
  obtain ⟨t', h1', h2'⟩ := hw.born
  have e : t' = t := (hs.1 V hV).unique h1' h1
  subst e
  exact hr.trans (h2'.symm.trans h2)

/-- **A component with its lifted curve.** -/
theorem raw_of (hη : ContourFacts η) (h0 : η.η 0 = 0) (hb : BeadPath γ h η 0 D p F o e β) (hV : V ∈ (inChord p).faces)
    (hB : Sec25Comp.IsBlock β V) (H : RootChart (inChord p) V χ) (hroot : β (fillStart β V) = χ pole)
    (hvis : ∀ t, pt (η.η t) ∈ F '' V → t - 0 ∈ Ioo (fillStart β V) (fillEnd β V))
    (hfr : ∀ y ∈ frontier (F '' V), ∃ u, fillEnd β V ≤ u ∧ pt (η.η (0 + u)) = y)
    (hocc : (volume.restrict (Icc (fillStart β V) (fillEnd β V))).map (fun u => η.η (0 + u)) = (planeArea γ h).restrict (pt ⁻¹' (F '' V)))
    (hc : 0 ≤ fillStart β V) :
    Raw γ h η (fillStart β V) (fillEnd β V) (F ∘ χ) fun u => InverseOn χ (closure half) (β u) := by
  have hs : V ⊆ half := by obtain ⟨z, -, rfl⟩ := hV; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hD := S25J.pole_notMem hb
  have hO : IsOpen (F '' V) := (S25FL4.plane_open hb.chart.1 hD hs H.ext.1.2.1.1).2
  have hreg := region_eq hη hb hV hB hO hfr
  have hi := S25FL10.fill_inside hb hV hB.lt
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have him : χ '' closure half = closure V := image_closure H.ext
  have hmem : ∀ u ∈ Icc (fillStart β V) (fillEnd β V), β u ∈ χ '' closure half := fun u hu => by
    rw [him, ← hB.image]; exact mem_image_of_mem β hu
  have hinv : ∀ x ∈ closure half, InverseOn χ (closure half) (χ x) = x := fun x hx => by
    obtain ⟨h1, h2⟩ := N14_1.inverseOn_spec (mem_image_of_mem χ hx)
    exact H.inj h1 hx h2
  have hleft : InverseOn χ (closure half) (β (fillStart β V)) = pole := by rw [hroot]; exact hinv _ N1_1.pole_mem_closure_half
  refine ⟨hB.lt, ?_, ?_, ?_, hleft, ?_, fun u hu => ?_, ?_, ?_, ?_⟩
  · rw [hreg]; exact ext_comp hb.chart.1 hD H.ext hs
  · exact (N14_1.continuousOn_inverseOn hK H.ext.2 H.inj).comp hb.cont.continuousOn hmem
  · ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (N14_1.inverseOn_spec (hmem u hu)).1
    · intro hx
      obtain ⟨u, hu, e⟩ : χ x ∈ β '' Icc (fillStart β V) (fillEnd β V) := by
        rw [hB.image, ← him]; exact mem_image_of_mem χ hx
      exact ⟨u, hu, by show InverseOn χ (closure half) (β u) = x; rw [e, hinv x hx]⟩
  · show InverseOn χ (closure half) (β (fillEnd β V)) = pole
    rw [← hB.ends]; exact hleft
  · show F (χ (InverseOn χ (closure half) (β u))) = _
    rw [(N14_1.inverseOn_spec (hmem u hu)).2, hb.lift u ⟨hi.1.trans hu.1, hu.2.trans hi.2⟩, zero_add]
  · rw [hreg, ← hocc]; simp only [zero_add]
  · rw [hreg, ← h0]
    intro h1
    have h2 := (hvis 0 h1).1
    rw [sub_zero] at h2
    exact absurd h2 (not_lt.2 hc)
  · rw [← hB.dense]
    refine closure_mono fun u hu => ?_
    have hu' : u ∈ Icc (fillStart β V) (fillEnd β V) := by rw [← hB.dense]; exact subset_closure hu
    obtain ⟨h1, h2⟩ := N14_1.inverseOn_spec (hmem u hu')
    exact ⟨hB.dense.symm ▸ hu', by_contra fun hn => N77_3Fin.Sup.ext_out H.ext h1 hn (h2.symm ▸ hu)⟩

end MoT.S26DA
