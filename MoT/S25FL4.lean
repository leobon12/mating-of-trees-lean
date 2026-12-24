import MoT.S25FL4A
import MoT.S25BRC

/-!
# 25.Fl4, who visits a component

Everything here is deterministic (`beads_visits`, for one sample); "almost surely" comes only from
`S25BRC.n25_Fl2_beads`. The visits of the past and of the other beads are excluded by `BeadPath.times`:
the closed traversal interval is the closure of all visits of the bead, negative times included.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S25FL4

open MoT.Sfc MoT.Lev MoT.For MoT.Sec25Comp MoT.Sk25

variable {γ : ℝ}

/-- **25.Fl4 for one bead of one sample**, from the clauses of 25.Fl2 which are used: the chord is a collapse of the filling with one flat
for each component, and each component has one block. -/
theorem bead_visits {h : PlaneField} {c : Contour} {a : ℝ} {D : Region} {p : Dec hWin 1} {F : SphereMap} {o e : ℝ≥0} {β : ℝ → Sph}
    (H : BeadPath γ h c a D p F o e β)
    (hT : ∃ T, (readIn p).collapse half pole (inChord p) T ∧ ∀ V ∈ (inChord p).faces, ∃ t, (inChord p).born V t ∧
      ∀ s ∈ unitInterval, T s = t ↔ s ∈ Icc ((readIn p).firstIn V) ((readIn p).lastIn V))
    (hB : ∀ V ∈ (inChord p).faces, Sec25Comp.IsBlock β V) {V : Region} (hV : V ∈ (inChord p).faces) :
    (∀ u, β u ∈ V → u ∈ Ioo (fillStart β V) (fillEnd β V)) ∧
    β '' Icc (fillStart β V) (fillEnd β V) = closure V ∧
    (∀ y ∈ frontier V, ∃ u ∈ Icc (fillEnd β V) e, β u = y ∧ ∀ W ∈ (inChord p).faces, u ∉ Ioo (fillStart β W) (fillEnd β W)) ∧
    InjOn F V ∧ IsOpen (F '' V) ∧
    (∀ t, pt (c.η t) ∈ F '' V → t - a ∈ Ioo (fillStart β V) (fillEnd β V)) ∧
    ∀ y ∈ frontier (F '' V), ∃ u, fillEnd β V ≤ u ∧ pt (c.η (a + u)) = y := by
  obtain ⟨T, hT, hb⟩ := hT
  have ho : IsOpen V := N49_3Fin.face_open hV
  have hs : V ⊆ half := fun x hx => (N49_3Fin.face_sub hV hx).1
  have hF : Extended F half D := H.chart.1
  have hoe : (o : ℝ) < e := NNReal.coe_lt_coe.2 H.lt
  have hD : pole ∉ D := fun h' => by
    obtain ⟨z, -, e'⟩ : pole ∈ openHalf c a := by
      obtain ⟨z, -, e'⟩ := H.bead.comp
      exact connectedComponentIn_subset _ _ (e' ▸ h')
    exact OnePoint.coe_ne_infty z e'
  have ha : ∀ u, β u ∈ V → u ∈ Ioo (fillStart β V) (fillEnd β V) := fun u hu => mem_block H.cont ho (hB V hV) hu
  have hret : ∀ y ∈ frontier V, ∃ u ∈ Icc (fillEnd β V) (e : ℝ), β u = y ∧
      ∀ W ∈ (inChord p).faces, u ∉ Ioo (fillStart β W) (fillEnd β W) :=
    fun y hy => retained hoe H.cont H.before H.after H.fill hT hb hB hV hy
  obtain ⟨hi, hop⟩ := plane_open hF hD hs ho
  refine ⟨ha, (hB V hV).image, hret, hi, hop, fun t ht => ?_, fun y hy => ?_⟩
  · have h1 : t - a ∈ SkB.outPath c a .right ⁻¹' D := by
      have h2 : pt (c.η t) ∈ D := by
        obtain ⟨v, hv, e'⟩ := ht
        exact e' ▸ hF.1.2.2.1.mapsTo (hs hv)
      show pt (c.η (a + Side.right.sign * (t - a))) ∈ D
      rwa [show a + Side.right.sign * (t - a) = t by simp [Side.sign]]
    have h2 : t - a ∈ Icc (o : ℝ) e := H.times ▸ subset_closure h1
    refine ha _ (plane_visits hF hs (H.inside ▸ mem_range_self _) ?_)
    rwa [H.lift _ h2, add_sub_cancel]
  · obtain ⟨x, hx, rfl⟩ := plane_front hF hs ho hop hy
    obtain ⟨u, hu, hux, -⟩ := hret x hx
    refine ⟨u, hu.1, ?_⟩
    have h3 : (o : ℝ) ≤ fillEnd β V := by
      obtain ⟨v, hv⟩ := (hB V hV).nonempty
      refine le_trans ?_ (ha v hv).2.le
      by_contra h4
      have h5 : β v ∈ V := hv
      rw [H.before v (not_le.1 h4).le] at h5
      exact N17_2Comp.pole_not_mem_half (hs h5)
    rw [← H.lift u ⟨h3.trans hu.1, hu.2⟩, hux]

/-- **25.Fl4** (`39-transfer` 94-109, `41-unforest` 123-143).
Uses `S25BRC.n25_Fl2_beads`, which is open. -/
theorem n25_Fl4 {Ω : Type} [MeasurableSpace Ω] (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β → ∀ V ∈ (inChord p).faces,
        (∀ u, β u ∈ V → u ∈ Ioo (fillStart β V) (fillEnd β V)) ∧
        β '' Icc (fillStart β V) (fillEnd β V) = closure V ∧
        (∀ y ∈ frontier V, ∃ u ∈ Icc (fillEnd β V) e, β u = y ∧ ∀ W ∈ (inChord p).faces, u ∉ Ioo (fillStart β W) (fillEnd β W)) ∧
        InjOn F V ∧ IsOpen (F '' V) ∧
        (∀ t, pt (η.η t) ∈ F '' V → t - a ∈ Ioo (fillStart β V) (fillEnd β V)) ∧
        ∀ y ∈ frontier (F '' V), ∃ u, fillEnd β V ≤ u ∧ pt (η.η (a + u)) = y := by
  filter_upwards [MoT.S25BRC.n25_Fl2_beads hγ P h ξ hC a] with x hx
  intro η D p F o e β H V hV
  obtain ⟨-, -, -, -, -, hT, hB⟩ := hx.2.2 D p F o e β H
  exact bead_visits H hT (fun W hW => (hB W hW).1) hV

end MoT.S25FL4
