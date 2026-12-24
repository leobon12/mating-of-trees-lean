import MoT.Sk25Def
import MoT.Pf.S17_N17_3

/-!
# 25.Fl6 for the quantum area

Text `38-flats` 145-150. The curve in the closed bead covers the closed half-plane, so every point of a component is visited. Two visits
in the bead are two times of the plane curve, or the point is one of the two ends of the bead; multiple points of the contour and single
points have no area (17.N17.3). Neither 25.Fl2 nor 25.Fl4 is needed. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S25FL6

open MoT.Sfc MoT.Lev MoT.For MoT.Sec25Comp MoT.Sk25

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω]

/-- A component of the inward chord lies in the open half-plane. -/
theorem face_sub {Γ : Curve} {V : Region} (hV : V ∈ Γ.faces) : V ⊆ half := by
  obtain ⟨x, hx, rfl⟩ := hV
  exact (connectedComponentIn_subset _ _).trans sdiff_subset

/-- The lifted curve is over the plane curve at the time cut off to the traversal interval. -/
theorem over_clamp {h : PlaneField} {c : Contour} {a : ℝ} {D : Region} {p : Dec hWin 1} {F : SphereMap} {o e : ℝ≥0} {β : ℝ → Sph}
    (H : BeadPath γ h c a D p F o e β) (u : ℝ) : F (β u) = pt (c.η (a + max (o : ℝ) (min u e))) := by
  have hoe : (o : ℝ) ≤ e := by exact_mod_cast H.lt.le
  rcases le_total u o with hu | hu
  · rw [min_eq_left (hu.trans hoe), max_eq_left hu, H.before u hu, ← H.before o le_rfl, H.lift o ⟨le_rfl, hoe⟩]
  rcases le_total u e with hv | hv
  · rw [min_eq_left hv, max_eq_right hu, H.lift u ⟨hu, hv⟩]
  · rw [min_eq_right hv, max_eq_right hoe, H.after u hv, ← H.after e le_rfl, H.lift e ⟨hoe, le_rfl⟩]

/-- A point of a component which the lifted curve does not visit exactly once is a multiple point of the plane curve or an end of the bead. -/
theorem bad_sub {h : PlaneField} {c : Contour} {a : ℝ} {D : Region} {p : Dec hWin 1} {F : SphereMap} {o e : ℝ≥0} {β : ℝ → Sph}
    (H : BeadPath γ h c a D p F o e β) {V : Region} (hV : V ∈ (inChord p).faces) :
    {w | pt w ∈ F '' V ∧ ¬∃! u, F (β u) = pt w} ⊆
      {z | (c.η ⁻¹' {z}).Nontrivial} ∪ ({c.η (a + o)} ∪ {c.η (a + e)}) := by
  rintro w ⟨⟨v, hv, hvw⟩, hn⟩
  have hoe : (o : ℝ) ≤ e := by exact_mod_cast H.lt.le
  obtain ⟨u, hu⟩ : v ∈ range β := H.inside ▸ subset_closure (face_sub hV hv)
  have h1 : F (β u) = pt w := by rw [hu, hvw]
  by_contra hb
  simp only [mem_union, mem_ofPred_eq, mem_singleton_iff, not_or] at hb
  obtain ⟨hb0, hbo, hbe⟩ := hb
  refine hn ⟨u, h1, fun u' h2 => ?_⟩
  have key : ∀ s, F (β s) = pt w → c.η (a + max (o : ℝ) (min s e)) = w := fun s hs =>
    OnePoint.coe_injective ((over_clamp H s).symm.trans hs)
  have mid : ∀ s, F (β s) = pt w → max (o : ℝ) (min s e) = s := by
    intro s hs
    have hk := key s hs
    have h3 : (o : ℝ) < s := by
      by_contra h4
      rw [not_lt] at h4
      rw [min_eq_left (h4.trans hoe), max_eq_left h4] at hk
      exact hbo hk.symm
    have h5 : s < e := by
      by_contra h4
      rw [not_lt] at h4
      rw [min_eq_right h4, max_eq_right hoe] at hk
      exact hbe hk.symm
    rw [min_eq_left h5.le, max_eq_right h3.le]
  by_contra hne
  have k1 := key u h1
  have k2 := key u' h2
  rw [mid u h1] at k1
  rw [mid u' h2] at k2
  exact hb0 ⟨a + u', k2, a + u, k1, fun h => hne (add_left_cancel h)⟩

theorem n25_Fl6_area (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β → ∀ V ∈ (inChord p).faces,
        planeArea γ (h x) {w | pt w ∈ F '' V ∧ ¬∃! u, F (β u) = pt w} = 0 := by
  have h0 : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  filter_upwards [MoT.Pf.S17_N17_3.n17_3_area γ h0 P h ξ hC, MoT.Pf.S17_N17_3.ae_coupled h0 hC] with x hx hg
  intro η D p F o e β H V hV
  exact measure_mono_null (bad_sub H hV) (measure_union_null hx.2.2.1 (measure_union_null (hg.1.noAtom _) (hg.1.noAtom _)))

end MoT.S25FL6
