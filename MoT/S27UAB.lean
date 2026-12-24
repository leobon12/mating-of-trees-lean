import MoT.S27UAA
import MoT.S25FL10A
import MoT.S25JC

/-!
# 27.U1, part B: the component of a gap (deterministic)

From 25.Fl2 (each component is open and has one block), 25.J2 (the charts of one bead), 25.Fl7, 25.Fl9 and 25.Fl4 for one sample: every gap `(a,b)` of the
ancestor-free set is the filling interval of a component `V`, and the plane image of `V` is `Filled` in `(a,b)`. (`same_fill` is the argument of
`Sk25.same_interval`, which stands in a join file.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UA

open MoT.Sfc MoT.Lev MoT.Sec25Comp MoT.Sk25

variable {γ : ℝ} {h : PlaneField} {η : Contour}

theorem face_half {Γ : Curve} {V : Region} (hV : V ∈ Γ.faces) : V ⊆ half := by
  obtain ⟨v, -, rfl⟩ := hV
  exact (connectedComponentIn_subset _ _).trans sdiff_subset

theorem comp_unique {A U V : Region} (hU : IsComp A U) (hV : IsComp A V) {y : Sph} (h1 : y ∈ U) (h2 : y ∈ V) : U = V := by
  obtain ⟨v, -, rfl⟩ := hU
  obtain ⟨w, -, rfl⟩ := hV
  exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm

/-- What is used of 25.Fl2 and 25.J2 for the half at zero. -/
structure Rules (γ : ℝ) (h : PlaneField) (η : Contour) : Prop where
  block : ∀ D p F o e β, BeadPath γ h η 0 D p F o e β → ∀ V ∈ (inChord p).faces, IsOpen V ∧ Sec25Comp.IsBlock β V
  charts : ∀ D p F o e β p' F' o' e' β', BeadPath γ h η 0 D p F o e β → BeadPath γ h η 0 D p' F' o' e' β' →
    ∃ c : ℝ, 0 < c ∧ (∀ u, β u = dilation c (β' u)) ∧ ∀ V, V ∈ (inChord p').faces ↔ dilation c '' V ∈ (inChord p).faces

/-- Two filling intervals with a common inner time are equal. -/
theorem same_fill (H : Rules γ h η) {D p F o e β V D' p' F' o' e' β' V'} (hb : BeadPath γ h η 0 D p F o e β)
    (hb' : BeadPath γ h η 0 D' p' F' o' e' β') (hV : V ∈ (inChord p).faces) (hV' : V' ∈ (inChord p').faces) {m : ℝ}
    (h1 : m ∈ Ioo (fillStart β V) (fillEnd β V)) (h2 : m ∈ Ioo (fillStart β' V') (fillEnd β' V')) :
    fillStart β V = fillStart β' V' ∧ fillEnd β V = fillEnd β' V' := by
  obtain ⟨hVo, hVb⟩ := H.block _ _ _ _ _ _ hb V hV
  obtain ⟨-, hVb'⟩ := H.block _ _ _ _ _ _ hb' V' hV'
  obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := mem_closure_iff.1 (hVb.dense ▸ Ioo_subset_Icc_self h1 : m ∈ closure (β ⁻¹' V)) _
    (isOpen_Ioo.inter isOpen_Ioo) ⟨h1, h2⟩
  obtain ⟨v, ⟨⟨hv, hv'⟩, hv2⟩, hv3⟩ := mem_closure_iff.1 (hVb'.dense ▸ Ioo_subset_Icc_self hu2 : u ∈ closure (β' ⁻¹' V')) _
    ((isOpen_Ioo.inter isOpen_Ioo).inter (hVo.preimage hb.cont)) ⟨⟨hu1, hu2⟩, hu3⟩
  have g := S25FL10.fill_inside hb hV hVb.lt
  have g' := S25FL10.fill_inside hb' hV' hVb'.lt
  have hD : pt (η.η (0 + v)) ∈ D := by
    rw [← hb.lift v ⟨g.1.trans hv.1.le, hv.2.le.trans g.2⟩]
    exact hb.chart.1.1.2.2.1.mapsTo (face_half hV hv2)
  have hD' : pt (η.η (0 + v)) ∈ D' := by
    rw [← hb'.lift v ⟨g'.1.trans hv'.1.le, hv'.2.le.trans g'.2⟩]
    exact hb'.chart.1.1.2.2.1.mapsTo (face_half hV' hv3)
  obtain rfl : D = D' := comp_unique hb.bead.comp hb'.bead.comp hD hD'
  obtain ⟨c, hc, hβ, hf⟩ := H.charts _ _ _ _ _ _ _ _ _ _ _ hb hb'
  have hVV : V = dilation c '' V' := comp_unique hV ((hf V').1 hV') hv2 (hβ v ▸ mem_image_of_mem _ hv3)
  have hpre : β ⁻¹' V = β' ⁻¹' V' := by
    ext t
    rw [mem_preimage, mem_preimage, hβ, hVV, (S25J.dil_inj hc).mem_set_image]
  exact ⟨by rw [fillStart, fillStart, hpre], by rw [fillEnd, fillEnd, hpre]⟩

/-- **The component of a gap**: `A` the ancestor-free set, `h7` is 25.Fl7, `h9` is 25.Fl9, `h4` the part (d) of 25.Fl4. -/
theorem exists_filled (H : Rules γ h η) {A : Set ℝ≥0}
    (h7 : ∀ t : ℝ≥0, 0 < t → t ∉ A → ∃ D p F o e β, BeadPath γ h η 0 D p F o e β ∧
      ∃ V ∈ (inChord p).faces, (t : ℝ) ∈ Ioo (fillStart β V) (fillEnd β V))
    (h9 : ∀ D p F o e β, BeadPath γ h η 0 D p F o e β → ∀ V ∈ (inChord p).faces, ∀ t ∈ A, (t : ℝ) ∉ Ioo (fillStart β V) (fillEnd β V))
    (h4 : ∀ D p F o e β, BeadPath γ h η 0 D p F o e β → ∀ V ∈ (inChord p).faces, IsOpen (F '' V) ∧
      (∀ t, pt (η.η t) ∈ F '' V → t - 0 ∈ Ioo (fillStart β V) (fillEnd β V)) ∧
      ∀ y ∈ frontier (F '' V), ∃ u, fillEnd β V ≤ u ∧ pt (η.η (0 + u)) = y)
    {a b : ℝ≥0} (hg : IsGap A a b) : ∃ O, Filled η a b O := by
  obtain ⟨t, ht1, ht2⟩ := exists_between hg.lt
  obtain ⟨D, p, F, o, e, β, hb, V, hV, hin⟩ := h7 t (pos_of_gt ht1) (hg.empty t ⟨ht1, ht2⟩)
  have ht1' : (a : ℝ) < t := NNReal.coe_lt_coe.2 ht1
  have ht2' : (t : ℝ) < b := NNReal.coe_lt_coe.2 ht2
  have ha : (a : ℝ) ≤ fillStart β V := not_lt.1 fun hlt => h9 D p F o e β hb V hV a hg.left ⟨hlt, ht1'.trans hin.2⟩
  have hb' : fillEnd β V ≤ b := not_lt.1 fun hlt => h9 D p F o e β hb V hV b hg.right ⟨hin.1.trans ht2', hlt⟩
  -- an end of the filling interval inside the gap would be inside another filling interval
  have key : ∀ m : ℝ, (m : ℝ) ∈ Ioo (a : ℝ) b → ∃ l r, l < m ∧ m < r ∧ ∀ m' ∈ Ioo l r, m' ∈ Ioo (fillStart β V) (fillEnd β V) →
      l = fillStart β V ∧ r = fillEnd β V := by
    intro m hm
    obtain ⟨m₀, rfl⟩ : ∃ m₀ : ℝ≥0, (m₀ : ℝ) = m := ⟨⟨m, a.2.trans hm.1.le⟩, rfl⟩
    have hm' : m₀ ∈ Ioo a b := ⟨NNReal.coe_lt_coe.1 hm.1, NNReal.coe_lt_coe.1 hm.2⟩
    obtain ⟨D', p', F', o', e', β', hb', V', hV', hin'⟩ := h7 m₀ (pos_of_gt hm'.1) (hg.empty m₀ hm')
    exact ⟨_, _, hin'.1, hin'.2, fun m' h1 h2 => same_fill H hb' hb hV' hV h1 h2⟩
  have hlt := hin.1.trans hin.2
  have ea : fillStart β V = a := by
    by_contra hne
    obtain ⟨l, r, h1, h2, h3⟩ := key _ ⟨lt_of_le_of_ne ha (Ne.symm hne), hin.1.trans ht2'⟩
    obtain ⟨m', g1, g2⟩ := exists_between (lt_min h2 hlt)
    exact h1.ne (h3 m' ⟨h1.trans g1, g2.trans_le (min_le_left _ _)⟩ ⟨g1, g2.trans_le (min_le_right _ _)⟩).1
  have eb : fillEnd β V = b := by
    by_contra hne
    obtain ⟨l, r, h1, h2, h3⟩ := key _ ⟨ht1'.trans hin.2, lt_of_le_of_ne hb' hne⟩
    obtain ⟨m', g1, g2⟩ := exists_between (max_lt h1 hlt)
    exact h2.ne' (h3 m' ⟨(le_max_left _ _).trans_lt g1, g2.trans h2⟩ ⟨(le_max_right _ _).trans_lt g1, g2⟩).2
  obtain ⟨k1, k2, k3⟩ := h4 D p F o e β hb V hV
  have hbl := (H.block _ _ _ _ _ _ hb V hV).2
  have g := S25FL10.fill_inside hb hV hlt
  refine ⟨F '' V, k1, ?_, fun t ht => ?_, fun t ht => ?_, fun y hy => ?_⟩
  · rintro ⟨x, hx, he⟩
    exact S25J.pole_notMem hb (he ▸ hb.chart.1.1.2.2.1.mapsTo (face_half hV hx))
  · have := k2 t ht
    rwa [sub_zero, ea, eb] at this
  · rw [← ea, ← eb] at ht
    have h1 := hb.lift t ⟨g.1.trans ht.1, ht.2.trans g.2⟩
    rw [zero_add] at h1
    rw [← h1]
    exact (hb.chart.1.2.mono (closure_mono (face_half hV))).image_closure (mem_image_of_mem F (hbl.image ▸ mem_image_of_mem β ht))
  · obtain ⟨u, hu, rfl⟩ := k3 y hy
    exact ⟨u, eb ▸ hu, by rw [zero_add]⟩

end MoT.S27UA
