import MoT.Sk25JoinB

/-!
# Flats in the plane, part B: the beads

* `leftOver_fill`: the domain left over has one value on the closed filling interval of a component.
* `transfer`: a filling interval in one chart of a bead is a filling interval in each chart of this bead.
* `off_ends`: a filling interval does not reach the ends of the traversal interval of its bead, since the curve is at the opening and at the closing
  point of the bead only once, while a filling interval has the same point at both ends.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S25LK

open MoT.Sfc MoT.Sk25 MoT.Sec25Comp

variable {γ : ℝ} {h : PlaneField} {c : Contour} {a : ℝ} {D : Region} {p : Dec hWin 1} {F : SphereMap} {o e : ℝ≥0} {β : ℝ → Sph}

/-- **The domain left over does not change while a component is filled**, the ends included. -/
theorem leftOver_fill (H : BeadPath γ h c a D p F o e β) {Γ : Curve} {T : ℝ → ℝ} (hT : (readIn p).collapse half pole Γ T) {V : Region}
    (hB : Sec25Comp.IsBlock β V) {t : ℝ}
    (ht : ∀ s ∈ unitInterval, T s = t ↔ s ∈ Icc ((readIn p).firstIn V) ((readIn p).lastIn V)) :
    ∀ u ∈ Icc (fillStart β V) (fillEnd β V), leftOver β u = leftOver β (fillEnd β V) := by
  obtain ⟨ψ, hc, hm, hI, hs, hr⟩ := S25J.exists_clock H
  have hs' : ∀ r ∈ unitInterval, ∃ v, ψ v = r := fun r h => (hs h).imp fun _ h => h.2
  have hsub : β ⁻¹' V ⊆ ψ ⁻¹' Icc ((readIn p).firstIn V) ((readIn p).lastIn V) := fun v hv => by
    have : ψ v ∈ (readIn p).inRegion V := ⟨hI v, by rw [hr]; exact hv⟩
    exact ⟨csInf_le (bddBelow_Icc.mono fun _ h => h.1) this, le_csSup (bddAbove_Icc.mono fun _ h => h.1) this⟩
  have hcl : ∀ w ∈ Icc (fillStart β V) (fillEnd β V), T (ψ w) = t := fun w hw =>
    (ht _ (hI w)).2 (closure_minimal hsub (isClosed_Icc.preimage hc) (hB.dense ▸ hw))
  intro u hu
  rw [S25J.leftOver_eq hm hI hs' hr, S25J.leftOver_eq hm hI hs' hr]
  exact ((hT.2.2.2 _ (hI u)).2.2 _ (hI _)).1 ((hcl u hu).trans (hcl _ (right_mem_Icc.2 hB.lt.le)).symm)

/-- **The filling intervals of a bead are the same in all charts.** -/
theorem transfer {p' : Dec hWin 1} {β' : ℝ → Sph}
    (hJ : ∃ s : ℝ, 0 < s ∧ (∀ u, β u = dilation s (β' u)) ∧ ∀ V, V ∈ (inChord p').faces ↔ dilation s '' V ∈ (inChord p).faces)
    {V : Region} (hV : V ∈ (inChord p').faces) :
    ∃ W ∈ (inChord p).faces, fillStart β W = fillStart β' V ∧ fillEnd β W = fillEnd β' V := by
  obtain ⟨s, hs, hβ, hf⟩ := hJ
  have hpre : β ⁻¹' (dilation s '' V) = β' ⁻¹' V := by
    ext t
    rw [mem_preimage, mem_preimage, hβ, (dilation_injective hs).mem_set_image]
  exact ⟨_, (hf V).1 hV, by rw [fillStart, fillStart, hpre], by rw [fillEnd, fillEnd, hpre]⟩

/-- In the inward chart the curve is at the opening only at the time `o`, at the closing point only at the time `e`: every bead has a chart in which
this is so. -/
theorem exists_strict {r : RawChain (Dec hWin 1)} (hr : IsHalf γ h c a .right r)
    (hB : ∀ D p, IsComp (Sk25.openHalf c a) D → Sfc.IsBlock γ h (outward c a .right) D p → ∃ F o e β, BeadPath γ h c a D p F o e β)
    (hread : ∀ r V F b, SkB.HalfLift γ h c a .right r V F b → SkB.HalfRead γ h c a .right r V b) (hD : IsComp (Sk25.openHalf c a) D) :
    ∃ p F, ∃ o e : ℝ≥0, ∃ β, BeadPath γ h c a D p F o e β ∧ (∀ u ∈ Icc (o : ℝ) e, β u = pole → u = o) ∧
      ∀ u ∈ Icc (o : ℝ) e, β u = pt 0 → u = e := by
  obtain ⟨V, F, o, e, β, hL, hP⟩ := S25FL7.exists_list hr hB
  have hR := hread _ _ _ _ hL
  obtain ⟨n, ⟨hn, rfl⟩, -⟩ := hL.all D hD
  obtain ⟨⟨l, p⟩, hnp⟩ := Option.isSome_iff_exists.1 hn
  have H := hP n l p hnp
  refine ⟨p, F n, o n, e n, β n, H, fun u hu hup => ?_, fun u hu hup => ?_⟩
  · have h1 := (hR.opening n hn u (H.times ▸ hu)).1 (by
      show exchange (β n u) = pt 0
      rw [hup, IGBlueprint.Lib.N6_3.exchange_pole])
    rw [H.times] at h1
    exact h1.unique (isLeast_Icc (hu.1.trans hu.2))
  · have h1 := (hR.closing n hn u (H.times ▸ hu)).1 (by
      show exchange (β n u) = pole
      rw [hup, ← IGBlueprint.Lib.N6_3.exchange_pole, IGBlueprint.Lib.N3_2.exchange_exchange])
    rw [H.times] at h1
    exact h1.unique (isGreatest_Icc (hu.1.trans hu.2))

/-- **A filling interval does not reach the ends of its bead.** -/
theorem off_ends (H : BeadPath γ h c a D p F o e β) (h0 : ∀ u ∈ Icc (o : ℝ) e, β u = pole → u = o)
    (h1 : ∀ u ∈ Icc (o : ℝ) e, β u = pt 0 → u = e) {V : Region} (hV : V ∈ (inChord p).faces) (hB : Sec25Comp.IsBlock β V) :
    (o : ℝ) < fillStart β V ∧ fillEnd β V < e := by
  obtain ⟨k1, k2⟩ := S25FL10.fill_inside H hV hB.lt
  have hs : fillStart β V ∈ Icc (o : ℝ) e := ⟨k1, hB.lt.le.trans k2⟩
  have he : fillEnd β V ∈ Icc (o : ℝ) e := ⟨k1.trans hB.lt.le, k2⟩
  refine ⟨lt_of_le_of_ne k1 fun h => ?_, lt_of_le_of_ne k2 fun h => ?_⟩
  · have := h0 _ he (hB.ends ▸ H.before _ h.ge)
    exact absurd hB.lt (by rw [this, h]; exact lt_irrefl _)
  · have := h1 _ hs (hB.ends.trans (H.after _ h.ge))
    exact absurd hB.lt (by rw [this, h]; exact lt_irrefl _)

end MoT.S25LK
