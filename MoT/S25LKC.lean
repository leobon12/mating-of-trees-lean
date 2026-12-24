import MoT.S25LKA
import MoT.S25LKB

/-!
# Flats in the plane, part C: one sample

`Sample` lists what is used of one sample. `plane_flats`: the flats of `U` are the closed gaps of the ancestor-free set `F` of 25.2. `bead_flats`: in
each bead the flats of the domain left over are the closed gaps of `F` in the traversal interval, and the closed filling intervals. `link`: both
together. No probability; the three standard axioms only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S25LK

open MoT.Sfc MoT.Lev MoT.Sk25 MoT.Sec25Comp MoT.Sec25Fl8

/-- What is used of one sample; `A` is the ancestor-free set of the future half at `a`. -/
structure Sample (γ : ℝ) (h : PlaneField) (c : Contour) (a : ℝ) (Z : ℝ → ℝ × ℝ) (A : Set ℝ≥0) : Prop where
  cont : Continuous c.η
  facts : ContourFacts c
  /-- the time `a` is the only visit of its point -/
  once : c.η ⁻¹' {c.η a} = {a}
  /-- 22.C1 for the past at rational cuts -/
  past : ∀ r : ℚ, PastGap c Z r
  /-- 25.Fl8 -/
  good : ∀ t, IsGood (incrZ Z a) t → ∀ s, ¬ IsWeakAnc (incrZ Z a) s t
  dense : A ⊆ closure {t | IsGood (incrZ Z a) t}
  closed : IsClosed A
  zero : (0 : ℝ≥0) ∈ A
  unbdd : ¬ BddAbove A
  noGap : ∀ b, ¬ IsGap A 0 b
  /-- 25.Fl2 -/
  beads : ∀ D p F o e β, BeadPath γ h c a D p F o e β →
    (∃ T, (readIn p).collapse half pole (inChord p) T ∧ ∀ V ∈ (inChord p).faces, ∃ t, (inChord p).born V t ∧
      ∀ s ∈ unitInterval, T s = t ↔ s ∈ Icc ((readIn p).firstIn V) ((readIn p).lastIn V)) ∧
    ∀ V ∈ (inChord p).faces, Sec25Comp.IsBlock β V
  /-- 25.J1 -/
  flats : ∀ D p F o e β, BeadPath γ h c a D p F o e β → ∀ u ∈ Ioo (o : ℝ) e,
    (∃ s t, (o : ℝ) ≤ s ∧ s < u ∧ u < t ∧ t ≤ e ∧ leftOver β s = leftOver β t) → ∃ V ∈ (inChord p).faces, u ∈ Ioo (fillStart β V) (fillEnd β V)
  /-- 25.J2 -/
  charts : ∀ D p F o e β p' F' o' e' β', BeadPath γ h c a D p F o e β → BeadPath γ h c a D p' F' o' e' β' →
    ∃ s : ℝ, 0 < s ∧ (∀ u, β u = dilation s (β' u)) ∧ ∀ V, V ∈ (inChord p').faces ↔ dilation s '' V ∈ (inChord p).faces
  /-- 25.Fl9 -/
  off : ∀ D p F o e β, BeadPath γ h c a D p F o e β → ∀ V ∈ (inChord p).faces, ∀ t ∈ A, (t : ℝ) ∉ Ioo (fillStart β V) (fillEnd β V)
  /-- 25.Fl10 -/
  ends : ∀ D p F o e β, BeadPath γ h c a D p F o e β → o ∈ A ∧ e ∈ A
  /-- 25.2 -/
  gaps : ∀ l r : ℝ≥0, IsGap A l r ↔ ∃ D p F o e β, BeadPath γ h c a D p F o e β ∧
    ∃ V ∈ (inChord p).faces, (l : ℝ) = fillStart β V ∧ (r : ℝ) = fillEnd β V
  /-- 25.Fl4 -/
  visits : ∀ D p F o e β, BeadPath γ h c a D p F o e β → ∀ V ∈ (inChord p).faces, IsOpen (F '' V) ∧
    (∀ t, pt (c.η t) ∈ F '' V → t - a ∈ Ioo (fillStart β V) (fillEnd β V)) ∧
    ∀ y ∈ frontier (F '' V), ∃ u, fillEnd β V ≤ u ∧ pt (c.η (a + u)) = y
  /-- 19.N19.3 -/
  disjoint : ∀ D D', IsComp (Sk25.openHalf c a) D → IsComp (Sk25.openHalf c a) D' →
    ∀ u, u ∈ SkB.beadTimes c a .right D → u ∈ SkB.beadTimes c a .right D' → D = D'
  strict : ∀ D, IsComp (Sk25.openHalf c a) D → ∃ p F, ∃ o e : ℝ≥0, ∃ β, BeadPath γ h c a D p F o e β ∧
    (∀ u ∈ Icc (o : ℝ) e, β u = pole → u = o) ∧ ∀ u ∈ Icc (o : ℝ) e, β u = pt 0 → u = e

variable {γ : ℝ} {h : PlaneField} {c : Contour} {a : ℝ} {Z : ℝ → ℝ × ℝ} {A : Set ℝ≥0}

/-- **The flats of `U` are the closed gaps of `F`.** -/
theorem plane_flats (S : Sample γ h c a Z A) (J : Set ℝ) :
    IsFlat (rootComp c a) (Ioi 0) J ↔ ∃ l r, RGap A l r ∧ Icc l r ⊆ Ioi 0 ∧ J = Icc l r := by
  refine flat_iff (fun s hs t ht hst he => ?_) (fun l r hg hsub u hu => ?_) J
  · -- no time of `F` between two times with one value
    have hs : 0 < s := hs
    have hn : ∀ w ∈ Ioo (⟨s, hs.le⟩ : ℝ≥0) ⟨t, (hs.trans hst).le⟩, w ∉ A := by
      intro w hw hwA
      obtain ⟨g, hg, hgood⟩ := mem_closure_iff.1 (S.dense hwA) _ isOpen_Ioo hw
      obtain ⟨v, hv⟩ := weakAnc_of_const S.cont S.facts S.past S.once hs he (g := g) (NNReal.coe_lt_coe.2 hg.1) (NNReal.coe_lt_coe.2 hg.2)
      exact S.good g hgood v hv
    obtain ⟨m, hm, hmt⟩ := not_bddAbove_iff.1 S.unbdd ⟨t, (hs.trans hst).le⟩
    obtain ⟨l, r, hg, k1, k2⟩ := S25FL10.exists_gap S.closed S.zero hm zero_le (show (⟨s, hs.le⟩ : ℝ≥0) < ⟨t, (hs.trans hst).le⟩ from hst) hmt.le hn
    refine ⟨l, r, ⟨l, r, rfl, rfl, hg⟩, k1, k2, fun u hu => ?_⟩
    have hl : 0 < l := pos_iff_ne_zero.2 fun h => S.noGap r (h ▸ hg)
    exact (NNReal.coe_pos.2 hl).trans_le hu.1
  · -- the curve fills a component during a gap
    obtain ⟨l, r, rfl, rfl, hg⟩ := hg
    obtain ⟨D, p, F, o, e, β, hb, V, hV, e1, e2⟩ := (S.gaps l r).1 hg
    obtain ⟨g1, g2, g3⟩ := S.visits D p F o e β hb V hV
    have hB := (S.beads D p F o e β hb).2 V hV
    obtain ⟨k1, k2⟩ := S25FL10.fill_inside hb hV hB.lt
    have hu0 : 0 < u := hsub hu
    refine rootComp_const S.once hu0 hu.2 g1 (fun hm => ?_) (fun v hv => ?_) (by rw [e2]; exact g3)
    · have := (g2 a hm).1
      rw [sub_self, ← e1] at this
      exact absurd this (not_lt.2 l.2)
    · have hv' : v ∈ Icc (fillStart β V) (fillEnd β V) := ⟨by rw [← e1]; exact hu.1.trans hv.1, by rw [← e2]; exact hv.2⟩
      rw [← hb.lift v ⟨k1.trans hv'.1, hv'.2.trans k2⟩]
      have h2 : β v ∈ closure V := hB.image ▸ mem_image_of_mem _ hv'
      exact (hb.chart.1.2.mono (closure_mono (face_subset hV))).image_closure (mem_image_of_mem F h2)

section Bead

variable {D : Region} {p : Dec hWin 1} {F : SphereMap} {o e : ℝ≥0} {β : ℝ → Sph}

/-- A gap of `F` in the traversal interval of a bead is a filling interval of this bead, in the given chart. -/
theorem gap_face (S : Sample γ h c a Z A) (hb : BeadPath γ h c a D p F o e β) {l r : ℝ} (hg : RGap A l r) (hsub : Icc l r ⊆ Icc (o : ℝ) e) :
    ∃ V ∈ (inChord p).faces, l = fillStart β V ∧ r = fillEnd β V := by
  have hlt := hg.lt
  obtain ⟨l, r, rfl, rfl, hg⟩ := hg
  obtain ⟨D', p', F', o', e', β', hb', V, hV, e1, e2⟩ := (S.gaps l r).1 hg
  obtain ⟨k1, k2⟩ := S25FL10.fill_inside hb' hV (by rw [← e1, ← e2]; exact hlt)
  have hl := left_mem_Icc.2 hlt.le
  obtain rfl : D = D' := S.disjoint D D' hb.bead.comp hb'.bead.comp l (hb.times ▸ hsub hl)
    (hb'.times ▸ ⟨by rw [e1]; exact k1, by rw [← e2] at k2; exact hlt.le.trans k2⟩)
  obtain ⟨W, hW, w1, w2⟩ := transfer (S.charts _ _ _ _ _ _ _ _ _ _ _ hb hb') hV
  exact ⟨W, hW, by rw [w1, e1], by rw [w2, e2]⟩

/-- A filling interval is a gap of `F` in the traversal interval. -/
theorem face_gap (S : Sample γ h c a Z A) (hb : BeadPath γ h c a D p F o e β) {V : Region} (hV : V ∈ (inChord p).faces) :
    RGap A (fillStart β V) (fillEnd β V) ∧ Icc (fillStart β V) (fillEnd β V) ⊆ Icc (o : ℝ) e := by
  have hB := (S.beads D p F o e β hb).2 V hV
  obtain ⟨k1, k2⟩ := S25FL10.fill_inside hb hV hB.lt
  have h1 : 0 ≤ fillStart β V := o.2.trans k1
  exact ⟨⟨⟨_, h1⟩, ⟨_, h1.trans hB.lt.le⟩, rfl, rfl, (S.gaps _ _).2 ⟨D, p, F, o, e, β, hb, V, hV, rfl, rfl⟩⟩, Icc_subset_Icc k1 k2⟩

/-- **The flats of the domain left over in a bead are the closed gaps of `F` in its traversal interval.** -/
theorem bead_flats (S : Sample γ h c a Z A) (hb : BeadPath γ h c a D p F o e β) (J : Set ℝ) :
    IsFlat (leftOver β) (Icc o e) J ↔ ∃ l r, RGap A l r ∧ Icc l r ⊆ Icc (o : ℝ) e ∧ J = Icc l r := by
  refine flat_iff (fun s hs t ht hst he => ?_) (fun l r hg hsub u hu => ?_) J
  · obtain ⟨hoA, heA⟩ := S.ends D p F o e β hb
    have hs0 : 0 ≤ s := o.2.trans hs.1
    obtain ⟨l, r, hg, k1, k2⟩ := S25FL10.exists_gap (u := ⟨s, hs0⟩) (v := ⟨t, hs0.trans hst.le⟩) S.closed hoA heA hs.1 hst ht.2 (by
      intro w hw hwA
      have w1 : s < w := hw.1
      have w2 : (w : ℝ) < t := hw.2
      obtain ⟨V, hV, hin⟩ := S.flats D p F o e β hb w ⟨hs.1.trans_lt w1, w2.trans_le ht.2⟩ ⟨s, t, hs.1, w1, w2, ht.2, he⟩
      exact S.off D p F o e β hb V hV w hwA hin)
    have k1 : (l : ℝ) ≤ s := k1
    have k2 : t ≤ r := k2
    refine ⟨l, r, ⟨l, r, rfl, rfl, hg⟩, k1, k2, Icc_subset_Icc (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)⟩
    · exact hg.empty o ⟨NNReal.coe_lt_coe.1 h, NNReal.coe_lt_coe.1 (hs.1.trans_lt (hst.trans_le k2))⟩ hoA
    · exact hg.empty e ⟨NNReal.coe_lt_coe.1 (k1.trans_lt (hst.trans_le ht.2)), NNReal.coe_lt_coe.1 h⟩ heA
  · obtain ⟨V, hV, rfl, rfl⟩ := gap_face S hb hg hsub
    obtain ⟨⟨T, hT, hf⟩, hB⟩ := S.beads D p F o e β hb
    obtain ⟨t, -, ht⟩ := hf V hV
    exact leftOver_fill hb hT (hB V hV) ht u hu

/-- The flats of a bead do not reach its ends. -/
theorem gap_strict (S : Sample γ h c a Z A) (hb : BeadPath γ h c a D p F o e β) {l r : ℝ} (hg : RGap A l r) (hsub : Icc l r ⊆ Icc (o : ℝ) e) :
    Icc l r ⊆ Ioo (o : ℝ) e := by
  obtain ⟨p', F', o', e', β', hb', h0, h1⟩ := S.strict D hb.bead.comp
  have hI : Icc (o : ℝ) e = Icc (o' : ℝ) e' := hb.times.symm.trans hb'.times
  obtain ⟨g1, g2⟩ := (Icc_eq_Icc_iff (NNReal.coe_le_coe.2 hb.lt.le)).1 hI
  obtain ⟨V, hV, rfl, rfl⟩ := gap_face S hb' hg (hI ▸ hsub)
  obtain ⟨k1, k2⟩ := off_ends hb' h0 h1 hV ((S.beads _ _ _ _ _ _ hb').2 V hV)
  rw [g1, g2]
  exact fun u hu => ⟨k1.trans_le hu.1, hu.2.trans_lt k2⟩

end Bead

/-- **The link for one sample.** -/
theorem link (S : Sample γ h c a Z A) :
    (∀ l r : ℝ, (∃ J, IsFlat (rootComp c a) (Ioi 0) J ∧ interior J = Ioo l r) ↔
      ∃! D : Region, ∃ p F o e β, BeadPath γ h c a D p F o e β ∧ ∃ J, IsFlat (leftOver β) (Icc o e) J ∧ interior J = Ioo l r) ∧
    (∀ J, IsFlat (rootComp c a) (Ioi 0) J → ∃ l r : ℝ, 0 < l ∧ l < r ∧ J = Icc l r) ∧
    ∀ D p F o e β, BeadPath γ h c a D p F o e β → ∀ J,
      (IsFlat (leftOver β) (Icc o e) J ↔ IsFlat (rootComp c a) (Ioi 0) J ∧ J ⊆ Icc o e) ∧
      (IsFlat (leftOver β) (Icc o e) J ↔ ∃ V ∈ (inChord p).faces, J = Icc (fillStart β V) (fillEnd β V)) ∧
      (IsFlat (leftOver β) (Icc o e) J → J ⊆ Ioo (o : ℝ) e) := by
  have hpos : ∀ l r, RGap A l r → Icc l r ⊆ Ioi 0 := by
    rintro _ _ ⟨l, r, rfl, rfl, hg⟩ u hu
    exact (NNReal.coe_pos.2 (pos_iff_ne_zero.2 fun h => S.noGap r (h ▸ hg))).trans_le hu.1
  have hbead : ∀ D p F o e β, BeadPath γ h c a D p F o e β → ∀ J,
      (IsFlat (leftOver β) (Icc o e) J ↔ IsFlat (rootComp c a) (Ioi 0) J ∧ J ⊆ Icc o e) := by
    intro D p F o e β hb J
    rw [bead_flats S hb, plane_flats S]
    constructor
    · rintro ⟨l, r, hg, hsub, rfl⟩
      exact ⟨⟨l, r, hg, hpos l r hg, rfl⟩, hsub⟩
    · rintro ⟨⟨l, r, hg, -, rfl⟩, hsub⟩
      exact ⟨l, r, hg, hsub, rfl⟩
  refine ⟨fun l r => ⟨?_, ?_⟩, fun J hJ => ?_, fun D p F o e β hb J => ⟨hbead D p F o e β hb J, ?_, fun hJ => ?_⟩⟩
  · rintro ⟨J, hJ, hi⟩
    obtain ⟨l', r', hg, -, rfl⟩ := (plane_flats S J).1 hJ
    have hlt := hg.lt
    obtain ⟨c', d', rfl, rfl, hg'⟩ := hg
    obtain ⟨D, p, F, o, e, β, hb, V, hV, e1, e2⟩ := (S.gaps c' d').1 hg'
    obtain ⟨hg, hsub⟩ := face_gap S hb hV
    rw [← e1, ← e2] at hg hsub
    refine ⟨D, ⟨p, F, o, e, β, hb, _, (hbead D p F o e β hb _).2 ⟨hJ, hsub⟩, hi⟩, ?_⟩
    rintro D' ⟨p', F', o', e', β', hb', J', hJ', hi'⟩
    -- the two flats have a common time
    obtain ⟨m, hm⟩ := exists_between hlt
    have hm1 : m ∈ interior (Icc (c' : ℝ) d') := by rw [interior_Icc]; exact hm
    have hm2 : m ∈ J' := interior_subset (by rw [hi', ← hi]; exact hm1)
    exact S.disjoint D' D hb'.bead.comp hb.bead.comp m (hb'.times ▸ hJ'.sub hm2) (hb.times ▸ hsub (interior_subset hm1))
  · rintro ⟨D, ⟨p, F, o, e, β, hb, J, hJ, hi⟩, -⟩
    exact ⟨J, ((hbead D p F o e β hb J).1 hJ).1, hi⟩
  · obtain ⟨l, r, hg, hsub, rfl⟩ := (plane_flats S J).1 hJ
    exact ⟨l, r, hsub (left_mem_Icc.2 hg.lt.le), hg.lt, rfl⟩
  · rw [bead_flats S hb]
    constructor
    · rintro ⟨l, r, hg, hsub, rfl⟩
      obtain ⟨V, hV, rfl, rfl⟩ := gap_face S hb hg hsub
      exact ⟨V, hV, rfl⟩
    · rintro ⟨V, hV, rfl⟩
      obtain ⟨hg, hsub⟩ := face_gap S hb hV
      exact ⟨_, _, hg, hsub, rfl⟩
  · obtain ⟨l, r, hg, hsub, rfl⟩ := (bead_flats S hb J).1 hJ
    exact gap_strict S hb hg hsub

end MoT.S25LK
