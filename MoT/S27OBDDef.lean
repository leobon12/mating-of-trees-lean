import MoT.S27OBC

/-! # Definitions and lemmas for `S27OBD` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27OB

open MoT.Lev MoT.For MoT.S27F6 MoT.Sec27

variable {γ : ℝ} {F F' : (s : Side) → Forest γ s} {Φ : X F ≃ₜ X F'} {T : Dsk → Dsk} {q q' a : Dsk}

/-- The coordinate of the root of `q` in the disk `a`. -/
def co (F : (s : Side) → Forest γ s) (a q : Dsk) : Sph := (contourPt γ bare (F q.1) q.2).2.2 a.1 a.2

theorem on_bp (ha : a ∈ Jm (pa F)) (h : q.1 = a.1) :
    co F a q = bp (rootLen γ ((F a.1).disk a.2).rep) (plc (pa F) a q) := by
  obtain ⟨e, v⟩ := q
  obtain ⟨e', w⟩ := a
  obtain rfl : e = e' := h
  show (contourPt γ bare (F e) v).2.2 e w = _
  rw [contourPt_side]
  show (F e).onCircle w _ = _
  unfold Forest.onCircle
  rw [ite_eq_left (show w ∈ jumps (F e).path from ha), bdryPt_eq]
  rfl

theorem nr_iff (H : ∀ s, Reg (F s)) (ha : a ∈ Jm (pa F)) : Nr (pa F) a q ↔ co F a q ≠ pole := by
  obtain ⟨e, v⟩ := q
  obtain ⟨e', w⟩ := a
  by_cases he : e = e'
  · subst he
    have ha' : w ∈ jumps (F e).path := ha
    have hm := height_mem (H e).path w v
    have h0 : (0 : ℝ) ∈ Icc 0 (jump (F e).path w) := ⟨le_rfl, (H e).path.up w⟩
    show (e = e ∧ height (F e).path w v ∈ Ioo 0 (jump (F e).path w)) ↔ (contourPt γ bare (F e) v).2.2 e w ≠ pole
    rw [contourPt_side]
    show _ ↔ (F e).onCircle w (height (F e).path w v) ≠ pole
    rw [← onCircle_zero (H e) w, Ne, onCircle_eq (H e) ha' hm h0, cd_zero hm h0]
    constructor
    · rintro ⟨-, h1, h2⟩ (h | ⟨h, -⟩ | ⟨h, -⟩)
      · exact h1.ne' h
      · exact h1.ne' h
      · exact h2.ne h
    · intro h
      refine ⟨rfl, lt_of_le_of_ne hm.1 fun h1 => h (Or.inl h1.symm), lt_of_le_of_ne hm.2 fun h1 => h (Or.inr (Or.inr ⟨h1, rfl⟩))⟩
  · refine iff_of_false (fun h => he h.1) (not_not.2 ?_)
    exact congrFun (contourPt_other (Ne.symm he) v) w

theorem plc_mem (h : Nr (pa F) a q) : plc (pa F) a q ∈ Ioo 0 (siz (pa F) a) := by
  obtain ⟨-, h1, h2⟩ := h
  unfold plc
  generalize height (pa F a.1) a.2 q.2 = u at h1 h2 ⊢
  cases a.1
  · exact ⟨sub_pos.2 h2, sub_lt_self _ h1⟩
  · exact ⟨h1, h2⟩

theorem plc_inj (H : ∀ s, Reg (F s)) (ha : a ∈ Jm (pa F)) (h : Nr (pa F) a q) (h' : Nr (pa F) a q') :
    co F a q = co F a q' ↔ plc (pa F) a q = plc (pa F) a q' := by
  rw [on_bp ha h.1, on_bp ha h'.1]
  refine ⟨fun h1 => ?_, fun h1 => by rw [h1]⟩
  have L := (H a.1).disk a.2 ha
  obtain ⟨y, hy⟩ := L.exists_cdf (plc_mem h)
  obtain ⟨y', hy'⟩ := L.exists_cdf (plc_mem h')
  rw [← hy, ← hy', L.bp_cdf, L.bp_cdf] at h1
  rw [← hy, ← hy', realPt_inj h1]

theorem co_closure (H : ∀ s, Reg (F s)) (ha : a ∈ Jm (pa F)) (q : Dsk) : co F a q ∈ closure (pt '' {z : ℂ | 0 < z.im}) :=
  coord_closure H ha (contour_X H q.1 q.2)

theorem co_pole (H : ∀ s, Reg (F s)) (ha : a ∈ Jm (pa F)) : co F a q = pole ↔ prD H ha (rt H q) = rt H a := by
  constructor
  · intro h
    refine Subtype.ext ?_
    show diskPt γ bare (F a.1) a.2 (co F a q) = contourPt γ bare (F a.1) a.2
    rw [h, contour_root H ha]
  · intro h
    have h1 : diskPt γ bare (F a.1) a.2 (co F a q) = contourPt γ bare (F a.1) a.2 := congrArg Subtype.val h
    rw [contour_root H ha] at h1
    exact S27OA.diskPt_inj h1

theorem Iso2.nr (I : Iso2 F F' Φ T) (H : ∀ s, Reg (F s)) (H' : ∀ s, Reg (F' s)) (ha : a ∈ Jm (pa F)) (hq : q ∈ Jm (pa F)) :
    Nr (pa F) a q ↔ Nr (pa F') (T a) (T q) := by
  rw [nr_iff H ha, nr_iff H' (I.bij.mapsTo ha), Ne, Ne, not_iff_not, co_pole H ha, co_pole H' (I.bij.mapsTo ha), ← I.root H H' hq,
    I.proj H H' ha, ← I.root H H' ha, Φ.injective.eq_iff]

end MoT.S27OB
