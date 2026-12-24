import MoT.S35S2E

/-!
# Piece 35.S2, part G: the fibres on one sample (deterministic)

`side_fibres`: (slidetime) for the two-sided path. Three cases: both times at most zero (27.F5 for the added forest), both at least zero (`fibre_pos`),
and one on each side (`cross_eq`, `Reads.cross`, `low_iff`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S2

open MoT.For MoT.Zip MoT.Sk33

variable {γ : ℝ} {ch : RawChain HField} {e : Side}

/-- What is known of one side. -/
structure OneSide (γ : ℝ) (e : Side) (ch : RawChain HField) (F : Forest γ e) (L : Forest γ e.opp) : Prop where
  shape : SideShape γ e ch F
  ext : GoodExt γ e ch
  ext' : GoodExt γ e.opp ch
  good : Lev.IsGoodPath F.path
  good' : Lev.IsGoodPath L.path
  same : S29N2.Same F
  same' : S29N2.Same L
  size : Sizes F
  size' : Sizes L
  sumd : ∀ s T : ℝ≥0, s ≤ T → HasSum (fun r : {r : ℝ≥0 // s < r ∧ r ≤ T ∧ Lev.jump (sideProc γ e ch F) r < 0} =>
      realLen (fun t => sideProc γ e ch F t.toNNReal) (r : ℝ≥0) s) (sideProc γ e ch F s - Lev.infOn (sideProc γ e ch F) s T)
  osc : ∀ r, Lev.jump (sideProc γ e ch F) r < 0 → ∀ t < r, ∃ w, t < w ∧ w < r ∧
      sideProc γ e ch F w < Function.leftLim (sideProc γ e ch F) r

variable {F : Forest γ e} {L : Forest γ e.opp}

/-- **A pinch on both sides of zero.** -/
theorem OneSide.cross (O : OneSide γ e ch F L) (t r : ℝ≥0) :
    contourPt γ ch F t = contourPt γ ch L r ↔ sideProc γ e ch F t = Lev.infOn (sideProc γ e ch F) 0 t ∧
      Lev.infOn L.path 0 r = sideProc γ e ch F t ∧ Function.leftLim L.path r = Lev.infOn L.path 0 r := by
  have R := reads_of O.shape O.ext O.good O.sumd O.osc
  have hoo : e.opp.opp = e := by cases e <;> rfl
  have hd : (fun i => bankD γ e (fieldAt ch i)) = fun i => highEnd γ ch e.opp.opp i - lowEnd γ ch e.opp.opp i := by
    funext i; unfold highEnd lowEnd bankD; rw [hoo]; ring
  have hC := R.cross (l := lowEnd γ ch e.opp.opp) (h := highEnd γ ch e.opp.opp) (w := Lev.lineCoord L.path r)
    (fun i hi => by
      have h1 := low_sum O.ext hi e.opp.opp e.opp
      rw [hoo] at h1 ⊢; exact h1)
    (fun i hi => by unfold highEnd lowEnd bankD; rw [hoo])
    (fun h => by
      rw [hd]
      exact fill (fun _ _ => ENNReal.toReal_nonneg) (fun i hi => low_lt_high O.ext hi _) (fun i hi j hj h => ends_apart O.ext hi hj _ h)
        (null_ends O.ext') (coord_nonneg O.good' r) h) t
  rw [cross_eq O.ext O.good O.good' O.size O.size', ← and_assoc, hC, low_iff O.good', and_assoc, and_assoc]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  unfold Lev.lineCoord
  exact neg_inj

theorem OneSide.origin (O : OneSide γ e ch F L) : contourPt γ ch F 0 = contourPt γ ch L 0 :=
  (contour_zero ch O.good fun r hr => (O.size r hr).le).trans (contour_zero ch O.good' fun r hr => (O.size' r hr).le).symm

/-- **(slidetime) on one sample.** -/
theorem side_fibres (O : OneSide γ e ch F L) {p : ℝ → ℝ} (hp : ∀ t, 0 ≤ t → p t = sideProc γ e ch F t.toNNReal)
    (hn : ∀ t < 0, p t = Function.leftLim L.path (-t).toNNReal) (t t' : ℝ) (h : t < t') :
    skel γ ch F L t = skel γ ch F L t' ↔ p t = p t' ∧ p t' = sInf (p '' Ico t t') := by
  have R := reads_of O.shape O.ext O.good O.sumd O.osc
  have hcF := O.good.core
  have hcL := O.good'.core
  have hy0 : sideProc γ e ch F 0 = 0 := O.shape.zero
  have hl0 : Function.leftLim L.path 0 = 0 := by rw [leftLim_eq_of_eq_bot _ (by simp), O.good'.zero]
  -- the values and the contour at times at most zero
  have hn' : ∀ t ≤ 0, p t = Function.leftLim L.path (-t).toNNReal := fun t ht => by
    rcases ht.lt_or_eq with h1 | rfl
    · exact hn t h1
    · rw [hp 0 le_rfl, neg_zero, Real.toNNReal_zero, hy0, hl0]
  have qn : ∀ t ≤ 0, skel γ ch F L t = contourPt γ ch L (-t).toNNReal := fun t ht => by
    rcases ht.lt_or_eq with h1 | rfl
    · exact ite_eq_right (not_le.2 h1)
    · unfold skel; rw [ite_eq_left le_rfl, neg_zero, Real.toNNReal_zero]; exact O.origin
  have qp : ∀ t, 0 ≤ t → skel γ ch F L t = contourPt γ ch F t.toNNReal := fun t ht => ite_eq_left ht
  have imn : ∀ a b : ℝ, a < b → b ≤ 0 → p '' Ico a b = Function.leftLim L.path '' Ioc (-b).toNNReal (-a).toNNReal := fun a b hab hb => by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(-q).toNNReal, ⟨(Real.toNNReal_lt_toNNReal_iff (by linarith [hq.2])).2 (by linarith [hq.2]), Real.toNNReal_le_toNNReal (by linarith [hq.1])⟩,
        (hn' q (hq.2.le.trans hb)).symm⟩
    · rintro ⟨q, hq, rfl⟩
      have h1 := NNReal.coe_lt_coe.2 hq.1
      have h2 := NNReal.coe_le_coe.2 hq.2
      rw [Real.coe_toNNReal _ (by linarith)] at h1 h2
      exact ⟨-(q : ℝ), ⟨by linarith, by linarith⟩, by rw [hn' _ (by simp), neg_neg, Real.toNNReal_coe]⟩
  have imp : ∀ a b : ℝ, 0 ≤ a → a < b → p '' Ico a b = sideProc γ e ch F '' Ico a.toNNReal b.toNNReal := fun a b ha hab => by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.toNNReal, ⟨Real.toNNReal_le_toNNReal hq.1, (Real.toNNReal_lt_toNNReal_iff (ha.trans_lt hab)).2 hq.2⟩, (hp q (ha.trans hq.1)).symm⟩
    · rintro ⟨q, hq, rfl⟩
      have h1 := NNReal.coe_le_coe.2 hq.1
      have h2 := NNReal.coe_lt_coe.2 hq.2
      rw [Real.coe_toNNReal _ ha] at h1
      rw [Real.coe_toNNReal _ (ha.trans hab.le)] at h2
      exact ⟨q, ⟨h1, h2⟩, by have := hp (q : ℝ) q.2; rwa [Real.toNNReal_coe] at this⟩
  rcases le_or_gt 0 t with h0 | h0
  · -- both at least zero
    rw [qp t h0, qp t' (h0.trans h.le), contour_eq O.ext O.good hcF O.same, R.fibre_pos hcF ((Real.toNNReal_lt_toNNReal_iff (h0.trans_lt h)).2 h),
      hp t h0, hp t' (h0.trans h.le), imp t t' h0 h]
  rcases le_or_gt t' 0 with h1 | h1
  · -- both at most zero
    have hlt : (-t').toNNReal < (-t).toNNReal := (Real.toNNReal_lt_toNNReal_iff (by linarith)).2 (by linarith)
    have hi := (left_inf O.good' hlt).csInf_eq (Set.Nonempty.image _ (nonempty_Ioc.2 hlt))
    rw [qn t h0.le, qn t' h1, hn' t h0.le, hn' t' h1, imn t t' h h1, hi, eq_comm, contour_eq O.ext' O.good' hcL O.same', hcL.zero _ _ hlt]
    constructor
    · rintro ⟨a, b⟩; exact ⟨a.symm, a.trans b⟩
    · rintro ⟨a, b⟩; exact ⟨a.symm, a.trans b⟩
  · -- one on each side
    have hr : 0 < (-t).toNNReal := Real.toNNReal_pos.2 (by linarith)
    have hu : 0 < t'.toNNReal := Real.toNNReal_pos.2 h1
    have hG := left_inf O.good' hr
    have im : p '' Ico t t' = Function.leftLim L.path '' Ioc 0 (-t).toNNReal ∪ sideProc γ e ch F '' Ico 0 t'.toNNReal := by
      rw [← Ico_union_Ico_eq_Ico h0.le h1.le, image_union, imn t 0 h0 le_rfl, imp 0 t' le_rfl h1, neg_zero, Real.toNNReal_zero]
    rw [qn t h0.le, qp t' h1.le, eq_comm, O.cross, hn t h0, hp t' h1.le, im]
    set Y := sideProc γ e ch F
    set r := (-t).toNNReal
    set u := t'.toNNReal
    have hB : BddBelow (Function.leftLim L.path '' Ioc 0 r ∪ Y '' Ico 0 u) := (hG.bddBelow).union (R.bdd_ico 0 u)
    constructor
    · rintro ⟨a, b, c⟩
      refine ⟨c.trans b, (IsLeast.csInf_eq ⟨.inl ⟨r, ⟨hr, le_rfl⟩, c.trans b⟩, ?_⟩).symm⟩
      rintro z (hz | ⟨q, hq, rfl⟩)
      · rw [← b]; exact hG.1 hz
      · rw [a]; exact S33J1.inf_le O.shape.cadlag ⟨hq.1, hq.2.le⟩
    · rintro ⟨a, b⟩
      have c : Lev.infOn L.path 0 r = Y u := by
        refine le_antisymm (a ▸ hG.1 ⟨r, ⟨hr, le_rfl⟩, rfl⟩) (hG.2 fun z hz => ?_)
        rw [b]; exact csInf_le hB (.inl hz)
      refine ⟨le_antisymm (le_csInf ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_) (S33J1.inf_le O.shape.cadlag ⟨zero_le, le_rfl⟩), c, a.trans c.symm⟩
      rintro _ ⟨q, hq, rfl⟩
      rcases hq.2.lt_or_eq with h2 | h2
      · rw [b]; exact csInf_le hB (.inr ⟨q, ⟨hq.1, h2⟩, rfl⟩)
      · rw [h2]

end MoT.S35S2
