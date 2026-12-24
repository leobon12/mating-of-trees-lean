import MoT.S31B1T
import MoT.S31B1JDef

/-!
# Piece 31.B1, part U: the chord and the contour meet themselves at the same times (deterministic)

`same_iff`: the chord is at the times `t v`, `t w` at the same point exactly when finitely many meetings of the contours of the two forests join `v`
and `w`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Classical

namespace MoT.S31B1

open MoT.For MoT.Zip MoT.Sk28 MoT.S28C1 MoT.S33J1 MoT.S29N1

variable {γ : ℝ} {x : HField × Curve} {t : ℝ≥0 → ℝ≥0} {d : CutData} {φ : Side → Pos → Pos} {T : ℝ → ℝ≥0} {I : ℕ → Set ℝ≥0} {n m : ℕ} {v w : ℝ≥0}

/-- The common contour point of the time `v`. -/
abbrev place (γ : ℝ) (x : HField × Curve) (φ : Side → Pos → Pos) (v : ℝ≥0) : Pos := φ .left (contourPt γ bare (forestOf γ x .left) v)

namespace Times

variable (A : Times γ x t d φ T I) (W : Glue γ x t d φ) (F : Fine γ x)
include A

theorem mem_of (hn : (mid γ (one x) n).isSome) (h0 : yAt γ x φ n v ≠ pt 0) (h1 : yAt γ x φ n v ≠ pole) : v ∈ I n := by
  by_contra hv
  rcases (A.bead n hn).off v hv with h | h
  · exact h0 h.1
  · exact h1 h.1

include W

theorem param (v : ℝ≥0) : ∃ r ∈ Ico (0 : ℝ) 1, T r = t v := by
  have : t v ∈ T '' Ico 0 1 := A.onto ▸ mem_univ _
  exact this

theorem piece (hn : (mid γ (one x) n).isSome) : IsPiece half (wall x.2) (d.piece n) := by
  obtain ⟨⟨l, g, b⟩, hn'⟩ := Option.isSome_iff_exists.1 hn
  exact (W.piece hn').1

omit A in
theorem span (hn : (mid γ (one x) n).isSome) : 0 ≤ x.2.firstIn (d.piece n).U ∧ x.2.firstIn (d.piece n).U < x.2.lastIn (d.piece n).U ∧ x.2.lastIn (d.piece n).U ≤ 1 := by
  obtain ⟨⟨l, g, b⟩, hn'⟩ := Option.isSome_iff_exists.1 hn
  have h1 := (W.shape.through _ (W.piece hn').1).1
  have hne : (x.2.inRegion (d.piece n).U).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp only [Curve.firstIn, Curve.lastIn, h, Real.sInf_empty, Real.sSup_empty, lt_irrefl] at h1
  exact ⟨le_csInf hne fun r hr => hr.1.1, h1, csSup_le hne fun r hr => hr.1.2⟩

theorem mem_iff (hn : (mid γ (one x) n).isSome) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (h : T r = t v) :
    v ∈ I n ↔ r ∈ Ioo (x.2.firstIn (d.piece n).U) (x.2.lastIn (d.piece n).U) := by
  have B := A.bead n hn
  obtain ⟨s0, s1, s2⟩ := span W hn
  constructor
  · intro hv
    have h1 : t v ∈ T '' Ioo (x.2.firstIn (d.piece n).U) (x.2.lastIn (d.piece n).U) := by rw [← B.img]; exact mem_image_of_mem _ hv
    obtain ⟨r', h2, h3⟩ := h1
    rwa [A.mono.injOn hr ⟨s0.trans h2.1.le, h2.2.trans_le s2⟩ (h.trans h3.symm)]
  · intro hr'
    have h1 : t v ∈ t '' I n := by rw [B.img, ← h]; exact mem_image_of_mem _ hr'
    obtain ⟨w, hw, e⟩ := h1
    rwa [← W.time.mono.injective e]

include F

theorem disj (hn : (mid γ (one x) n).isSome) (hm : (mid γ (one x) m).isSome) (hnm : n ≠ m) (h1 : v ∈ I n) (h2 : v ∈ I m) : False := by
  have P := W.pre F.rough
  rcases P.lab_ne hn hm hnm with h | h
  · exact lt_irrefl _ (BeadTimes.before P (A.bead n hn) (A.bead m hm) hn h v h1 v h2)
  · exact lt_irrefl _ (BeadTimes.before P (A.bead m hm) (A.bead n hn) hm h v h2 v h1)

/-- Two times inside no bead have different places. -/
theorem off_place (hv : ∀ n, (mid γ (one x) n).isSome → v ∉ I n) (hw : ∀ n, (mid γ (one x) n).isSome → w ∉ I n) (h : place γ x φ v = place γ x φ w) :
    v = w := by
  have key : ∀ {v w : ℝ≥0}, (∀ n, (mid γ (one x) n).isSome → v ∉ I n) → (∀ n, (mid γ (one x) n).isSome → w ∉ I n) → place γ x φ v = place γ x φ w →
      ¬ v < w := fun {v w} hv hw h hlt => by
    obtain ⟨q, hq, n, hn, hqn⟩ := A.dense v w hlt
    have B := A.bead n hn
    have h1 : yAt γ x φ n v = pt 0 := by
      rcases B.off v (hv n hn) with h | h
      · exact h.1
      · exact absurd (h.2 q hqn) (lt_asymm hq.1)
    have h2 : yAt γ x φ n w = pole := by
      rcases B.off w (hw n hn) with h | h
      · exact absurd (h.2 q hqn) (lt_asymm hq.2)
      · exact h.1
    have h3 : yAt γ x φ n v = yAt γ x φ n w := congrArg (fun p : Pos => p.2.1 n) h
    rw [h1, h2] at h3
    exact OnePoint.coe_ne_infty _ h3
  exact le_antisymm (not_lt.1 (key hw hv h.symm)) (not_lt.1 (key hv hw h))

/-- Two times inside no bead are at different points of the plane. -/
theorem off_point (hv : ∀ n, (mid γ (one x) n).isSome → v ∉ I n) (hw : ∀ n, (mid γ (one x) n).isSome → w ∉ I n)
    (h : (capOf x.2).η (t v) = (capOf x.2).η (t w)) : v = w := by
  have P := W.pre F.rough
  have off : ∀ {v : ℝ≥0} {r : ℝ}, r ∈ Ico (0 : ℝ) 1 → T r = t v → (∀ n, (mid γ (one x) n).isSome → v ∉ I n) →
      ∀ p, IsPiece half (wall x.2) p → r ∉ Ioo (x.2.firstIn p.U) (x.2.lastIn p.U) := fun {v r} hr e hv p hp hr' => by
    obtain ⟨m, h3, -, h4⟩ := W.list.2.2.1 0 0 x.1 (fun _ => x.2) (by simp [one, RawChain.single]) p hp
    have hm := (P.out_some m).1 h3
    exact hv m hm ((A.mem_iff W hm hr e).2 (by rw [h4]; exact hr'))
  have key : ∀ {v w : ℝ≥0}, (∀ n, (mid γ (one x) n).isSome → v ∉ I n) → (∀ n, (mid γ (one x) n).isSome → w ∉ I n) →
      (capOf x.2).η (t v) = (capOf x.2).η (t w) → ¬ v < w := fun {v w} hv hw h hlt => by
    obtain ⟨r, hr, e⟩ := A.param W v
    obtain ⟨r', hr', e'⟩ := A.param W w
    have h1 : r < r' := (A.mono.lt_iff_lt hr hr').1 (by rw [e, e']; exact W.time.mono hlt)
    exact off_ne W.shape hr.1 h1 hr'.2.le (off hr e hv) (off hr' e' hw) (by rw [A.run r hr, A.run r' hr', e, e', h])
  exact le_antisymm (not_lt.1 (key hw hv h.symm)) (not_lt.1 (key hv hw h))

/-- The place is known from its coordinates in the beads. -/
theorem place_ext (h : ∀ n, (mid γ (one x) n).isSome → yAt γ x φ n v = yAt γ x φ n w) : place γ x φ v = place γ x φ w := by
  have P := W.pre F.rough
  obtain ⟨a1, a2, -⟩ := pts_form (P.mem v)
  obtain ⟨b1, b2, -⟩ := pts_form (P.mem w)
  have : (place γ x φ v).2.1 = (place γ x φ w).2.1 := funext fun n => by
    by_cases hn : (mid γ (one x) n).isSome
    · exact h n hn
    · have hn' : ¬ (forget (mid γ (one x)) n).isSome := by rw [forget, RawChain.map]; simpa using hn
      exact (a2 n hn').trans (b2 n hn').symm
  show φ .left _ = φ .left _
  rw [a1, b1]
  exact congrArg (fun f => ((0, f, fun _ _ => pole) : Pos)) this

/-- A time inside a bead with a mark as its place. There is a time inside no bead, with the same place and point. -/
theorem shift_out (hn : (mid γ (one x) n).isSome) (hv : v ∈ I n) {v' : ℝ≥0} {r' : ℝ} (hr' : r' ∈ Ico (0 : ℝ) 1) (e' : T r' = t v')
    (hc : r' = x.2.firstIn (d.piece n).U ∧ yAt γ x φ n v = pt 0 ∨ r' = x.2.lastIn (d.piece n).U ∧ yAt γ x φ n v = pole) :
    (∀ m, (mid γ (one x) m).isSome → v' ∉ I m) ∧ place γ x φ v' = place γ x φ v ∧ (capOf x.2).η (t v') = (capOf x.2).η (t v) := by
  have P := W.pre F.rough
  have B := A.bead n hn
  obtain ⟨r, hr, e⟩ := A.param W v
  have hrn := (A.mem_iff W hn hr e).1 hv
  have hpn := A.piece W hn
  have hrr : r' ∉ Ioo (x.2.firstIn (d.piece n).U) (x.2.lastIn (d.piece n).U) := by
    rcases hc with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact fun h => lt_irrefl _ h.1
    · exact fun h => lt_irrefl _ h.2
  -- the pieces do not overlap
  have hoff : ∀ m, (mid γ (one x) m).isSome → m ≠ n → ∀ y ∈ Icc (x.2.firstIn (d.piece n).U) (x.2.lastIn (d.piece n).U),
      y ∉ Ioo (x.2.firstIn (d.piece m).U) (x.2.lastIn (d.piece m).U) := fun m hm hmn y hy hy' => by
    obtain ⟨s0, s1, s2⟩ := span W hn
    obtain ⟨s0', s1', s2'⟩ := span W hm
    obtain ⟨z, hz1, hz2⟩ := exists_between (show max (x.2.firstIn (d.piece n).U) (x.2.firstIn (d.piece m).U) < min (x.2.lastIn (d.piece n).U) (x.2.lastIn (d.piece m).U) from
      max_lt (lt_min s1 (hy.1.trans_lt hy'.2)) (lt_min (hy'.1.trans_le hy.2) s1'))
    have hz0 : z ∈ Ico (0 : ℝ) 1 := ⟨s0.trans ((le_max_left _ _).trans hz1.le), hz2.trans_le ((min_le_left _ _).trans s2)⟩
    obtain ⟨q, hq⟩ := W.time.cont.surjective W.time.top (by
      rw [show (atBot : Filter ℝ≥0) = pure 0 from OrderBot.atBot_eq ℝ≥0, tendsto_pure_left]
      intro s hs; rw [W.time.zero]; exact hs) (T z)
    exact A.disj W F hn hm hmn.symm ((A.mem_iff W hn hz0 hq.symm).2 ⟨(le_max_left _ _).trans_lt hz1, hz2.trans_le (min_le_left _ _)⟩)
      ((A.mem_iff W hm hz0 hq.symm).2 ⟨(le_max_right _ _).trans_lt hz1, hz2.trans_le (min_le_right _ _)⟩)
  have hrc : r' ∈ Icc (x.2.firstIn (d.piece n).U) (x.2.lastIn (d.piece n).U) := by
    have := (span W hn).2.1.le
    rcases hc with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact ⟨le_rfl, this⟩
    · exact ⟨this, le_rfl⟩
  have hv' : ∀ m, (mid γ (one x) m).isSome → v' ∉ I m := fun m hm h => by
    have h1 := (A.mem_iff W hm hr' e').1 h
    by_cases hmn : m = n
    · subst hmn; exact hrr h1
    · exact hoff m hm hmn r' hrc h1
  refine ⟨hv', A.place_ext W F fun m hm => ?_, ?_⟩
  · by_cases hmn : m = n
    · subst hmn
      rcases hc with ⟨h, h0⟩ | ⟨h, h0⟩
      · rw [h0]
        rcases B.off v' (hv' m hm) with h1 | h1
        · exact h1.1
        · have h2 := W.time.mono (h1.2 v hv)
          rw [← e, ← e', A.mono.lt_iff_lt hr hr', h] at h2
          exact absurd h2 (lt_asymm hrn.1)
      · rw [h0]
        rcases B.off v' (hv' m hm) with h1 | h1
        · have h2 := W.time.mono (h1.2 v hv)
          rw [← e, ← e', A.mono.lt_iff_lt hr' hr, h] at h2
          exact absurd h2 (lt_asymm hrn.2)
        · exact h1.1
    · have C := A.bead m hm
      have hvm : v ∉ I m := fun h => A.disj W F hn hm (Ne.symm hmn) hv h
      obtain ⟨i, hi⟩ := C.ne
      obtain ⟨ri, hri, ei⟩ := A.param W i
      have h3 := (A.mem_iff W hm hri ei).1 hi
      have h4 : ri ∉ Icc (x.2.firstIn (d.piece n).U) (x.2.lastIn (d.piece n).U) := fun h => hoff m hm hmn ri h h3
      have cmp : ∀ {a b : ℝ≥0} {ra rb : ℝ}, ra ∈ Ico (0 : ℝ) 1 → rb ∈ Ico (0 : ℝ) 1 → T ra = t a → T rb = t b → a < b → ra < rb :=
        fun ha hb ea eb hab => (A.mono.lt_iff_lt ha hb).1 (by rw [ea, eb]; exact W.time.mono hab)
      rcases C.off v hvm with h1 | h1 <;> rcases C.off v' (hv' m hm) with h2 | h2
      · exact h2.1.trans h1.1.symm
      · exact absurd ⟨hrn.1.le.trans (cmp hr hri e ei (h1.2 i hi)).le, (cmp hri hr' ei e' (h2.2 i hi)).le.trans hrc.2⟩ h4
      · exact absurd ⟨hrc.1.trans (cmp hr' hri e' ei (h2.2 i hi)).le, (cmp hri hr ei e (h1.2 i hi)).le.trans hrn.2.le⟩ h4
      · exact h2.1.trans h1.1.symm
  · refine pt_inj ?_
    rw [B.val v hv, ← e', ← A.run r' hr']
    rcases hc with ⟨h, h0⟩ | ⟨h, h0⟩
    · rw [h, h0, at_first W.shape hpn, (hpn.2 .left).1.2.1]
    · rw [h, h0, at_last W.shape hpn, (hpn.2 .left).1.2.2]

/-- Every time is in the interior of a bead, or it can be moved out of all beads, without a change of place and point. -/
theorem norm (v : ℝ≥0) : (∃ n, (mid γ (one x) n).isSome ∧ yAt γ x φ n v ≠ pt 0 ∧ yAt γ x φ n v ≠ pole) ∨
    ∃ v', (∀ m, (mid γ (one x) m).isSome → v' ∉ I m) ∧ place γ x φ v' = place γ x φ v ∧ (capOf x.2).η (t v') = (capOf x.2).η (t v) := by
  by_cases h : ∃ n, (mid γ (one x) n).isSome ∧ v ∈ I n
  · obtain ⟨n, hn, hv⟩ := h
    have surj : Function.Surjective t := W.time.cont.surjective W.time.top (by
      rw [show (atBot : Filter ℝ≥0) = pure 0 from OrderBot.atBot_eq ℝ≥0, tendsto_pure_left]
      intro s hs; rw [W.time.zero]; exact hs)
    obtain ⟨s0, s1, s2⟩ := span W hn
    by_cases h0 : yAt γ x φ n v = pt 0
    · obtain ⟨v', hv'⟩ := surj (T (x.2.firstIn (d.piece n).U))
      exact .inr ⟨v', A.shift_out W F hn hv ⟨s0, s1.trans_le s2⟩ hv'.symm (.inl ⟨rfl, h0⟩)⟩
    by_cases h1 : yAt γ x φ n v = pole
    · have h2 : x.2.lastIn (d.piece n).U < 1 := lt_of_le_of_ne s2 fun h => by
        have hpn := A.piece W hn
        have h3 := at_last W.shape hpn
        have h4 := (A.bead n hn).val v hv
        rw [h1, (hpn.2 .left).1.2.2, ← h3, h] at h4
        have h5 : x.2.run 1 = pole := (ends_of_drives W.drives).2
        rw [h5] at h4
        exact OnePoint.coe_ne_infty _ h4
      obtain ⟨v', hv'⟩ := surj (T (x.2.lastIn (d.piece n).U))
      exact .inr ⟨v', A.shift_out W F hn hv ⟨s0.trans s1.le, h2⟩ hv'.symm (.inr ⟨rfl, h1⟩)⟩
    · exact .inl ⟨n, hn, h0, h1⟩
  · push Not at h
    exact .inr ⟨v, h, rfl, rfl⟩

/-- **The same place, the same point.** -/
theorem point_of_place (h : place γ x φ v = place γ x φ w) : (capOf x.2).η (t v) = (capOf x.2).η (t w) := by
  have hy : ∀ n, yAt γ x φ n v = yAt γ x φ n w := fun n => congrArg (fun p : Pos => p.2.1 n) h
  have inner : ∀ {v w : ℝ≥0}, (∀ n, yAt γ x φ n v = yAt γ x φ n w) → (∃ n, (mid γ (one x) n).isSome ∧ yAt γ x φ n v ≠ pt 0 ∧ yAt γ x φ n v ≠ pole) →
      (capOf x.2).η (t v) = (capOf x.2).η (t w) := fun {v w} hy ⟨n, hn, h0, h1⟩ => by
    refine pt_inj ?_
    rw [(A.bead n hn).val v (A.mem_of hn h0 h1), (A.bead n hn).val w (A.mem_of hn (hy n ▸ h0) (hy n ▸ h1)), hy]
  rcases A.norm W F v with h1 | ⟨v', a1, a2, a3⟩
  · exact inner hy h1
  rcases A.norm W F w with h1 | ⟨w', b1, b2, b3⟩
  · exact (inner (fun n => (hy n).symm) h1).symm
  rw [← a3, ← b3, A.off_place W F a1 b1 (a2.trans (h.trans b2.symm))]

end Times

open Times in
/-- **The chord and the contour meet themselves at the same times.** -/
theorem same_iff (W : Glue γ x t d φ) (F : Fine γ x) : (capOf x.2).η (t v) = (capOf x.2).η (t w) ↔ Relation.EqvGen (SameVisit (forestOf γ x)) v w := by
  obtain ⟨T, I, A⟩ := exists_times W F
  constructor
  · intro h
    rcases A.norm W F v with ⟨n, hn, h0, h1⟩ | ⟨v', a1, a2, a3⟩
    · exact W.inj F.rough F.dense hn h0 h1 h.symm
    rcases A.norm W F w with ⟨n, hn, h0, h1⟩ | ⟨w', b1, b2, b3⟩
    · exact .symm _ _ (W.inj F.rough F.dense hn h0 h1 h)
    have e := A.off_point W F a1 b1 (a3.trans (h.trans b3.symm))
    exact site_same W.weld (a2.symm.trans ((congrArg _ e).trans b2))
  · intro h
    refine A.point_of_place W F ?_
    induction h with
    | rel v w h =>
      obtain ⟨s, h⟩ := h
      show φ .left _ = φ .left _
      rw [← W.both v s, ← W.both w s, h]
    | refl v => rfl
    | symm v w _ h => exact h.symm
    | trans v w z _ _ h h' => exact h.trans h'

end MoT.S31B1
