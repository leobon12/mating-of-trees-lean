import MoT.S29N1D
import MoT.S33J1C

/-!
# Piece 29.N1, part E: the beads in order, and a time change (deterministic)

`yAt_bead`: a contour point in the interior of a bead is in no other bead. `beads`: the intervals of all beads, in the same order in contour time and in
capacity time, both families dense. `exists_time`: the time change.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal

namespace MoT.S29N1

open MoT.For MoT.Zip MoT.Sk28 MoT.S28C1 MoT.S33J1

variable {γ : ℝ} {x : HField × Curve} {d : CutData} {φ : Side → Pos → Pos}

/-- The times on the contour of a point. -/
def times (F : (s : Side) → Forest γ s) (a : Side × Pos) : Set ℝ≥0 := {u | ∃ u', a.2 = contourPt γ bare (F a.1) u' ∧ Relation.EqvGen (SameVisit F) u' u}

theorem times_eq {F : (s : Side) → Forest γ s} {a c : Side × Pos} (h : Relation.EqvGen (EqualTime F) a c) : times F a = times F c := by
  induction h with
  | rel a c h =>
    obtain ⟨v, rfl, rfl⟩ := h
    have key : ∀ s, times F (s, contourPt γ bare (F s) v) = {u | Relation.EqvGen (SameVisit F) v u} := fun s => by
      ext u; constructor
      · rintro ⟨u', h1, h2⟩; exact .trans _ _ _ (.rel _ _ ⟨s, h1⟩) h2
      · intro h; exact ⟨v, rfl, h⟩
    rw [key .left, key .right]
  | refl a => rfl
  | symm a c _ ih => exact ih.symm
  | trans a c e _ _ ih1 ih2 => exact ih1.trans ih2

/-- Two times with one glued contour point are joined by finitely many steps in the two forests. -/
theorem Pre.same (W : Pre γ x d φ) {q q' : ℝ≥0} {s s' : Side} (h : φ s (contourPt γ bare (forestOf γ x s) q) = φ s' (contourPt γ bare (forestOf γ x s') q')) :
    Relation.EqvGen (SameVisit (forestOf γ x)) q q' := by
  have h1 := times_eq ((W.weld.fibres (s, contourPt γ bare (forestOf γ x s) q) (s', contourPt γ bare (forestOf γ x s') q') (contour_mem _ q) (contour_mem _ q')).1 h)
  have h2 : q ∈ times (forestOf γ x) (s, contourPt γ bare (forestOf γ x s) q) := ⟨q, rfl, .refl _⟩
  rw [h1] at h2
  obtain ⟨u', h3, h4⟩ := h2
  exact .trans _ _ _ (.symm _ _ h4) (.symm _ _ (.rel _ _ ⟨s', h3⟩))

/-- The form of a point of the closed chain. -/
theorem pts_form {r : RawChain HField} {w : Pos} (h : w ∈ pts γ r (noForest γ)) :
    w = (0, w.2.1, fun _ _ => pole) ∧ (∀ j, ¬ (r j).isSome → w.2.1 j = pt 0) ∧
      ((∃ i, ∃ q, w = beadPt r i q) ∨ ∀ j, w.2.1 j = pt 0 ∨ w.2.1 j = pole) := by
  rcases h with rfl | ((⟨i, z, hi, -, rfl⟩ | ⟨S, -, rfl⟩) | ⟨s, G, t, hs, -⟩) | ⟨s, G, v, z, hs, -⟩
  · exact ⟨rfl, fun _ _ => rfl, .inr fun _ => .inl rfl⟩
  · refine ⟨rfl, fun j hj => ?_, .inl ⟨i, _, rfl⟩⟩
    have : j ≠ i := fun h => hj (h ▸ hi)
    simp [beadPt, this, hj]
  · refine ⟨rfl, fun j hj => by simp [cutPt, hj], .inr fun j => ?_⟩
    simp only [cutPt]; split_ifs <;> simp
  · exact absurd hs (by simp [noForest])
  · exact absurd hs (by simp [noForest])

theorem Pre.mem (W : Pre γ x d φ) (q : ℝ≥0) : φ .left (contourPt γ bare (forestOf γ x .left) q) ∈ pts γ (forget (mid γ (one x))) (noForest γ) :=
  W.weld.maps .left (contour_mem _ q)

theorem Pre.yAt_bead (W : Pre γ x d φ) {n : ℕ} {q : ℝ≥0} (h0 : yAt γ x φ n q ≠ pt 0) (h1 : yAt γ x φ n q ≠ pole) :
    φ .left (contourPt γ bare (forestOf γ x .left) q) = beadPt (forget (mid γ (one x))) n (yAt γ x φ n q) := by
  obtain ⟨-, -, ⟨i, w, h⟩ | h⟩ := pts_form (W.mem q)
  · have h2 : yAt γ x φ n q = (beadPt (forget (mid γ (one x))) i w).2.1 n := by rw [← h]; rfl
    by_cases hi : n = i
    · subst hi
      have : yAt γ x φ n q = w := by rw [h2]; simp [beadPt]
      rw [this]; exact h
    · exfalso
      simp only [beadPt, ite_eq_right hi] at h2
      split_ifs at h2
      · exact h1 h2
      · exact h0 h2
  · exact absurd (h n) (not_or.2 ⟨h0, h1⟩)

theorem Pre.yAt_other (W : Pre γ x d φ) {n m : ℕ} (hmn : m ≠ n) {q : ℝ≥0} (h0 : yAt γ x φ n q ≠ pt 0) (h1 : yAt γ x φ n q ≠ pole) :
    yAt γ x φ m q = if (forget (mid γ (one x)) m).isSome ∧ lab (forget (mid γ (one x))) m < lab (forget (mid γ (one x))) n then pole else pt 0 := by
  have h2 := congrArg (fun p : Pos => p.2.1 m) (W.yAt_bead h0 h1)
  simp only [beadPt, ite_eq_right hmn] at h2
  exact h2

theorem Pre.out_some (W : Pre γ x d φ) (n : ℕ) : (d.out n).isSome ↔ (mid γ (one x) n).isSome := by
  rw [← W.out, forget, RawChain.map]; simp

/-- **The pieces in order.** -/
theorem Pre.order (W : Pre γ x d φ) {T : ℝ → ℝ≥0} (T1 : StrictMonoOn T (Ico 0 1)) {n m : ℕ} (hn : (mid γ (one x) n).isSome) (hm : (mid γ (one x) m).isSome)
    (hnm : lab (forget (mid γ (one x))) n < lab (forget (mid γ (one x))) m) :
    ∀ a ∈ T '' Ioo (x.2.firstIn (d.piece n).U) (x.2.lastIn (d.piece n).U), ∀ b ∈ T '' Ioo (x.2.firstIn (d.piece m).U) (x.2.lastIn (d.piece m).U), a < b := by
  obtain ⟨⟨l, g, b⟩, hn'⟩ := Option.isSome_iff_exists.1 hn
  obtain ⟨⟨l', g', b'⟩, hm'⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨hp, -⟩ := W.piece hn'
  obtain ⟨hp', -⟩ := W.piece hm'
  have h0 : ∀ k, (mid γ (one x) k).isSome → d.idx k = 0 := fun k hk => by
    obtain ⟨⟨l1, g1⟩, h1⟩ := Option.isSome_iff_exists.1 ((W.out_some k).2 hk)
    obtain ⟨_, _, _, h2, -⟩ := W.list.1 k l1 g1 h1
    exact (one_some h2).1
  have hU : (d.piece n).U ≠ (d.piece m).U := fun h => by
    have := W.list.2.1 n m ((W.out_some n).2 hn) ((W.out_some m).2 hm) ((h0 n hn).trans (h0 m hm).symm) h
    rw [this] at hnm; exact lt_irrefl _ hnm
  have hlab := W.list.2.2.2 n m ((W.out_some n).2 hn) ((W.out_some m).2 hm)
  rw [h0 n hn, h0 m hm, ← W.out] at hlab
  have ha : (d.piece n).a .left < (d.piece m).a .left := by simpa using hlab.1 hnm
  have hmem : ∀ {k}, (mid γ (one x) k).isSome → ∀ r ∈ Ioo (x.2.firstIn (d.piece k).U) (x.2.lastIn (d.piece k).U), r ∈ Ico (0 : ℝ) 1 := fun {k} hk r hr => by
    have hne : (x.2.inRegion (d.piece k).U).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      have := hr.1.trans hr.2
      simp only [Curve.firstIn, Curve.lastIn, h, Real.sInf_empty, Real.sSup_empty, lt_irrefl] at this
    exact ⟨(le_csInf hne fun r hr => hr.1.1).trans hr.1.le, hr.2.trans_le (csSup_le hne fun r hr => hr.1.2)⟩
  rintro _ ⟨r, hr, rfl⟩ _ ⟨r', hr', rfl⟩
  refine T1 (hmem hn r hr) (hmem hm r' hr') ?_
  rcases W.shape.ordered _ _ hp hp' hU with h | h
  · exact hr.2.trans_le (h.1.trans hr'.1.le)
  · exact absurd ((hp'.2 .left).2.2.1.trans_le (h.2 .left)) (lt_asymm ha)

/-- Two beads have different labels. -/
theorem Pre.lab_ne (W : Pre γ x d φ) {n m : ℕ} (hn : (mid γ (one x) n).isSome) (hm : (mid γ (one x) m).isSome) (h : n ≠ m) :
    lab (forget (mid γ (one x))) n < lab (forget (mid γ (one x))) m ∨ lab (forget (mid γ (one x))) m < lab (forget (mid γ (one x))) n := by
  obtain ⟨⟨l, g, b⟩, hn'⟩ := Option.isSome_iff_exists.1 hn
  obtain ⟨⟨l', g', b'⟩, hm'⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨hp, -⟩ := W.piece hn'
  obtain ⟨hp', -⟩ := W.piece hm'
  have h0 : ∀ k, (mid γ (one x) k).isSome → d.idx k = 0 := fun k hk => by
    obtain ⟨⟨l1, g1⟩, h1⟩ := Option.isSome_iff_exists.1 ((W.out_some k).2 hk)
    obtain ⟨_, _, _, h2, -⟩ := W.list.1 k l1 g1 h1
    exact (one_some h2).1
  have hU : (d.piece n).U ≠ (d.piece m).U := fun e =>
    h (W.list.2.1 n m ((W.out_some n).2 hn) ((W.out_some m).2 hm) ((h0 n hn).trans (h0 m hm).symm) e)
  have h1 := W.list.2.2.2 n m ((W.out_some n).2 hn) ((W.out_some m).2 hm)
  have h2 := W.list.2.2.2 m n ((W.out_some m).2 hm) ((W.out_some n).2 hn)
  rw [h0 n hn, h0 m hm, ← W.out] at h1 h2
  rcases W.shape.ordered _ _ hp hp' hU with k | k
  · exact .inl (h1.2 (.inr ⟨rfl, (hp.2 .left).2.2.1.trans_le (k.2 .left)⟩))
  · exact .inr (h2.2 (.inr ⟨rfl, (hp'.2 .left).2.2.1.trans_le (k.2 .left)⟩))

/-- Close behind a time of the bead there are times where the contour is in the interior of the bead. -/
theorem BeadTimes.near {F : SphereMap} {n : ℕ} {I J : Set ℝ≥0} {f : ℝ≥0 → ℝ≥0} (B : BeadTimes γ x φ F n I J f) {O : Set ℝ≥0} (hO : IsOpen O) {q : ℝ≥0}
    (hq : q ∈ I) (hq' : q ∈ O) : ∃ q' ∈ I ∩ O, q < q' ∧ yAt γ x φ n q' ≠ pt 0 ∧ yAt γ x φ n q' ≠ pole := by
  obtain ⟨w, hw, hw'⟩ := exists_Ico_subset_of_mem_nhds ((B.op.inter hO).mem_nhds ⟨hq, hq'⟩) ⟨q + 1, lt_add_one q⟩
  obtain ⟨w', h1, h2⟩ := exists_between hw
  obtain ⟨q', h3, h4⟩ := B.mark q hq w' (hw' ⟨h1.le, h2⟩).1 h1
  exact ⟨q', hw' ⟨h3.1.le, h3.2.trans h2⟩, h3.1, h4⟩

/-- **The beads in contour time.** -/
theorem BeadTimes.before (W : Pre γ x d φ) {F F' : SphereMap} {n m : ℕ} {I J I' J' : Set ℝ≥0} {f f' : ℝ≥0 → ℝ≥0} (B : BeadTimes γ x φ F n I J f)
    (B' : BeadTimes γ x φ F' m I' J' f') (hn : (mid γ (one x) n).isSome)
    (hnm : lab (forget (mid γ (one x))) n < lab (forget (mid γ (one x))) m) : ∀ i ∈ I, ∀ j ∈ I', i < j := by
  intro i hi j hj
  by_contra hji
  rw [not_lt] at hji
  have hne : n ≠ m := fun h => lt_irrefl _ (h ▸ hnm)
  have hs : (forget (mid γ (one x)) n).isSome := by rw [forget, RawChain.map]; simpa using hn
  obtain ⟨i', h1, h2, -⟩ := B.near isOpen_univ hi (mem_univ _)
  obtain ⟨j', h3, h4, h5, h6⟩ := B'.near isOpen_Iio hj (show j < i' from hji.trans_lt h2)
  have h7 : yAt γ x φ n j' = pole := by rw [W.yAt_other hne h5 h6, ite_eq_left ⟨hs, hnm⟩]
  have h8 : j' ∈ I := by
    by_contra h
    rcases B.off j' h with h | h
    · exact OnePoint.coe_ne_infty _ (h.1.symm.trans h7)
    · exact lt_asymm (h.2 i' h1.1) h3.2
  have hOp : IsOpen {q | yAt γ x φ m q ≠ pt 0} := isOpen_compl_singleton.preimage B'.cont
  obtain ⟨q, h9, -, h10, h11⟩ := B.near hOp h8 h5
  refine h9.2 ?_
  rw [W.yAt_other hne.symm h10 h11, ite_eq_right fun h => lt_asymm h.2 hnm]

end MoT.S29N1
