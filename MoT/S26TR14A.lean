import MoT.Pf.S21_H4Def

/-!
# 26.Tr14, part A: the links of two times at a good level (deterministic)

`X`, `Y` are the two coordinates of a path on the line. A level `c` is *bad* if at some time `t` with `X t = c` the coordinate `X` stays at or
above `c` on one side and `Y` stays at or above `Y t` on one side (the same or the other), or if `c` is the value of a local minimum of `X`.
At a good level the last passage `r` before `b` and the first passage `τ` after `b` are linked to each other and to no other time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint MeasureTheory

namespace MoT.S26TR14

open MoT.Sfc MoT.Pf.S21_H4

/-- Values of local minima. -/
def minVals (X : ℝ → ℝ) : Set ℝ := {c | ∃ p t q : ℝ, p < t ∧ t < q ∧ X t = c ∧ ∀ u ∈ Icc p q, c ≤ X u}

theorem minVals_countable (X : ℝ → ℝ) : (minVals X).Countable := by
  refine (countable_range fun r : ℚ × ℚ => sInf (X '' Icc (r.1 : ℝ) r.2)).mono ?_
  rintro c ⟨p, t, q, hpt, htq, hc, h⟩
  obtain ⟨p', h1, h2⟩ := exists_rat_btwn hpt
  obtain ⟨q', h3, h4⟩ := exists_rat_btwn htq
  refine ⟨(p', q'), ?_⟩
  have : IsLeast (X '' Icc (p' : ℝ) q') c := by
    refine ⟨⟨t, ⟨h2.le, h3.le⟩, hc⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact h u ⟨h1.le.trans hu.1, hu.2.trans h4.le⟩
  exact this.csInf_eq

/-- Levels of times with one-sided minima of both coordinates. -/
def Bad (X Y : ℝ → ℝ) : Set ℝ :=
  {c | ∃ t q p : ℝ, q ≠ t ∧ p ≠ t ∧ X t = c ∧ (∀ u ∈ uIcc t q, X t ≤ X u) ∧ ∀ u ∈ uIcc t p, Y t ≤ Y u}

variable {z : C(ℝ, ℝ × ℝ)} {j : Side} {r b τ c : ℝ}

/-- The two passages at a good level. -/
structure Passages (z : ℝ → ℝ × ℝ) (j : Side) (r b τ c : ℝ) : Prop where
  lt : r < b
  lt' : b < τ
  left : coord j (z r) = c
  right : coord j (z τ) = c
  above : ∀ u ∈ Ioc r b, c < coord j (z u)
  above' : ∀ u ∈ Icc b τ, c ≤ coord j (z u)
  good : c ∉ minVals fun u => coord j (z u)
  good' : c ∉ Bad (fun u => coord j (z u)) fun u => coord j.opp (z u)

theorem Passages.ge (H : Passages z j r b τ c) {u : ℝ} (hu : u ∈ Icc r τ) : c ≤ coord j (z u) := by
  rcases hu.1.eq_or_lt with h | h
  · exact h ▸ H.left.ge
  · rcases le_total u b with h1 | h1
    · exact (H.above u ⟨h, h1⟩).le
    · exact H.above' u ⟨h1, hu.2⟩

/-- One link from one of the two times leads to one of the two times. -/
theorem Passages.link (H : Passages z j r b τ c) {s t : ℝ} (hs : s = r ∨ s = τ) (h : (s, t) ∈ link z univ) : t = r ∨ t = τ := by
  obtain ⟨-, -, i, h1, h2⟩ := h
  have hrτ : r < τ := H.lt.trans H.lt'
  dsimp only at h1 h2
  by_cases hij : i = j
  · subst hij
    have hc : coord i (z s) = c := by rcases hs with rfl | rfl; exacts [H.left, H.right]
    rw [hc] at h1 h2
    by_contra hn
    push Not at hn
    rcases lt_trichotomy t r with h3 | h3 | h3
    · -- `r` is a local minimum
      refine H.good ⟨t, r, b, h3, H.lt, H.left, fun u hu => ?_⟩
      rcases le_total u r with h4 | h4
      · refine h2 u ?_
        rw [uIcc_comm]
        refine Icc_subset_uIcc ⟨hu.1, h4.trans ?_⟩
        rcases hs with rfl | rfl; exacts [le_rfl, hrτ.le]
      · exact H.ge ⟨h4, hu.2.trans H.lt'.le⟩
    · exact hn.1 h3
    · rcases lt_trichotomy t τ with h4 | h4 | h4
      · exact H.good ⟨r, t, τ, h3, h4, h1.symm, fun u hu => H.ge hu⟩
      · exact hn.2 h4
      · refine H.good ⟨b, τ, t, H.lt', h4, H.right, fun u hu => ?_⟩
        rcases le_total u τ with h5 | h5
        · exact H.above' u ⟨hu.1, h5⟩
        · refine h2 u (Icc_subset_uIcc ⟨le_trans ?_ h5, hu.2⟩)
          rcases hs with rfl | rfl; exacts [hrτ.le, le_rfl]
  · have hi : i = j.opp := by cases i <;> cases j <;> simp_all [Side.opp]
    subst hi
    by_contra hn
    have hts : t ≠ s := by rintro rfl; exact hn hs
    refine H.good' ?_
    rcases hs with rfl | rfl
    · refine ⟨s, b, t, H.lt.ne', hts, H.left, fun u hu => ?_, h2⟩
      rw [uIcc_of_le H.lt.le] at hu
      exact H.left.le.trans (H.ge ⟨hu.1, hu.2.trans H.lt'.le⟩)
    · refine ⟨s, b, t, H.lt'.ne, hts, H.right, fun u hu => ?_, h2⟩
      rw [uIcc_of_ge H.lt'.le] at hu
      exact H.right.le.trans (H.above' u hu)

/-- **The class of a good level has two times.** -/
theorem Passages.linkRel (H : Passages z j r b τ c) (t : ℝ) : (r, t) ∈ linkRel z univ ↔ t = r ∨ t = τ := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := mem_iUnion.1 h
    clear h
    induction n generalizing t with
    | zero => exact Or.inl hn.2.symm
    | succ n ih =>
      rcases hn with hn | ⟨s, h1, h2⟩
      · exact ih t hn
      · exact H.link (ih s h1) h2
  · rintro (rfl | rfl)
    · exact mem_iUnion.2 ⟨0, mem_univ _, rfl⟩
    · refine mem_iUnion.2 ⟨1, Or.inr ⟨r, ⟨mem_univ _, rfl⟩, mem_univ _, mem_univ _, j, ?_, fun u hu => ?_⟩⟩
      · exact H.left.trans H.right.symm
      · dsimp only at hu ⊢
        rw [uIcc_of_le (H.lt.trans H.lt').le] at hu
        exact H.left.le.trans (H.ge hu)

end MoT.S26TR14
