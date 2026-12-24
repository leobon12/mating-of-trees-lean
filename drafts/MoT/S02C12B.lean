import MoT.Pf.S02_C4
import MoT.Pf.S02_C7
import Mathlib.Topology.MetricSpace.Perfect

/-!
# Lemma 2.5 (2.C12), part B: path by path

`w` is a continuous path in the plane. If the set of its simultaneous running minima has no isolated point, and the minima of
each coordinate over disjoint intervals with ends in a dense sequence differ, then every open interval with a simultaneous
running minimum contains a strict one (`exists_strict`): there are uncountably many, and only countably many are not strict.
Read backwards from a time `q`, strict ones are the ancestors of `q` (`exists_anc_right`).
-/

set_option autoImplicit false
noncomputable section

namespace MoT.S02C12

open Set Filter Topology
open scoped NNReal ENNReal
open MoT.Lev MoT.Pf.S02_C7

local notation "dd" => TopologicalSpace.denseSeq ℝ≥0

/-- The minima of `f` over `[0,b]` and `[c,d]`, `b < c`, differ, for `b, c, d` in the dense sequence. -/
def MinNe (f : ℝ≥0 → ℝ) : Prop :=
  ∀ i j k : ℕ, dd i < dd j → dd j ≤ dd k → sInf (f '' Icc 0 (dd i)) ≠ sInf (f '' Icc (dd j) (dd k))

/-- The running minima which are not strict. -/
def ties (f : ℝ≥0 → ℝ) : Set ℝ≥0 := {u | (∀ s ≤ u, f u ≤ f s) ∧ ∃ v < u, f v = f u}

lemma sInf_eq_of_mem {f : ℝ≥0 → ℝ} {a b v u : ℝ≥0} (hu : ∀ s ≤ u, f u ≤ f s) (hv : v ∈ Icc a b) (hb : b ≤ u)
    (e : f v = f u) : sInf (f '' Icc a b) = f u := by
  refine IsLeast.csInf_eq ⟨⟨v, hv, e⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hu x (hx.2.trans hb)

/-- Ties are countable: each has its own level, and the level is the minimum over some `[0,b]`. -/
lemma countable_ties {f : ℝ≥0 → ℝ} (h : MinNe f) : (ties f).Countable := by
  have hd := TopologicalSpace.denseRange_denseSeq ℝ≥0
  have hinj : InjOn f (ties f) := by
    have key : ∀ u ∈ ties f, ∀ u' ∈ ties f, f u = f u' → ¬ u < u' := by
      rintro u ⟨hu, v, hv, hvu⟩ u' ⟨hu', -⟩ e hlt
      obtain ⟨_, ⟨i, rfl⟩, hi1, hi2⟩ := hd.exists_between hv
      obtain ⟨_, ⟨j, rfl⟩, hj1, hj2⟩ := hd.exists_between hi2
      obtain ⟨_, ⟨k, rfl⟩, hk1, hk2⟩ := hd.exists_between hlt
      refine h i j k hj1 (hj2.trans hk1).le ?_
      rw [sInf_eq_of_mem hu' ⟨zero_le, hi1.le⟩ (hi2.trans hlt).le (hvu.trans e),
        sInf_eq_of_mem hu' ⟨hj2.le, hk1.le⟩ hk2.le e]
    intro u hu u' hu' e
    rcases lt_trichotomy u u' with h1 | h1 | h1
    · exact absurd h1 (key u hu u' hu' e)
    · exact h1
    · exact absurd h1 (key u' hu' u hu e.symm)
  refine countable_of_injective_of_countable_image hinj ?_
  refine (countable_range fun i : ℕ => sInf (f '' Icc 0 (dd i))).mono ?_
  rintro _ ⟨u, ⟨hu, v, hv, hvu⟩, rfl⟩
  obtain ⟨_, ⟨i, rfl⟩, hi1, hi2⟩ := hd.exists_between hv
  exact ⟨i, sInf_eq_of_mem hu ⟨zero_le, hi1.le⟩ hi2.le hvu⟩

/-- The set of simultaneous running minima has no isolated point (the form of `Pf.S02_C7.simMin_no_isolated`). -/
def NoIso (w : ℝ≥0 → ℝ × ℝ) : Prop :=
  ∀ t ∈ simMin w, ∀ ε : ℝ≥0, 0 < ε → ∃ u ∈ simMin w, u ≠ t ∧ u < t + ε ∧ t < u + ε

lemma preperfect_of_noIso {w : ℝ≥0 → ℝ × ℝ} (h : NoIso w) : Preperfect (simMin w) := by
  intro t ht
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨u, hu, hne, h1, h2⟩ := h t ht ⟨δ, hδ.le⟩ hδ
  refine ⟨u, ⟨hball ?_, hu⟩, hne⟩
  have h1' : (u : ℝ) < t + δ := by exact_mod_cast h1
  have h2' : (t : ℝ) < u + δ := by exact_mod_cast h2
  rw [Metric.mem_ball, NNReal.dist_eq, abs_lt]
  constructor <;> linarith

/-- An open interval with a simultaneous running minimum contains a strict one. -/
theorem exists_strict {w : ℝ≥0 → ℝ × ℝ} (hw : Continuous w) (h : NoIso w) (h1 : MinNe fun t => (w t).1)
    (h2 : MinNe fun t => (w t).2) {a b : ℝ≥0} (hne : (simMin w ∩ Ioo a b).Nonempty) :
    ∃ u ∈ Ioo a b, ∀ v < u, (w u).1 < (w v).1 ∧ (w u).2 < (w v).2 := by
  by_contra hcon
  push Not at hcon
  have hsub : Ioo a b ∩ simMin w ⊆ (ties fun t => (w t).1) ∪ (ties fun t => (w t).2) := by
    rintro u ⟨hu, hS⟩
    obtain ⟨v, hv, hvu⟩ := hcon u hu
    have h3 := hS v hv.le
    rcases h3.1.lt_or_eq with h4 | h4
    · exact Or.inr ⟨fun s hs => (hS s hs).2, v, hv, le_antisymm (hvu h4) h3.2⟩
    · exact Or.inl ⟨fun s hs => (hS s hs).1, v, hv, h4.symm⟩
  have hP : Perfect (closure (Ioo a b ∩ simMin w)) := ((preperfect_of_noIso h).open_inter isOpen_Ioo).perfect_closure
  have hcl : closure (Ioo a b ∩ simMin w) ⊆ (Ioo a b ∩ simMin w) ∪ {a, b} := by
    intro x hx
    have hx1 : x ∈ Icc a b := closure_minimal (inter_subset_left.trans Ioo_subset_Icc_self) isClosed_Icc hx
    have hx2 : x ∈ simMin w := closure_minimal inter_subset_right (isClosed_simMin hw) hx
    rcases hx1.1.eq_or_lt with e | e
    · exact Or.inr (Or.inl e.symm)
    rcases hx1.2.eq_or_lt with e' | e'
    · exact Or.inr (Or.inr e')
    · exact Or.inl ⟨⟨e, e'⟩, hx2⟩
  have hc : (closure (Ioo a b ∩ simMin w)).Countable :=
    ((((countable_ties h1).union (countable_ties h2)).mono hsub).union (toFinite _).countable).mono hcl
  obtain ⟨f, hf, -, hinj⟩ := hP.exists_nat_bool_injection (by
    rw [closure_nonempty_iff, inter_comm]; exact hne)
  have hr : (range f).Countable := hc.mono hf
  have : Countable (ℕ → Bool) := by
    have := hr.to_subtype
    exact (rangeFactorization_injective.2 hinj).countable
  have h3 := Cardinal.mk_le_aleph0 (α := ℕ → Bool)
  rw [Cardinal.mk_arrow] at h3
  simp only [Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_id,] at h3
  exact not_lt.2 h3 (Cardinal.cantor _)

/-- Read backwards from `q`: a time `s > 0` which is ancestor free and an ancestor of `q` is a limit from the right of
ancestors of `q`. -/
theorem exists_anc_right {z w : ℝ≥0 → ℝ × ℝ} {q : ℝ≥0} (hw : Continuous w) (hzw : ∀ u ≤ q, w u = z (q - u) - z q)
    (h : (∀ t ∈ simMin w, t = 0) ∨ NoIso w ∧ (MinNe fun t => (w t).1) ∧ MinNe fun t => (w t).2)
    {s : ℝ≥0} (hs0 : 0 < s) (hsF : s ∈ ancFree z) (hsq : IsAnc z s q) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ r, s < r ∧ r < s + ε ∧ IsAnc z r q := by
  have hlt : ∀ u v, u ≤ q → v ≤ q →
      (((w u).1 < (w v).1 ∧ (w u).2 < (w v).2) ↔ ((z (q - u)).1 < (z (q - v)).1 ∧ (z (q - u)).2 < (z (q - v)).2)) := by
    intro u v hu hv
    rw [hzw u hu, hzw v hv]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_lt_sub_iff_right]
  -- strict records of `w` are ancestors of `q`
  have hanc : ∀ u, 0 < u → u ≤ q → (∀ v < u, (w u).1 < (w v).1 ∧ (w u).2 < (w v).2) → IsAnc z (q - u) q := by
    intro u hu0 huq hu
    refine ⟨tsub_lt_self (hu0.trans_le huq) hu0, fun r hr => ?_⟩
    have h1 : q - r < u := by
      rw [tsub_lt_iff_left hr.2]
      exact (tsub_lt_iff_right huq).1 hr.1
    have h2 := (hlt u (q - r) huq tsub_le_self).1 (hu _ h1)
    rwa [tsub_tsub_cancel_of_le hr.2] at h2
  have hsq' : s < q := hsq.1
  have hu0q : q - s ≤ q := tsub_le_self
  have hu0 : 0 < q - s := tsub_pos_of_lt hsq'
  have hmem : q - s ∈ simMin w := by
    intro v hv
    rcases hv.eq_or_lt with rfl | hv
    · exact ⟨le_rfl, le_rfl⟩
    have h1 : s < q - v := lt_tsub_comm.1 hv
    have h2 := hsq.2 (q - v) ⟨h1, tsub_le_self⟩
    have h3 := (hlt (q - s) v hu0q (hv.le.trans hu0q)).2 (by rwa [tsub_tsub_cancel_of_le hsq'.le])
    exact ⟨h3.1.le, h3.2.le⟩
  rcases h with h | ⟨h, h1, h2⟩
  · exact absurd (h _ hmem) hu0.ne'
  set e : ℝ≥0 := min (min ε s) (q - s) with he
  have he0 : 0 < e := lt_min (lt_min hε hs0) hu0
  obtain ⟨u₁, hu₁, hne, hlt1, hlt2⟩ := h _ hmem e he0
  rcases lt_or_gt_of_ne hne with hl | hl
  · have h3 : q - s - e < u₁ := by
      exact (tsub_lt_iff_right (min_le_right _ _)).2 hlt2
    obtain ⟨u, hu, hstr⟩ := exists_strict hw h h1 h2 (a := q - s - e) (b := q - s) ⟨u₁, hu₁, h3, hl⟩
    have huq : u < q := hu.2.trans_le hu0q
    refine ⟨q - u, lt_tsub_comm.1 hu.2, ?_, hanc u (zero_le.trans_lt hu.1) huq.le hstr⟩
    have h5 : q < s + e + u := by
      have := hu.1
      rw [tsub_tsub] at this
      exact lt_add_of_tsub_lt_left this
    exact (tsub_lt_iff_right huq.le).2 (h5.trans_le (by gcongr; exact (min_le_left _ _).trans (min_le_left _ _)))
  · obtain ⟨u, hu, hstr⟩ := exists_strict hw h h1 h2 (a := q - s) (b := q - s + e) ⟨u₁, hu₁, hl, hlt1⟩
    have huq : u < q := by
      refine hu.2.trans_le ((add_le_add_right ((min_le_left _ _).trans (min_le_right ε s)) _).trans_eq (tsub_add_cancel_of_le hsq'.le))
    have h3 := hanc u (hu0.trans hu.1) huq.le hstr
    have h4 : q - u < s := (tsub_lt_iff_right huq.le).2 (lt_add_of_tsub_lt_left hu.1)
    exact absurd (MoT.Pf.S02_C4.isAnc_restrict h3 h4 hsq'.le) (hsF _ (tsub_pos_of_lt huq))

end MoT.S02C12
