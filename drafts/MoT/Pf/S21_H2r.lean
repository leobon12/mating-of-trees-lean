import Mathlib

/-!
# 21.H2, the records of a continuous function

`y` continuous, `y 0 = 0`, not bounded below after any time. A record of level `l` is a time `τ ≥ 0` with `y τ = -l` and
`y ≥ -l` before. The first and the last of them, their order in the level, and the limits of the first one in the level.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace MoT.Pf.S21_H2

def Rec (y : ℝ → ℝ) (l τ : ℝ) : Prop := 0 ≤ τ ∧ (∀ s ∈ Icc 0 τ, -l ≤ y s) ∧ y τ = -l

def first (y : ℝ → ℝ) (l : ℝ) : ℝ := sInf {s | 0 ≤ s ∧ y s ≤ -l}

def lastR (y : ℝ → ℝ) (l : ℝ) : ℝ := sInf {s | 0 ≤ s ∧ y s < -l}

variable {y : ℝ → ℝ}

lemma rec_lt {l l' τ τ' : ℝ} (h : Rec y l τ) (h' : Rec y l' τ') (hl : l < l') : τ < τ' := by
  refine lt_of_not_ge fun h1 => ?_
  have := h.2.1 τ' ⟨h'.1, h1⟩
  rw [h'.2.2] at this
  linarith

variable (hy : Continuous y) (h0 : y 0 = 0) (hu : ∀ M T : ℝ, ∃ s, T < s ∧ y s < M)

lemma bdd_nonneg (p : ℝ → Prop) : BddBelow {s | 0 ≤ s ∧ p s} := ⟨0, fun _ h => h.1⟩

include hu in
lemma below_nonempty (l : ℝ) : {s | 0 ≤ s ∧ y s < -l}.Nonempty := by
  obtain ⟨s, h1, h2⟩ := hu (-l) 0
  exact ⟨s, h1.le, h2⟩

include hy hu in
lemma first_mem (l : ℝ) : 0 ≤ first y l ∧ y (first y l) ≤ -l := by
  have hc : IsClosed {s | 0 ≤ s ∧ y s ≤ -l} :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_le hy continuous_const)
  obtain ⟨s, h1⟩ := below_nonempty hu l
  exact hc.csInf_mem ⟨s, h1.1, h1.2.le⟩ (bdd_nonneg _)

include hy h0 hu in
lemma rec_first {l : ℝ} (hl : 0 ≤ l) : Rec y l (first y l) := by
  obtain ⟨hm0, hm⟩ := first_mem hy hu l
  have hlt : ∀ s ∈ Ico 0 (first y l), -l < y s := fun s hs =>
    lt_of_not_ge fun h => absurd (csInf_le (bdd_nonneg _) (show s ∈ {s | 0 ≤ s ∧ y s ≤ -l} from ⟨hs.1, h⟩))
      (not_le.2 hs.2)
  have heq : y (first y l) = -l := by
    refine le_antisymm hm (le_of_not_gt fun h => ?_)
    obtain ⟨c, hc, hcy⟩ := intermediate_value_Icc' hm0 hy.continuousOn
      (show -l ∈ Icc (y (first y l)) (y 0) from ⟨h.le, by rw [h0]; linarith⟩)
    rcases hc.2.lt_or_eq with h1 | h1
    · exact (hlt c ⟨hc.1, h1⟩).ne' hcy
    · rw [h1] at hcy
      exact h.ne hcy
  refine ⟨hm0, fun s hs => ?_, heq⟩
  rcases hs.2.lt_or_eq with h1 | h1
  · exact (hlt s ⟨hs.1, h1⟩).le
  · rw [h1, heq]

include hy h0 hu in
lemma rec_last {l : ℝ} (hl : 0 ≤ l) : Rec y l (lastR y l) := by
  have hne := below_nonempty hu l
  have hm0 : 0 ≤ lastR y l := le_csInf hne fun _ h => h.1
  have hge : ∀ s ∈ Ico 0 (lastR y l), -l ≤ y s := fun s hs =>
    le_of_not_gt fun h => absurd (csInf_le (bdd_nonneg _) (show s ∈ {s | 0 ≤ s ∧ y s < -l} from ⟨hs.1, h⟩))
      (not_le.2 hs.2)
  have h1 : -l ≤ y (lastR y l) := by
    rcases hm0.lt_or_eq with h1 | h1
    · have h2 : lastR y l ∈ closure (Ico 0 (lastR y l)) := by
        rw [closure_Ico h1.ne]
        exact right_mem_Icc.2 h1.le
      exact (isClosed_le continuous_const hy).closure_subset_iff.2 hge h2
    · rw [← h1, h0]
      linarith
  have h2 : y (lastR y l) ≤ -l := by
    refine (isClosed_le hy continuous_const).closure_subset_iff.2 (fun s hs => ?_)
      (csInf_mem_closure hne (bdd_nonneg _))
    exact (show y s < -l from hs.2).le
  have heq : y (lastR y l) = -l := le_antisymm h2 h1
  refine ⟨hm0, fun s hs => ?_, heq⟩
  rcases hs.2.lt_or_eq with h3 | h3
  · exact hge s ⟨hs.1, h3⟩
  · rw [h3, heq]

include hu in
lemma rec_between {l τ : ℝ} (h : Rec y l τ) : first y l ≤ τ ∧ τ ≤ lastR y l := by
  refine ⟨csInf_le (bdd_nonneg _) ⟨h.1, h.2.2.le⟩, le_csInf (below_nonempty hu l) fun b hb => ?_⟩
  refine le_of_not_gt fun h1 => ?_
  exact absurd (h.2.1 b ⟨hb.1, h1.le⟩) (not_le.2 hb.2)

include hy h0 hu in
lemma tendsto_first_left {l : ℝ} (hl : 0 < l) : Tendsto (first y) (𝓝[<] l) (𝓝 (first y l)) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · rcases lt_or_ge c 0 with h1 | h1
    · exact Eventually.of_forall fun l' => h1.trans_le (first_mem hy hu l').1
    obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h1) hy.continuousOn
    have h2 : -l < y s₀ := lt_of_not_ge fun h => absurd
      (csInf_le (bdd_nonneg _) (show s₀ ∈ {s | 0 ≤ s ∧ y s ≤ -l} from ⟨hs₀.1, h⟩)) (not_le.2 (hs₀.2.trans_lt hc))
    filter_upwards [Ioo_mem_nhdsLT (show -(y s₀) < l by linarith)] with l' hl'
    obtain ⟨h3, h4⟩ := first_mem hy hu l'
    refine lt_of_not_ge fun h5 => ?_
    have h6 : y s₀ ≤ y (first y l') := hmin ⟨h3, h5⟩
    linarith [hl'.1]
  · filter_upwards [self_mem_nhdsWithin] with l' (hl' : l' < l)
    refine lt_of_le_of_lt ?_ hc
    obtain ⟨h3, h4⟩ := first_mem hy hu l
    exact csInf_le (bdd_nonneg _) ⟨h3, h4.trans (by linarith)⟩

include hy hu in
lemma tendsto_first_right (l : ℝ) : Tendsto (first y) (𝓝[>] l) (𝓝 (lastR y l)) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with l' (hl' : l < l')
    obtain ⟨h3, h4⟩ := first_mem hy hu l'
    exact hc.trans_le (csInf_le (bdd_nonneg _) ⟨h3, h4.trans_lt (by linarith)⟩)
  · obtain ⟨b, hb, hbc⟩ := exists_lt_of_csInf_lt (below_nonempty hu l) hc
    have h1 : l < -(y b) := by linarith [hb.2]
    filter_upwards [Ioo_mem_nhdsGT h1] with l' hl'
    refine lt_of_le_of_lt (csInf_le (bdd_nonneg _) ⟨hb.1, ?_⟩) hbc
    linarith [hl'.2]

end MoT.Pf.S21_H2
