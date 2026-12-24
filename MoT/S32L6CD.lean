import MoT.S32L6CB
import MoT.S32L6CC

/-!
# 32.L6c, part D: the jumps by decreasing size, from the code
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L6C

open MoT.Lev MoT.Sk31

variable {V : ℝ≥0 → ℝ}

theorem card_iff {U : Set ℝ≥0} {k : ℕ} : (U.Finite ∧ U.ncard = k) ↔
    (∃ S : Finset ℝ≥0, S.card = k ∧ ∀ r ∈ S, r ∈ U) ∧ ¬ ∃ S : Finset ℝ≥0, S.card = k + 1 ∧ ∀ r ∈ S, r ∈ U := by
  constructor
  · rintro ⟨hf, hk⟩
    refine ⟨⟨hf.toFinset, by rw [← hk, ncard_eq_toFinset_card _ hf], fun r hr => hf.mem_toFinset.1 hr⟩, ?_⟩
    rintro ⟨S, hS, h⟩
    have := ncard_le_ncard (s := (S : Set ℝ≥0)) (fun r hr => h r hr) hf
    rw [ncard_coe_finset] at this
    omega
  · rintro ⟨⟨S, hS, h⟩, h'⟩
    have hf : U.Finite := by
      by_contra hi
      obtain ⟨t, ht, htk⟩ := Set.Infinite.exists_subset_card_eq hi (k + 1)
      exact h' ⟨t, htk, fun r hr => ht hr⟩
    refine ⟨hf, le_antisymm ?_ ?_⟩
    · by_contra hlt
      obtain ⟨t, ht, htk⟩ := Finset.exists_subset_card_eq (s := hf.toFinset) (n := k + 1)
        (by rw [← ncard_eq_toFinset_card _ hf]; omega)
      exact h' ⟨t, htk, fun r hr => hf.mem_toFinset.1 (ht hr)⟩
    · have := ncard_le_ncard (s := (S : Set ℝ≥0)) (fun r hr => h r hr) hf
      rw [ncard_coe_finset] at this
      omega

/-- The times of the jumps with exactly `k` larger ones. -/
def rankSet (V : ℝ≥0 → ℝ) (k : ℕ) : Set ℝ≥0 :=
  {r | r ∈ jumps V ∧ {r' | r' ∈ jumps V ∧ jump V r < jump V r'}.Finite ∧ {r' | r' ∈ jumps V ∧ jump V r < jump V r'}.ncard = k}

theorem rankJump_eq (V : ℝ≥0 → ℝ) (k : ℕ) : rankJump V k = sInf (rankSet V k) := rfl

theorem larger_iff {x : ℝ} (hx : 0 < x) {r : ℝ≥0} : (r ∈ jumps V ∧ x < jump V r) ↔ ENNReal.ofReal x < ENNReal.ofReal (jump V r) := by
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.le]
  exact ⟨fun h => h.2, fun h => ⟨hx.trans h, h⟩⟩

theorem mem_rankSet (hV : IsCadlag V) {k : ℕ} {r : ℝ≥0} (hr : 0 < jump V r) : r ∈ rankSet V k ↔
    (∃ j, Many (ENNReal.ofReal (jump V r)) (code V) k j) ∧ ¬ ∃ j, Many (ENNReal.ofReal (jump V r)) (code V) (k + 1) j := by
  rw [many_iff' hV, many_iff' hV]
  simp only [← larger_iff hr]
  have h1 : r ∈ rankSet V k ↔ ({r' | r' ∈ jumps V ∧ jump V r < jump V r'}.Finite ∧
      {r' | r' ∈ jumps V ∧ jump V r < jump V r'}.ncard = k) := ⟨fun h => h.2, fun h => ⟨hr, h⟩⟩
  rw [h1, card_iff]
  rfl

theorem sizeC_eq (hV : IsCadlag V) {k : ℕ} {r : ℝ≥0} (h : r ∈ rankSet V k) : sizeC k (code V) = ENNReal.ofReal (jump V r) := by
  have hr : 0 < jump V r := h.1
  obtain ⟨h1, h2⟩ := (mem_rankSet hV hr).1 h
  rw [many_iff' hV] at h1 h2
  refine le_antisymm (iSup_le fun n => ?_) (le_of_forall_lt fun c hc => ?_)
  · split_ifs with hn
    · by_contra hlt
      obtain ⟨S, hS, h3⟩ := (many_iff' hV _).1 hn
      exact h2 ⟨S, hS, fun s hs => (not_le.1 hlt).trans (h3 s hs)⟩
    · exact zero_le
  · obtain ⟨S, hS, h3⟩ := h1
    lift c to ℝ≥0 using hc.ne_top
    obtain ⟨n, hn1, hn2⟩ := exists_q (ENNReal.coe_lt_coe.1 hc)
    have hn2' : (q n : ℝ≥0∞) < ENNReal.ofReal (jump V r) := ENNReal.coe_lt_coe.2 hn2
    have hrS : r ∉ S := fun hr => lt_irrefl _ (h3 r hr)
    have hm : ∃ j, Many (q n) (code V) (k + 1) j := by
      rw [many_iff' hV]
      refine ⟨insert r S, by rw [Finset.card_insert_of_notMem hrS, hS], fun s hs => ?_⟩
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact hn2'
      · exact hn2'.trans (h3 s hs)
    refine lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hn1) (le_iSup_of_le n ?_)
    rw [ite_eq_left hm]

/-- **The jump with exactly `k` larger ones, from the code.** -/
theorem rank_main (hV : IsCadlag V) (k : ℕ) : (HasRank k (code V) ↔ 0 < jump V (rankJump V k)) ∧
    (HasRank k (code V) → rankJump V k = timeC k (code V) ∧ jump V (rankJump V k) = (sizeC k (code V)).toReal) := by
  have A : HasRank k (code V) → (rankSet V k).Nonempty := by
    rintro ⟨h1, h2, h3, h4, j, h5⟩
    have hx := ENNReal.toReal_pos h1.ne' h2
    obtain ⟨r, -, hr⟩ := (hit_iff hV hx).1 h5
    have e : ENNReal.ofReal (jump V r) = sizeC k (code V) := by rw [hr, ENNReal.ofReal_toReal h2]
    exact ⟨r, (mem_rankSet hV (hr ▸ hx)).2 ⟨by rwa [e], by rwa [e]⟩⟩
  have B : (rankSet V k).Nonempty → HasRank k (code V) ∧ 0 < jump V (rankJump V k) ∧ rankJump V k = timeC k (code V) ∧
      jump V (rankJump V k) = (sizeC k (code V)).toReal := by
    rintro ⟨r, hr⟩
    have hr0 : 0 < jump V r := hr.1
    have e := sizeC_eq hV hr
    have e' : (sizeC k (code V)).toReal = jump V r := by rw [e, ENNReal.toReal_ofReal hr0.le]
    have hS : rankSet V k = {s | jump V s = jump V r} := by
      ext s
      constructor
      · intro hs
        have h1 : 0 < jump V s := hs.1
        have := (sizeC_eq hV hs).symm.trans e
        exact (ENNReal.ofReal_eq_ofReal_iff h1.le hr0.le).1 this
      · intro (hs : jump V s = jump V r)
        have h1 : 0 < jump V s := hs ▸ hr0
        rw [mem_rankSet hV h1, hs]
        exact (mem_rankSet hV hr0).1 hr
    have hmem := sInf_mem hV hr0 ⟨r, rfl⟩
    have hj : jump V (rankJump V k) = jump V r := by rw [rankJump_eq, hS]; exact hmem
    refine ⟨⟨?_, by rw [e]; exact ENNReal.ofReal_ne_top, ?_, ?_, ?_⟩, hj ▸ hr0, ?_, hj.trans e'.symm⟩
    · rw [e]; exact ENNReal.ofReal_pos.2 hr0
    · rw [e]; exact ((mem_rankSet hV hr0).1 hr).1
    · rw [e]; exact ((mem_rankSet hV hr0).1 hr).2
    · obtain ⟨j, hj, -⟩ := exists_q (lt_add_one r)
      exact ⟨j, by rw [e', hit_iff hV hr0]; exact ⟨r, hj.le, rfl⟩⟩
    · have h3 : (⨅ n, if Hit n (sizeC k (code V)).toReal (code V) then (q n : ℝ≥0∞) else ⊤) = (rankJump V k : ℝ≥0) := by
        refine iInf_q (S := {s | jump V s = jump V r}) (fun s hs => ?_) (fun n hn => ?_) fun n hn => ?_
        · rw [rankJump_eq, hS]; exact csInf_le (OrderBot.bddBelow _) hs
        · rw [e', hit_iff hV hr0] at hn
          obtain ⟨s, h1, h2⟩ := hn
          exact ⟨s, h2, h1⟩
        · rw [e', hit_iff hV hr0]
          exact ⟨_, hn.le, hj⟩
      rw [timeC, h3, ENNReal.toNNReal_coe]
  refine ⟨⟨fun h => (B (A h)).2.1, fun h => ?_⟩, fun h => (B (A h)).2.2⟩
  by_contra hn
  have : rankSet V k = ∅ := not_nonempty_iff_eq_empty.1 fun hne => hn (B hne).1
  rw [rankJump_eq, this, NNReal.sInf_empty, jump_zero] at h
  exact lt_irrefl _ h

end MoT.S32L6C
