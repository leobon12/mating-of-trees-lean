import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N9_3_OneLaunch
import MoT.LevBasic

/-!
# 32.L6c, part A: jumps of a cadlag path as limits of increments
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L6C

open MoT.Lev

variable {V : ℝ≥0 → ℝ}

theorem jump_zero (V : ℝ≥0 → ℝ) : jump V 0 = 0 := by
  have h : 𝓝[<] (0 : ℝ≥0) = ⊥ := by
    have : Iio (0 : ℝ≥0) = ∅ := by ext x; simp
    rw [this, nhdsWithin_empty]
  rw [jump, leftLim_eq_of_eq_bot _ h, sub_self]

theorem pos_of_jump {r : ℝ≥0} (h : jump V r ≠ 0) : 0 < r := by
  rcases eq_or_ne r 0 with e | e
  · exact absurd (e ▸ jump_zero V) h
  · exact pos_iff_ne_zero.2 e

theorem tendsto_right (hV : IsCadlag V) {r : ℝ≥0} {u : ℕ → ℝ≥0} (hu : Tendsto u atTop (𝓝 r)) (h : ∀ᶠ n in atTop, r ≤ u n) :
    Tendsto (fun n => V (u n)) atTop (𝓝 (V r)) := by
  have h1 : ContinuousWithinAt V (Ici r) r := continuousWithinAt_Ioi_iff_Ici.1 (hV.1 r)
  exact h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hu, h⟩)

theorem tendsto_left (hV : IsCadlag V) {r : ℝ≥0} {u : ℕ → ℝ≥0} (hu : Tendsto u atTop (𝓝 r)) (h : ∀ᶠ n in atTop, u n < r) :
    Tendsto (fun n => V (u n)) atTop (𝓝 (Function.leftLim V r)) :=
  (hV.tendsto_nhdsLT_leftLim r).comp (tendsto_nhdsWithin_iff.2 ⟨hu, h⟩)

/-- Increments over short intervals converge along a subsequence to zero or to a jump. -/
theorem cluster (hV : IsCadlag V) {u v : ℕ → ℝ≥0} {s T : ℝ≥0} (h1 : ∀ n, s ≤ u n) (h2 : ∀ n, u n < v n) (h3 : ∀ n, v n ≤ T)
    (h4 : ∀ n : ℕ, v n < u n + 1 / (n + 1)) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (Tendsto (fun n => V (v (φ n)) - V (u (φ n))) atTop (𝓝 0) ∨
        ∃ r, s < r ∧ r ≤ T ∧ Tendsto (fun n => V (v (φ n)) - V (u (φ n))) atTop (𝓝 (jump V r))) := by
  obtain ⟨r, hr, φ, hφ, hu⟩ := isCompact_Icc.tendsto_subseq (x := u) (s := Icc s T) fun n => ⟨h1 n, (h2 n).le.trans (h3 n)⟩
  have hv : Tendsto (v ∘ φ) atTop (𝓝 r) := by
    have h0 : Tendsto (fun n : ℕ => u (φ n) + 1 / ((φ n : ℝ≥0) + 1)) atTop (𝓝 (r + 0)) :=
      hu.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).comp hφ.tendsto_atTop)
    rw [add_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hu h0 (fun n => (h2 _).le) fun n => (h4 _).le
  by_cases A : ∃ᶠ n in atTop, r ≤ u (φ n)
  · obtain ⟨ψ, hψ, h⟩ := extraction_of_frequently_atTop A
    refine ⟨φ ∘ ψ, hφ.comp hψ, Or.inl ?_⟩
    have a := tendsto_right hV (hu.comp hψ.tendsto_atTop) (.of_forall h)
    have b := tendsto_right hV (hv.comp hψ.tendsto_atTop) (.of_forall fun n => (h n).trans (h2 _).le)
    simpa using b.sub a
  have A' : ∀ᶠ n in atTop, u (φ n) < r := by simpa [not_frequently] using A
  by_cases B : ∃ᶠ n in atTop, v (φ n) < r
  · obtain ⟨ψ, hψ, h⟩ := extraction_of_frequently_atTop B
    refine ⟨φ ∘ ψ, hφ.comp hψ, Or.inl ?_⟩
    have a := tendsto_left hV (hu.comp hψ.tendsto_atTop) (.of_forall fun n => (h2 _).trans (h n))
    have b := tendsto_left hV (hv.comp hψ.tendsto_atTop) (.of_forall h)
    simpa using b.sub a
  have B' : ∀ᶠ n in atTop, r ≤ v (φ n) := by simpa [not_frequently] using B
  obtain ⟨n, hn⟩ := A'.exists
  exact ⟨φ, hφ, Or.inr ⟨r, (h1 _).trans_lt hn, hr.2, (tendsto_right hV hv B').sub (tendsto_left hV hu A')⟩⟩

/-- A path with a jump of size `x > 0` somewhere has a first one. -/
theorem sInf_mem (hV : IsCadlag V) {x : ℝ} (hx : 0 < x) (hS : {r | jump V r = x}.Nonempty) : sInf {r | jump V r = x} ∈ {r | jump V r = x} := by
  set m := sInf {r | jump V r = x} with hm
  by_contra hmem
  have h1 : ∀ᶠ y in 𝓝[>] m, V y ∈ Icc (V m - x / 3) (V m + x / 3) :=
    (hV.1 m).tendsto (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨b, hb, h2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (show m < m + 1 from lt_add_one m)).1 h1
  obtain ⟨r, hr, hrb⟩ := exists_lt_of_csInf_lt hS (show sInf {r | jump V r = x} < b from hb)
  have hmr : m < r := lt_of_le_of_ne (csInf_le (OrderBot.bddBelow _) hr) fun e => hmem (e ▸ hr)
  have a1 : V r ∈ Icc (V m - x / 3) (V m + x / 3) := h2 ⟨hmr, hrb⟩
  have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨m, hmr⟩
  have a2 : Function.leftLim V r ∈ Icc (V m - x / 3) (V m + x / 3) := by
    refine isClosed_Icc.mem_of_tendsto (hV.tendsto_nhdsLT_leftLim r) ?_
    filter_upwards [Ioo_mem_nhdsLT hmr] with y hy
    exact h2 ⟨hy.1, hy.2.trans hrb⟩
  have : jump V r = x := hr
  rw [jump] at this
  linarith [a1.1, a1.2, a2.1, a2.2]

end MoT.S32L6C
