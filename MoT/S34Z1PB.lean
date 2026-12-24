import MoT.S34Z1PBA
import MoT.S33M1B
import MoT.S32L1BH

/-!
# 34.Z1'b: formula (sumd), `∑_{s < r ≤ T} d_r(s) = Y_s - inf_{[s,T]} Y`, for all `s ≤ T` at once

Text: `48-bank.tex`, lines 224 to 243.
At each time `u` of a countable dense set, `Y_{u+·} - Y_u` is again the stable process (`S33M1.shift_stable`), and its infimum is the sum of
its undershoots (`S27F4.f4_sup_by_jumps`, `S32L1B.sum_drops`). Then `d_r(u) ↓ d_r(s)` as `u ↓ s` (`sumAt_of_dense`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S34Z1PB

open MoT.Lev MoT.S32L1A MoT.S32L1B MoT.Sk31

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {Y : ℝ≥0 → Ω → ℝ}

theorem realLen_eq (y : ℝ≥0 → ℝ) (s r : ℝ≥0) : Zip.realLen (fun t => y t.toNNReal) r s = gap y s r := by
  have h1 : (fun t : ℝ => y t.toNNReal) '' Ico (s : ℝ) r = y '' Ico s r := by
    ext a
    constructor
    · rintro ⟨t, ht, rfl⟩
      have h0 : 0 ≤ t := s.coe_nonneg.trans ht.1
      exact ⟨t.toNNReal, ⟨NNReal.le_toNNReal_of_coe_le ht.1, (Real.toNNReal_lt_iff_lt_coe h0).2 ht.2⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ⟨NNReal.coe_le_coe.2 ht.1, NNReal.coe_lt_coe.2 ht.2⟩, by simp⟩
  rw [Zip.realLen, h1, gap, Real.toNNReal_coe]

/-- (sumd) at one fixed time. -/
theorem ae_sumAt (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (u : ℝ≥0) : ∀ᵐ ω ∂P, SumAt (path Y ω) u := by
  have hZ : IsPosStable p 1 (fun t ω => -(Y (u + t) ω - Y u ω)) P := by
    have := S33M1.shift_stable hY u
    convert this using 3
    ring
  filter_upwards [ae_reg hp hY, ae_reg hp hZ, S27F4.f4_sup_by_jumps hp hZ] with ω h1 h2 h3
  exact sumAt_of_shift h1.nice fun t => sum_drops h2 (h3 t)

/-- (sumd) at all times. -/
theorem ae_all_sumAt (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) : ∀ᵐ ω ∂P, ∀ s, SumAt (path Y ω) s := by
  filter_upwards [ae_reg hp hY, ae_all_iff.2 fun n => ae_sumAt hp hY (TopologicalSpace.denseSeq ℝ≥0 n)] with ω h1 h2
  refine sumAt_of_dense h1.nice fun s w hsw => ?_
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hsw)
  exact ⟨_, hn, h2 n⟩

/-- A time with `d_r(s) > 0` is a downward jump. -/
theorem jump_neg {y : ℝ≥0 → ℝ} (h : Reg y) {s r : ℝ≥0} (hsr : s < r) (hg : 0 < gap y s r) : jump y r < 0 := by
  have hne : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hsr⟩
  have h1 := (h.leftX r).neg
  simp only [neg_neg] at h1
  have h2 := tendsto_leftLim_of_tendsto ⟨_, h1⟩
  have h3 : sInf (y '' Ico s r) ≤ Function.leftLim y r := ge_of_tendsto h2 (by
    filter_upwards [Ioo_mem_nhdsLT hsr] with v hv using csInf_le (bdd_Ico h.nice s r) ⟨v, ⟨hv.1.le, hv.2⟩, rfl⟩)
  have h4 : 0 < sInf (y '' Ico s r) - y r := (lt_max_iff.1 hg).resolve_right (lt_irrefl _)
  unfold jump
  linarith

/-- **34.Z1'b [all times], formula (sumd).** For the stable process with downward jumps, almost surely for all `s ≤ T`:
`∑_{s < r ≤ T} d_r(s) = Y_s - inf_{[s,T]} Y`. Text lines 224 to 243. -/
theorem n34_Z1'b : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ} (hp : 1 < p ∧ p < 2) [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ}
    (hY : Lev.IsPosStable p 1 (fun t ω => -Y t ω) P),
    ∀ᵐ ω ∂P, ∀ s T : ℝ≥0, s ≤ T →
      HasSum (fun r : {r : ℝ≥0 // s < r ∧ r ≤ T ∧ Lev.jump (Lev.path Y ω) r < 0} =>
        Zip.realLen (fun t => Y t.toNNReal ω) (r : ℝ≥0) s) (Y s ω - Lev.infOn (Lev.path Y ω) s T) := by
  intro Ω _ P p hp _ Y hY
  filter_upwards [ae_reg hp hY, ae_all_sumAt hp hY] with ω h1 h2 s T hsT
  have h3 : term (path Y ω) s T =
      {r | s < r ∧ r ≤ T ∧ jump (path Y ω) r < 0}.indicator fun r => Zip.realLen (fun t => Y t.toNNReal ω) (r : ℝ≥0) s := by
    funext r
    have h4 : Zip.realLen (fun t => Y t.toNNReal ω) (r : ℝ≥0) s = gap (path Y ω) s r := realLen_eq (path Y ω) s r
    by_cases hr : s < r ∧ r ≤ T
    · rw [term, ite_eq_left hr]
      by_cases hj : jump (path Y ω) r < 0
      · rw [indicator_of_mem (show r ∈ {r | s < r ∧ r ≤ T ∧ jump (path Y ω) r < 0} from ⟨hr.1, hr.2, hj⟩), h4]
      · rw [indicator_of_notMem fun h => hj h.2.2]
        exact le_antisymm (not_lt.1 fun h => hj (jump_neg h1 hr.1 h)) (gap_nonneg _ _)
    · rw [term, ite_eq_right hr, indicator_of_notMem fun h => hr ⟨h.1, h.2.1⟩]
  have h5 := h2 s T hsT
  rw [h3] at h5
  exact (hasSum_subtype_iff_indicator (s := {r | s < r ∧ r ≤ T ∧ jump (path Y ω) r < 0})).2 h5

end MoT.S34Z1PB
