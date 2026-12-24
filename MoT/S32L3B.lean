import MoT.Pf.S27_F1a

/-!
# 32.L3, part B: jumps of a stopped and of a shifted path; the point measure of the jumps with trivial marks
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L3

open MoT.Lev
open MoT.Pf.S27_F1 (Psi Psi_eq measurable_Psi jump_zero pos_of_jump)

variable {x : ℝ≥0 → ℝ}

/-! ## The jumps of a stopped and of a shifted path -/

theorem stop_left {t s : ℝ≥0} (h : s ≤ t) : (fun u => x (min u t)) =ᶠ[𝓝[<] s] x := by
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [min_eq_left ((le_of_lt hu).trans h)]

theorem stop_cadlag (hx : IsCadlag x) (t : ℝ≥0) : IsCadlag fun u => x (min u t) where
  isRightContinuous s := by
    show Tendsto _ (𝓝[>] s) (𝓝 (x (min s t)))
    rcases lt_or_ge s t with h | h
    · rw [min_eq_left h.le]
      refine (hx.1 s).tendsto.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT h] with u hu
      rw [min_eq_left hu.2.le]
    · rw [min_eq_right h]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [min_eq_right (h.trans (le_of_lt hu))]
  tendsto_nhdsLT s := by
    rcases le_or_gt s t with h | h
    · exact ⟨_, (hx.tendsto_nhdsLT_leftLim s).congr' (stop_left h).symm⟩
    · refine ⟨x t, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT h] with u hu
      rw [min_eq_right hu.1.le]

theorem stop_jump (hx : IsCadlag x) {t r : ℝ≥0} (h : r ≤ t) : jump (fun u => x (min u t)) r = jump x r := by
  rcases eq_or_ne r 0 with rfl | h0
  · rw [jump_zero, jump_zero]
  · have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
    rw [jump, jump, leftLim_eq_of_tendsto ((hx.tendsto_nhdsLT_leftLim r).congr' (stop_left h).symm), min_eq_left h]

theorem stop_jump' {t r : ℝ≥0} (h : t < r) : jump (fun u => x (min u t)) r = 0 := by
  have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨t, h⟩
  have h1 : Tendsto (fun u => x (min u t)) (𝓝[<] r) (𝓝 (x t)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT h] with u hu
    rw [min_eq_right hu.1.le]
  rw [jump, leftLim_eq_of_tendsto h1, min_eq_right h.le, sub_self]

theorem stop_jumps (hx : IsCadlag x) (t : ℝ≥0) : jumps (fun u => x (min u t)) = jumps x ∩ Iic t := by
  ext r
  rcases le_or_gt r t with h | h
  · simp only [jumps, mem_ofPred_eq, mem_inter_iff, mem_Iic, stop_jump hx h, h, and_true]
  · simp only [jumps, mem_ofPred_eq, mem_inter_iff, mem_Iic, stop_jump' h, not_le.2 h, and_false, lt_irrefl]

theorem shift_tendsto (s u : ℝ≥0) : Tendsto (fun w => s + w) (𝓝[<] u) (𝓝[<] (s + u)) ∧ Tendsto (fun w => s + w) (𝓝[>] u) (𝓝[>] (s + u)) := by
  have h : Tendsto (fun w => s + w) (𝓝 u) (𝓝 (s + u)) := (continuous_const.add continuous_id).tendsto u
  exact ⟨tendsto_nhdsWithin_iff.2 ⟨h.mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun w hw => (add_lt_add_iff_left s).2 hw⟩,
    tendsto_nhdsWithin_iff.2 ⟨h.mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun w hw => (add_lt_add_iff_left s).2 hw⟩⟩

theorem shift_cadlag (hx : IsCadlag x) (s : ℝ≥0) : IsCadlag fun u => x (s + u) - x s where
  isRightContinuous u := ((hx.1 (s + u)).tendsto.comp (shift_tendsto s u).2).sub_const _
  tendsto_nhdsLT u := ⟨_, ((hx.tendsto_nhdsLT_leftLim (s + u)).comp (shift_tendsto s u).1).sub_const _⟩

theorem shift_jump (hx : IsCadlag x) (s : ℝ≥0) {u : ℝ≥0} (hu : 0 < u) : jump (fun u => x (s + u) - x s) u = jump x (s + u) := by
  have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩
  have h1 : Tendsto (fun u => x (s + u) - x s) (𝓝[<] u) (𝓝 (Function.leftLim x (s + u) - x s)) :=
    ((hx.tendsto_nhdsLT_leftLim (s + u)).comp (shift_tendsto s u).1).sub_const _
  rw [jump, jump, leftLim_eq_of_tendsto h1]
  ring

/-! ## Trivial marks -/

/-- The point measure with the mark `` added. -/
def triv (N : Measure (ℝ≥0 × ℝ)) : Measure (ℝ≥0 × ℝ × Unit) := N.map fun z => (z.1, z.2, ())

theorem measurable_triv : Measurable triv := Measure.measurable_map _ (by fun_prop)

theorem triv_eq (hx : IsCadlag x) {J : Set ℝ≥0} (hJ : jumps x = J) {m : ℝ≥0 → ℝ} (hm : ∀ r ∈ J, jump x r = m r) :
    triv (Psi x) = markMeasure J fun r => (m r, ()) := by
  subst hJ
  have h1 : Measurable fun z : ℝ≥0 × ℝ => (z.1, z.2, ()) := by fun_prop
  ext A hA
  rw [triv, Psi_eq hx, Measure.map_apply h1 hA, markMeasure, markMeasure, Measure.sum_apply _ (h1 hA), Measure.sum_apply _ hA]
  refine tsum_congr fun r => ?_
  rw [Measure.dirac_apply' _ (h1 hA), Measure.dirac_apply' _ hA, ← hm r r.2]
  rfl

end MoT.S32L3
