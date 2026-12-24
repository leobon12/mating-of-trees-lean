import MoT.S32L6CF
import MoT.Sk31Def

/-!
# 32.L6c, part I: the concatenation is `psi` of the coded point measure
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L6C

open MoT.Lev MoT.Sk31 MoT.POIA

variable {𝓓 : Type*} [MeasurableSpace 𝓓] {B : ℕ → Set (Pt 𝓓)} (hB : ∀ i, MeasurableSet (B i))

/-- A double sum over the pairs with a condition. -/
theorem sum_pairs (J : Set ℝ≥0) (c : ℝ≥0 × ℕ → Prop) (g : ℝ≥0 × ℕ → ℝ≥0∞) :
    ∑' x : {x : ℝ≥0 × ℕ // x.1 ∈ J ∧ c x}, g x = ∑' k : ℕ, ∑' v : J, if c (v.1, k) then g (v.1, k) else 0 := by
  have e4 := tsum_subtype {x : ℝ≥0 × ℕ | x.1 ∈ J ∧ c x} g
  refine e4.trans ?_
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  refine tsum_congr fun k => ?_
  refine Eq.trans (tsum_congr fun v => ?_) (tsum_subtype J fun v => if c (v, k) then g (v, k) else 0).symm
  by_cases hv : v ∈ J
  · rw [indicator_of_mem hv]
    by_cases hc : c (v, k)
    · rw [indicator_of_mem (show (v, k) ∈ {x : ℝ≥0 × ℕ | x.1 ∈ J ∧ c x} from ⟨hv, hc⟩), ite_eq_left hc]
    · rw [indicator_of_notMem (fun h : (v, k) ∈ {x : ℝ≥0 × ℕ | x.1 ∈ J ∧ c x} => hc h.2), ite_eq_right hc]
  · rw [indicator_of_notMem hv, indicator_of_notMem fun h : (v, k) ∈ {x : ℝ≥0 × ℕ | x.1 ∈ J ∧ c x} => hv h.1]

theorem concat_apply (J : Set ℝ≥0) (r : ℝ≥0 → Rec 𝓓) {A : Set (ℝ≥0 × ℝ × 𝓓 × Bool)} (hA : MeasurableSet A) : concatList J r A =
    (∑' v : J, A.indicator (1 : ℝ≥0 × ℝ × 𝓓 × Bool → ℝ≥0∞)
      (startTime J r v + life (r v).2.2.1, (r v).1 + (r v).2.1, (r v).2.2.2.1, true)) +
    ∑' x : {x : ℝ≥0 × ℕ // x.1 ∈ J ∧ 0 < jump (r x.1).2.2.1 (rankJump (r x.1).2.2.1 x.2)}, A.indicator (1 : ℝ≥0 × ℝ × 𝓓 × Bool → ℝ≥0∞)
      (startTime J r x.1.1 + (life (r x.1.1).2.2.1 - rankJump (r x.1.1).2.2.1 x.1.2), jump (r x.1.1).2.2.1 (rankJump (r x.1.1).2.2.1 x.1.2),
        (r x.1.1).2.2.2.2 x.1.2, false) := by
  rw [concatList, Measure.add_apply, Measure.sum_apply _ hA, Measure.sum_apply _ hA]
  simp only [Measure.dirac_apply' _ hA]

end MoT.S32L6C
