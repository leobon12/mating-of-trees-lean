import MoT.ForBase
import MoT.Sec27

/-!
# 27.L1, the law of the forested line (statements; the proofs are open)

`paper/proof.tex`, "Disk attachment and orientation"; `docs/reading/sections-27-28.md`, node L1.

ALREADY TYPED, not repeated here: the law is a probability (instance in ForBase), `aemeasurable_toForest`,
`path_isPosStable`, `disk_condIndep` (ForOpen).

`HasMarks` is the word of `Sec27`.

WHY THE MARKS ARE ON `RawForest` AND ARE FIELDS, NOT ON `Forest γ s` AS `RDisk`s
 (1) `HasMarks` asks `Measurable fun q : ℝ≥0 × Ω => D q.1 q.2`. For `Ω = Forest γ s`, `D v F = F.disk v` this is FALSE.
     The σ-algebra of `Forest` sees the path through countably many values and the marked measure through countably
     many sets; paths are arbitrary functions. Take `x` zero off a countable dense set `S` of spikes of heights
     tending to 0 (its jumps are exactly `S`) with one disk `d` (not the orbit of the zero field) at all of them, and
     the same with one more spike at `t₀`. For given countably many values and sets, `S` and `t₀` can be chosen so that
     both records agree on all of them, while `disk t₀` is the default in one and `d` in the other.
 (2) `f1_marked_poisson` and the `f3_*` ask `StandardBorelSpace` of the mark space. For `HField` this is
     `LQGMetric.standardBorelSpace_distOn hWin`; for the quotient `RDisk γ` it is not known.
So F1 and F3 are applied on `(RawForest, rawForest γ)` with marks in `HField`, and `RDisk.mk γ` is applied after.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.For

/-- The path of the list of jumps is the stable process with `E e^{-λX_t} = e^{tλ^p}`, `p = 4/γ²`, and is measurable. -/
theorem l1_path {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) :
    (∀ t : ℝ≥0, Measurable fun r : RawForest => rawPath (4 / γ ^ 2) r t) ∧
      Lev.IsPosStable (4 / γ ^ 2) 1 (fun t (r : RawForest) => rawPath (4 / γ ^ 2) r t) (rawForest γ) := by
  sorry

/-- Given the path, the fields at the jumps are independent, with the laws `diskAt γ 2` of the jump sizes; and they are
the disks of the record. With `l1_path` this is what `f1_marked_poisson` and the `f3_*` ask. -/
theorem l1_hasMarks {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) :
    ∃ (K : Kernel ℝ HField) (_ : IsMarkovKernel K) (D : ℝ≥0 → RawForest → HField),
      (∀ l : ℝ, 0 < l → K l = diskAt γ 2 l) ∧
      MoT.Sec27.HasMarks K (fun t r => rawPath (4 / γ ^ 2) r t) D (rawForest γ) ∧
      ∀ᵐ r ∂rawForest γ, ∀ v ∈ Lev.jumps (rawPath (4 / γ ^ 2) r), ∀ s : Side,
        (toForest γ s r).disk v = RDisk.mk γ (D v r) := by
  sorry

/-- The areas of the disks with label at most `t` have a finite sum, for all `t` at once (list of jumps). -/
theorem l1_areas {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) :
    ∀ᵐ r ∂rawForest γ, ∀ t : ℝ,
      (∑' n, (r n).elim 0 fun q => if q.1 ≤ t then qArea γ q.2.2 univ else 0) < ⊤ := by
  sorry

/-- The same for the record. The area of a disk is read in its chosen embedding; almost surely it does not depend on it. -/
theorem l1_areas_record {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) (s : Side) :
    ∀ᵐ F ∂forestLaw γ s, ∀ t : ℝ≥0,
      (∑' v : (Lev.jumps F.path ∩ Iic t : Set ℝ≥0), qArea γ (F.disk v).rep univ) < ⊤ := by
  sorry

end MoT.For
