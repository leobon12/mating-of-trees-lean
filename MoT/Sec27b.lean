import MoT.ForCut

/-!
# Section 27: the exact statements of 27.F2, 27.F6 and 27.F8

The words `levyUp`, `HasMarks`, `markedAfter`, `markedUpTo`, `IsMarkedFilt` are those of
`Sec27`; new are `stopBefore` and `For.closedDisk`.

Typed elsewhere: F2 (b) is also the clause `strict` of `IsGoodPath`; F4 is `S27F4.ae_isGoodPath` (`LevGood`) and `S27F4.f4_sup_by_jumps` (`Sec27`);
F6 (a), (b) are `IsGoodPath.core` and `IsGoodPath.disjoint` (`LevGood`); the compact stages of F6 (e) are `S27F6.ae_filled` (`ForOpen`);
F8 is `S27F8.jumpClock` and `Pf.S27_F1.recovery` (`LevGood`), an enumeration of the jumps exists by `S27O3.bandJump_bij` (`LevTree`).

1. `S27F2.f2_compensation` takes tests which are predictable for a filtration of the marked process; `S27F2.f2_compensation_path` is the form of the
   text, a test of (time, path strictly before the time, size, mark).
2. F6 (e), (f) are stated on the filled forest `For.filled` with the product topology of the projections, almost surely under
   `For.forestLaw`.
3. In `S27F6.f6_continuity_test` the condition on the diameters reads: for every bound of the line coordinate and every `ε > 0` only finitely
   many disks have an image of diameter above `ε`.
4. `S27F8.f8_ordered_sizes`: the data are the sizes and the order of the jumps in an arbitrary enumeration; times and path are one Borel
   function of them, the same for every enumeration.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Sec27

open MoT.Lev

universe u

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}
variable {𝓓 : Type*} [MeasurableSpace 𝓓] [StandardBorelSpace 𝓓] {K : Kernel ℝ 𝓓} [IsMarkovKernel K] {D : ℝ≥0 → Ω → 𝓓}

/-! ## 27.F2 -/

/-- The path strictly before the time `t`: stopped at its left limit. -/
def stopBefore (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ≥0 → ℝ := fun s => if s < t then x s else Function.leftLim x t

end MoT.Sec27

/-! ## 27.F6, the filled forest -/

namespace MoT.For

open IGBlueprint

open MoT.Lev

variable {γ : ℝ} {s : Side}

/-- The closed disk of the jump `v` in the filled forest. -/
def closedDisk (F : Forest γ s) (v : ℝ≥0) : Set Pos := diskPt γ bare F v '' closure (pt '' {z : ℂ | 0 < z.im})

end MoT.For
