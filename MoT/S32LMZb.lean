import MoT.S32LMB
import MoT.S32LMC
import MoT.S32L5

/-!
# 32.L6b: the path from its records, on one sample

Text `46-ladder.tex`, lines 195 to 215.

*Proof.* Almost every path is a `LadderPath` (32.L1b) and a `JumpPath` (27.F1, part B), and `T_v` is the sum of the lifetimes (32.L5).
For such a path every downward jump is at the end of just one gap, with the flag `true`, or inside just one gap, where it is `rankJump` of
the reversed excursion for just one `k`, with the flag `false` (parts A, C).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32LM

open MoT.Lev MoT.Sk31

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {Y : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
variable {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {𝓓 : Type*} [MeasurableSpace 𝓓]

/-- **32.L6b. The path from its records, on one sample.** Almost surely the list of all jumps of `Y`, with marks and with the flag "crosses
the old minimum", is the concatenation of the records in the order of the labels. -/
theorem n32_L6b (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (h𝓕 : IsIncrFilt 𝓕 Y P) (D : ℝ≥0 → Ω → 𝓓)
    (hβ : 0 < β ∧ β ≤ 1) (hℓ : IsLocalTime 𝓕 (fun ω => infSet (path Y ω)) Y β ℓ P) :
    ∀ᵐ ω ∂P, concatList (gapLabels (path ℓ ω)) (excRecord (path ℓ ω) (path Y ω) fun t => D t ω) =
      flagList (path Y ω) (fun t => D t ω) := by
  filter_upwards [ae_jumpPath hp hY, (MoT.S32L1B.n32_L1b hp hY h𝓕).2, hℓ.clock, (MoT.S32L5.n32_L5 hp hY h𝓕 hβ hℓ).2.2] with ω a b c d
  exact concat_one a b c d.1

end MoT.S32LM
