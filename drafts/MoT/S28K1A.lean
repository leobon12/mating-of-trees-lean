import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.S53Dual

/-!
# Piece 28.K1, part A: the reversals of the library without open inputs

In the compiled tree the node files of 74.0, 74.3 and 76.6 still say `sorry`; their proofs are compiled in `Lib`. Here they are joined.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib

namespace MoT.S28K1

/-- **74.0** (exchange of the two rays under inversion with reversal; the marginals), for all good parameters. -/
theorem exchange74 : N74_0Fin.Goal := N74_0Fin.n74_0_of fun p hp => N78_Mzk.allNodes.2.2.1 p hp

/-- The law of the projected path in 53.5. -/
theorem traceLaw : N74_3Fin.TraceLaw := fun K p hp => (n53_5 K p hp).2.1

/-- **76.6**, second range: reversal of the whole-plane counterflow line. -/
theorem reverse76 {K ρ : ℝ} (μ : ℝ) (hK : 4 < K) (h8 : K ≤ 8) (hρ : K / 2 - 4 ≤ ρ) : ordinaryReverse K ρ μ :=
  N74_3Fin.reversal traceLaw exchange74 μ hK h8 hρ

end MoT.S28K1
