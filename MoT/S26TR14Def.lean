import IGBlueprint.Lib.N11_4LineValues
import IGBlueprint.Lib.N11_4StageChart
import IGBlueprint.Lib.N72_4FinPrbClk
import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.Lib.N78_MxdFol
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N9_3_OneLaunch
import IGBlueprint.S64Turn
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.LevConeDef
import MoT.Sk25Def

/-! # Definitions and lemmas for `S26TR14` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR14

open MoT.Sfc MoT.Lev MoT.Sec25Comp

theorem ancFree_incr (Z : ℝ → ℝ × ℝ) : ancFree (Sk25.incrZ Z 0) = ancFree fun t : ℝ≥0 => Z t := by
  have h : ∀ s t, IsAnc (Sk25.incrZ Z 0) s t ↔ IsAnc (fun t : ℝ≥0 => Z t) s t := fun s t => by simp [IsAnc, Sk25.incrZ]
  ext t
  simp only [ancFree, mem_ofPred_eq, h]

end MoT.S26TR14
