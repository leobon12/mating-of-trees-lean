import IGBlueprint.Lib.N36_3Pair
import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N9_4Redraw
import IGBlueprint.S17Reversal
import IGBlueprint.S53Dual
import IGBlueprint.S64Turn
import IGBlueprint.S76Quantum
import IGBlueprint.S77Ordered
import MoT.S26TR7F

/-! # Definitions and lemmas for `S27UCH` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UC

open MoT.For MoT.Lev
variable {γ : ℝ}

theorem mk_cen (h : HField) : RDisk.mk γ (S26TR7.cen γ h) = RDisk.mk γ h :=
  (Quot.sound ⟨_, _, S26TR7.scl_pos _, rfl⟩ : Quot.mk (SameRooted γ) h = Quot.mk (SameRooted γ) (S26TR7.cen γ h)).symm

end MoT.S27UC
