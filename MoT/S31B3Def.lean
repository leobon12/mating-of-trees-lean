import MoT.S34J1KDef
import MoT.S31B5BADef
import MoT.S34J1H
import MoT.S35J3D

/-!
# Piece 31.B3, words

`Ready γ x u`: what the proof of 31.B3 uses of one sample `x` and the fixed time `u`. `Bead x e U b`: `U` is an exterior bead of side `e` with sweep `b`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B3

open MoT.Zip MoT.Sk33

/-- One good sample: clock and disks (`Tame`), times of visit (`Visits`) with a tiling of the wall by the glued banks (`GoodExt`), walls (`WallShape`),
the two lists (`Sides`), the comparison of sweeps (`Fine`), and the walls meet the real line in null sets. -/
structure Ready (γ : ℝ) (x : HField × Curve) (u : ℝ≥0) : Prop where
  tame : ∃ N T, S34J1.Tame γ x N T
  vis : ∀ e, ∃ d, S34J1.Visits γ x e d ∧ GoodExt γ e d.out
  shape : S28C1.WallShape x.2
  sides : S31B5B.Sides γ x u
  fine : S35J3.Fine γ x
  null : ∀ s, volume (For.wall x.2 s).realTrace = 0

end MoT.S31B3
