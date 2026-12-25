import MoT.ZipCut
import MoT.Sk11Def

/-! # The point of the chord at a given quantum length: the definition used in `n23_zip` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT.Anc MoT.Sk11 MoT.Zip
open scoped NNReal ENNReal Real

namespace MoT.N23

/-- The capacity time `t` is the time of the point of the chord of `x` which has quantum length `s` from `0`, measured from
each of the two sides: on the side `e` there is the piece `q e` of the complement of the chord, whose bank `e.opp` is the
chord, and the point at distance `r` on that bank has length `s` and is the point of capacity time `t`. -/
def AtLength (γ s : ℝ) (x : HField × Curve) (t : ℝ≥0) : Prop :=
  ∃ q : Side → Piece, PiecesOf x.2 q ∧ PieceMatch γ x.1 q ∧ ∀ e : Side, ∃ r : ℝ, 0 < r ∧
    bankLen γ (pieceField γ x.1 (q e)) e.opp (Ioc 0 r) = ENNReal.ofReal s ∧
    x.2.run ((q e).u e.opp r) = pt ((capOf x.2).η t)

end MoT.N23
