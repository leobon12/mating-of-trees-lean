import MoT.ZipCut
import MoT.Sk11Def

/-! # The quantum zipper for `κ = γ² < 4`, in the form which 23.5 uses

The field is the wedge of weight `4` (in the chart `thickField γ 4`), the chord an independent ordinary chordal `SLE_{γ²}` from
`0` to `∞`; this is `cutLaw γ 2 2`. The chord is cut at the point at which it has quantum length `s` from `0`: the field is
pulled back by the centered map of the capacity time of that point, and the chord is replaced by its continuation. The cut pair
has, as a surface with a curve modulo dilations, the law of the uncut pair (S. Sheffield, *Conformal weldings of random
surfaces: SLE and the quantum gravity zipper*, Ann. Probab. 44 (2016), Theorem 1.8). -/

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

/-- **The quantum zipper.** For every length `s > 0`, almost every chord has a point at quantum length `s` from both sides, and
cutting there keeps the law of the surface with its curve. -/
theorem n23_zip (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (s : ℝ) (hs : 0 < s) :
    ∃ T : HField × Curve → ℝ≥0,
      (∀ᵐ x ∂cutLaw γ 2 2, AtLength γ s x (T x)) ∧
      HasLawOn (cutLaw γ 2 2) (fun x => deco γ (cutAt γ x (T x))) ((cutLaw γ 2 2).map (deco γ)) := by
  sorry

end MoT.N23
