import MoT.SfcCurve
import MoT.SrfCut
import MoT.SrfFan

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S19

open MoT MoT.Sfc

/-- The field with the two walks from the origin at time zero: entry `0` the walk of colour `left`, entry `1` of colour
`right`. -/
def rootWalls (γ : ℝ) (h : PlaneField) (c : Contour) : Dec ⊤ 2 :=
  (h, ![walk (γ ^ 2) c 0 .left, walk (γ ^ 2) c 0 .right])

/-- The walls of the half `e`, seen outwards: the future (`right`) keeps the colours, the past (`left`) exchanges them. -/
def halfWalls (e : Side) (c : Fin 2 → Curve) (s : Side) : Curve := c (sideOf (e.select s.opp s))

/-- `d` lists the pieces of the half `e` of the plane cut along the two walls. -/
def IsHalfCut (γ : ℝ) (q : Dec ⊤ 2) (e : Side) (d : CutData) : Prop :=
  d.Of γ planeRegion (halfWalls e) (RawChain.single q)

/-- The half `e` as an ordered chain of surfaces. -/
def halfChain (γ : ℝ) (e : Side) (q : Dec ⊤ 2) : Chain (Bead γ) :=
  cut γ planeRegion (halfWalls e) (RawChain.single q)

end MoT.S19
