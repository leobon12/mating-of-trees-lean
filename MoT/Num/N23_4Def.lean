import MoT.SfcConeDef
import MoT.SfcTree

/-! # Definitions for Proposition 23.4

The Euclidean comparison of Remark 1.12: `ξ` is the filling in Lebesgue area time, `h` the independent `γ`-cone, `τ` the change
to the quantum clock of `h` and `Z = (L, R)` the pair of boundary length processes. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23

/-- `τ(t)`: the quantum time at which `quantumCurve γ h c` is at the point `c.η t`. -/
def quantumTime (γ : ℝ) (h : PlaneField) (c : Contour) (t : ℝ) : ℝ := Sfc.clock (planeArea γ h) c t

/-- `Z^i_{τ(t)}`: the boundary length on side `i`, read at the area time `t`. -/
def lengthAt (γ : ℝ) (i : Side) (h : PlaneField) (c : Contour) (t : ℝ) : ℝ :=
  Sfc.coord i (Sfc.lengthPair γ h (Sfc.quantumCurve γ h c) (quantumTime γ h c t))

/-- `E_i = {(s,t) : τ(s) ∼_i τ(t)}`, the tree relation of `Z^i` pulled back to area time. -/
def areaRel (γ : ℝ) (i : Side) (h : PlaneField) (c : Contour) : Set (ℝ × ℝ) :=
  {p | (quantumTime γ h c p.1, quantumTime γ h c p.2) ∈
    Sfc.treeRel (fun u => Sfc.coord i (Sfc.lengthPair γ h (Sfc.quantumCurve γ h c) u))}

/-- `A_i(t) = ∫ arctan(Z^i_{τ(t)}) dP(h)`: the curve is kept fixed and the independent cone is integrated out. The first
component is `A_L`, the second `A_R`. -/
def pairA (γ : ℝ) (c : Contour) (t : ℝ) : ℝ × ℝ :=
  (∫ h, Real.arctan (lengthAt γ .left h c t) ∂coneField γ (4 - γ ^ 2),
    ∫ h, Real.arctan (lengthAt γ .right h c t) ∂coneField γ (4 - γ ^ 2))

end MoT.N23
