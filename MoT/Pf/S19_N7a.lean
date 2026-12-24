import IGBlueprint.Lib.N10_7Launch
import IGBlueprint.Lib.N34_4BandLiftProof
import IGBlueprint.Lib.N36_2FinWidSwp
import IGBlueprint.Lib.N50_2FinYSim
import IGBlueprint.Lib.N60_1FinNst
import IGBlueprint.Lib.N62_6FinGlu
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S32Walls
import IGBlueprint.S76WeldingData
import MoT.SfcConeDef

/-!
# 19.N19.7, first part: laws of the increments

From the two halves at a time (19.1) and the reading of the increments in a half (19.2): the increments are measurable,
their law over an interval depends on its length only and not on the setting, and they are independent over disjoint
intervals.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N7

/-- The pair of increments between the times `s` and `t`. -/
def D (γ : ℝ) (h : PlaneField) (c : Contour) (s t : ℝ) : ℝ × ℝ :=
  (increment γ h c .left s t, increment γ h c .right s t)

theorem coord_D (γ : ℝ) (h : PlaneField) (c : Contour) (i : Side) (s t : ℝ) :
    coord i (D γ h c s t) = increment γ h c i s t := by
  cases i <;> rfl

instance isProb_halfLaw (γ : ℝ) : IsProbabilityMeasure (halfLaw γ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_beads γ 1).aemeasurable).2 inferInstance

variable {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

/-- The curve of the setting. -/
abbrev eta (γ : ℝ) (h : Ω → PlaneField) (ξ : Ω → Contour) (x : Ω) : Contour := quantumCurve γ (h x) (ξ x)

/-- The increments of the setting. -/
abbrev Dx (γ : ℝ) (h : Ω → PlaneField) (ξ : Ω → Contour) (s t : ℝ) (x : Ω) : ℝ × ℝ :=
  D γ (h x) (eta γ h ξ x) s t

end MoT.Pf.S19_N7
