import IGBlueprint.LowStops
import MoT.Sk25Def

/-!
# 24.8: the words of the statement

`paper/proof.tex`, lines 12148 to 12169 (label `l:commoncap`): the unweighted filling in the unit disk with two ends, its arms, the restriction of the
field to a round cap, and disks with the same bank in a cap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num

/-- A chart of the unit disk with its two ordered ends `a`, `b` and a real lift `α` of the argument of the derivative of the inverse chart. -/
structure DiskHost where
  f : SphereMap
  a : ℂ
  b : ℂ
  α : ℂ → ℝ

namespace DiskHost

/-- The half-plane coordinate of a point of the disk. -/
def back (E : DiskHost) : ℂ → ℂ := localCoord (InverseOn E.f half)

structure Valid (E : DiskHost) : Prop where
  chart : StripChart E.f (onSphere dWin) (pt E.a) (pt E.b)
  lift : Lift (points dWin) E.back E.α

/-- The real imaginary field in the disk; `g` has the law `Word.bare.field K`. -/
def field (E : DiskHost) (K : ℝ) (g : HField) : Fld dWin := fieldIn dWin E.f E.α K g

/-- The unweighted filling of the closed disk from `a` to `b`. -/
def fill (E : DiskHost) (K : ℝ) (g : HField) : Curve := (plainFill K g).map E.f

/-- The directed arm of colour `s` from the seed `z` up to its matching attachment: the stopped arm of 67.1 (`IGBlueprint.stoppedArm`), which is the arm of the text for
`4 < K < 8`. Its colour is named there as seen from the other half-plane, therefore `s.opp`; almost surely it starts at the seed and ends on the bank of colour `s`. (The pair of arms
`IGBlueprint.matchingPair` is made for `K ≥ 8`; for `4 < K < 6` it stops with positive probability at an earlier landing, where the heights do not match, and is not the arm of the text.) -/
def arm (E : DiskHost) (K : ℝ) (s : Side) (z : ℂ) (g : HField) : Curve := (stoppedArm K .bare (E.back z) g s.opp).map E.f

/-- The restriction of the field to `V ∩ 𝔻`. -/
def restr (E : DiskHost) (K : ℝ) (V : Set ℂ) (g : HField) : Fld (win V) := restrictField (win V) (E.field K g)

/-- The law of the restriction. -/
def restrLaw (E : DiskHost) (K : ℝ) (V : Set ℂ) : Measure (Fld (win V)) := (Word.bare.field K).map (E.restr K V)

end DiskHost

/-- A relatively open round cap of the closed disk. -/
def RoundCap (V : Set ℂ) : Prop := ∃ (c : ℂ) (r : ℝ), 0 < r ∧ V = Metric.ball c r ∩ Metric.closedBall 0 1

/-- **On the circle arc in `V`, if there is one, the two hosts have the same directed bank, the same colour and the same real heights**: each point of the arc is on the same side of the
two pairs of ends, and the two lifts have the same boundary values. -/
def SameBank (E₁ E₂ : DiskHost) (V : Set ℂ) : Prop :=
  ∀ w ∈ V ∩ Metric.sphere 0 1, (∃ s : Side, pt w ∈ E₁.f '' s.physicalRay ∧ pt w ∈ E₂.f '' s.physicalRay) ∧
    Tendsto (fun z => E₁.α z - E₂.α z) (𝓝[Metric.ball 0 1] w) (𝓝 0)

/-- The common hypotheses of 24.8 and 24.9 on one host: the ends are outside a buffer of the closure of `V'`. -/
def EndsOff (E : DiskHost) (V' : Set ℂ) : Prop := E.Valid ∧ E.a ∉ closure V' ∧ E.b ∉ closure V'

end MoT.Num
