import MoT.Num.N23_RootDef
import MoT.Num.N23_5Def
import MoT.Anc3Def

/-! # 23.5, d: the definitions of the four steps to a common quantum length of the chord

The length is found first in the wedge of weight `4`, where the chord lies in `ℍ` (`N23_5_lenA.lean`), in the charts of the two
components of `ℍ` off the chord. A shore chart in the whole plane factors locally through such a chart (`N23_5_lenB.lean`).
The whole-plane field and the wedge field differ on `ℍ` by a continuous function (`N23_5_lenC.lean`). The rule of the length
under charts and continuous additions then gives the length in the plane (`N23_5_lenD.lean`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc MoT.Anc

namespace MoT.N23

/-- The chord stays in `ℍ` between its ends `0` and `∞`. -/
structure OpenChord (A : Curve) : Prop where
  simple : A.Simple
  start : A.start = pt 0
  finish : A.finish = pole
  inside : A.openTrace ⊆ half

/-- `Sfc.ShoreChart` with a component of `ℍ` off the curve in place of a component of the sphere off the curve. -/
structure HalfChart (A : Curve) (i : Side) (F : SphereMap) (J : Set ℝ) (u : ℝ → ℝ) : Prop where
  comp : ∃ U ∈ componentsOf (half \ A.trace), Extended F half U
  isOpen : IsOpen J
  conn : J.OrdConnected
  cont : ContinuousOn u J
  mono : i.select (StrictMonoOn u J) (StrictAntiOn u J)
  maps : MapsTo u J (Ioo 0 1)
  value : ∀ x ∈ J, F (realPt x) = A.run (u x)

/-- The times of `A` seen from the side `i` inside `ℍ`. -/
def halfSeen (A : Curve) (i : Side) : Set ℝ := {t | ∃ F J u, HalfChart A i F J u ∧ t ∈ u '' J}

/-- `ν` is the length of `A` in the field `h` on `ℍ` in every chart from both sides, and the field of every such chart obeys
the rule of the length on the arc of the chord. -/
structure HalfLength (γ : ℝ) (h : HField) (A : Curve) (ν : Measure ℝ) : Prop where
  seen : ∀ i, ν (halfSeen A i)ᶜ = 0
  chart : ∀ i F J u, HalfChart A i F J u →
    ν.restrict (u '' J) = ((qLenOn γ J (chg γ hWin (localCoord F) h)).restrict J).map u
  edge : ∀ i F J u, HalfChart A i F J u → EdgeRule γ hWin J (chg γ hWin (localCoord F) h)

/-- Near each point of its arc a shore chart in the plane is a chart in `ℍ` after a change `ψ` of the variable which carries
the edge to the edge; and every time seen inside `ℍ` is seen in the plane. -/
structure HalfCover (A : Curve) : Prop where
  factor : ∀ i F J u, ShoreChart A i F J u → ∀ x ∈ J,
    ∃ (F₀ : SphereMap) (J₀ : Set ℝ) (u₀ : ℝ → ℝ), HalfChart A i F₀ J₀ u₀ ∧
      ∃ (V : Window) (ψ : ℂ → ℂ) (I : Set ℝ) (g : ℝ → ℝ), x ∈ I ∧ I ⊆ J ∧ points V ⊆ IGBlueprint.H ∧ EdgeChart ψ V hWin I J₀ g ∧
        ContinuousOn g I ∧ StrictMonoOn g I ∧ EqOn u (u₀ ∘ g) I ∧ EqOn (localCoord F) (localCoord F₀ ∘ ψ) (points V)
  seen : ∀ i, halfSeen A i ⊆ seen A i

end MoT.N23
