import MoT.Sec19N4
import MoT.Pf.S19_N19_4bH
import MoT.Pf.S19_At0

/-!
# Node 19.N19.4, first half: the arc of a walk in a chart and the point where it merges

The typed statement `n19_4_walk`, in every coupling. The walk up to its merger is carried by an arc in the chart which
ends at `x_i(u)` (`walkArc`, from the statement `walk_arc` of the second half); with this, the statement at time `0`
(`MoT.Pf.S19_At0.walk_arc_of`) has no premise left.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N19_4bI

open MoT MoT.Sfc
open MoT.S19 (BlockChart axisSet axisEnd chartSide)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The walk up to the merger is carried by an arc in the chart which ends at `x_i(u)`. -/
theorem walkArc (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) : MoT.Pf.S19_N19_4.WalkArc γ P h ξ := by
  obtain ⟨a, -, H⟩ := MoT.Pf.S19_N19_4bH.walk_arc γ hγ
  exact MoT.Pf.S19_N19_4.walkArc_of γ P h ξ a (H P h ξ hC)

/-- **19.N19.4, first half.** In every block and at almost every time in it, the walk of colour `i` up to its merger with the
root walk is an arc of the filled piece in the chart, ending on the ray of this colour, and the merger is there. -/
theorem n19_4_walk (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (V : Region) (f : SphereMap) (b : Curve), IsComp (onSphere (win (halfImage η 0 e))) V →
        BlockChart (outward η 0 e) V f b → ∀ i : Side,
        let σ := chartSide e i
        let B₀ := walk (γ ^ 2) η 0 i
        ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ici 0) ∧ (∀ r, 0 ≤ r → τ r ∈ unitInterval ∧ B₀.run (τ r) = f (realPt (σ.sign * r))) ∧
          ∀ᵐ s : ℝ, 0 < s → pt (η.η (e.sign * s)) ∈ V →
            ∀ u ∈ unitInterval, ∀ z ∈ half, b.run u = z → f z = pt (η.η (e.sign * s)) →
              let B := walk (γ ^ 2) η (e.sign * s) i
              let m := B.merger B₀
              let X := axisEnd b u σ
              BddAbove (axisSet b u σ) ∧ 0 < X ∧ IsLeast (B.tailPairs B₀) m ∧ m.2 = τ X ∧
                ∃ α : Curve, α.start = z ∧ α.finish = realPt (σ.sign * X) ∧
                  α.trace ⊆ b.run '' Icc 0 u ∩ b.run '' Icc u 1 ∧ α.map f = B.part 0 m.1 :=
  MoT.Pf.S19_At0.walk_arc_of γ hγ P h ξ hC (walkArc γ hγ P h ξ hC)

end MoT.Pf.S19_N19_4bI
