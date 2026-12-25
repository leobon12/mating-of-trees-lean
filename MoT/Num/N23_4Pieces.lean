import MoT.Num.N23_4Def

/-! # Proposition 23.4: the definitions which the root and its separate statements share -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
open IGBlueprint

namespace MoT.N23

/-- The other colour. -/
def other : Side → Side
  | .left => .right
  | .right => .left

/-- The relation of colour `i` of the minimiser `A`. -/
def relOf (A : Contour → ℝ → ℝ × ℝ) (i : Side) (c : Contour) : Set (ℝ × ℝ) := Sfc.treeRel (fun t => Sfc.coord i (A c t))

/-- The data of the closed pair `E(c)`: which rational boxes each relation meets. -/
def code (A : Contour → ℝ → ℝ × ℝ) (c : Contour) : Side × (ℚ × ℚ) × (ℚ × ℚ) → Prop := fun k =>
  ∃ p ∈ relOf A k.1 c, p.1 ∈ Icc (k.2.1.1 : ℝ) k.2.1.2 ∧ p.2 ∈ Icc (k.2.2.1 : ℝ) k.2.2.2

/-- `Q` is the law of `(ξ, ξ')`, two curves which are conditionally independent given `E`, each of the law of `ξ`. -/
structure IsResample (γ : ℝ) (A : Contour → ℝ → ℝ × ℝ) (Q : Measure (Contour × Contour)) : Prop where
  prob : IsProbabilityMeasure Q
  indep : ∀ S T : Set Contour, MeasurableSet S → MeasurableSet T → Q.real (S ×ˢ T) =
    ∫ c, ((Sfc.curveLaw γ)[S.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap (code A) inferInstance]) c *
      ((Sfc.curveLaw γ)[T.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap (code A) inferInstance]) c
      ∂Sfc.curveLaw γ

/-- The first time at which `c` is at `x`. -/
def hit (c : Contour) (x : ℂ) : ℝ := sInf {t | c.η t = x}

/-- `t ↦ a ξ(t / a²)`. -/
def scale (a : ℝ) (c : Contour) : Contour := ⟨fun t => (a : ℂ) * c.η (t / a ^ 2)⟩

/-- The reflection in the real axis. -/
def mirror (c : Contour) : Contour := ⟨fun t => (starRingEnd ℂ) (c.η t)⟩

/-- The invariances of the law of the pair of curves. -/
structure PairInvariant (Q : Measure (Contour × Contour)) : Prop where
  shift : ∀ t : ℝ, Q.map (fun p => (Sfc.reroot p.1 t, Sfc.reroot p.2 t)) = Q
  root : ∀ b : ℂ, Q.map (fun p => (Sfc.reroot p.1 (hit p.1 b), Sfc.reroot p.2 (hit p.1 b))) = Q
  dilation : ∀ a : ℝ, 0 < a → Q.map (fun p => (scale a p.1, scale a p.2)) = Q

/-- The point with rational coordinates. -/
def ratPt (q : ℚ × ℚ) : ℂ := (q.1 : ℝ) + (q.2 : ℝ) * Complex.I

end MoT.N23
