import MoT.Num.N23_RootDef
import MoT.Num.N23_5Def
import MoT.SfcCurve
import MoT.SfcConeDef

/-! # 23.6: the lengths of the frontier rays, definitions for the pieces of "continuity including the seeds" -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

open MoT.N23

/-- The content measure of a curve, when there is one. -/
def contentOf (γ : ℝ) (A : Curve) : Measure ℝ := Classical.epsilon (IsContentMeasure (dim γ) A)

/-- The length of the ray of colour `i` from `c.η t` up to its merger with the ray from `c.η s`, minus the length of the
latter up to the merger. -/
def rayNet (γ : ℝ) (c : Contour) (s t : ℝ) (i : Side) : ℝ :=
  let A := Sfc.walk (γ ^ 2) c t i
  let B := Sfc.walk (γ ^ 2) c s i
  if A = B then 0 else
    (contentOf γ A (Icc 0 (A.merger B).1)).toReal - (contentOf γ B (Icc 0 (A.merger B).2)).toReal

/-- The sum of the two lengths up to the merger. -/
def rayDist (γ : ℝ) (c : Contour) (s t : ℝ) (i : Side) : ℝ≥0∞ :=
  let A := Sfc.walk (γ ^ 2) c t i
  let B := Sfc.walk (γ ^ 2) c s i
  if A = B then 0 else contentOf γ A (Icc 0 (A.merger B).1) + contentOf γ B (Icc 0 (A.merger B).2)

/-- The sum of the two quantum lengths up to the merger. -/
def qDist (γ : ℝ) (h : PlaneField) (c : Contour) (s t : ℝ) (i : Side) : ℝ≥0∞ :=
  let A := Sfc.walk (γ ^ 2) c t i
  let B := Sfc.walk (γ ^ 2) c s i
  if A = B then 0 else Sfc.wallLen γ h A (Icc 0 (A.merger B).1) + Sfc.wallLen γ h B (Icc 0 (A.merger B).2)

/-- The field centred at `z`: a cone at `0` becomes a cone at `z`. -/
def shiftField (γ : ℝ) (z : ℂ) (h : PlaneField) : PlaneField := chg γ ⊤ (fun w => w - z) h

/-- The centre of the patch whose disk is `ball w (1/10)`; the closure of the disk lies in `1/5 < ‖· - z‖ < 1`. -/
def patchCentre (w : ℂ) : ℂ := w - 1 / 2

/-- The bound for the quantum side: the expected quantum distance, on the event that the area near the centre is at most `A`. -/
def qMean (γ : ℝ) (w : ℂ) (n : ℕ) (A : ℝ≥0) (c : Contour) (s t : ℝ) (i : Side) : ℝ≥0∞ :=
  ∫⁻ h in {h | planeArea γ h (Metric.ball 0 n) ≤ A}, qDist γ (shiftField γ (patchCentre w) h) c s t i
    ∂coneField γ (4 - γ ^ 2)

/-- On the set of times `S` the distances between the rays are finite, and small for near times of a bounded window. -/
def Small (γ : ℝ) (c : Contour) (i : Side) (S : Set ℝ) : Prop :=
  (∀ s ∈ S, ∀ t ∈ S, rayDist γ c s t i ≠ ∞) ∧
    ∀ T : ℝ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ S, ∀ t ∈ S, |s| ≤ T → |t| ≤ T → |s - t| < δ →
      rayDist γ c s t i ≤ ENNReal.ofReal ε

/-- On the set of times `S` the net lengths add up. -/
def Additive (γ : ℝ) (c : Contour) (i : Side) (S : Set ℝ) : Prop :=
  ∀ r ∈ S, ∀ s ∈ S, ∀ t ∈ S, rayNet γ c r t i = rayNet γ c r s i + rayNet γ c s t i

end MoT.N23.Piece
