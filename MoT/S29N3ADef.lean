import MoT.S33J1B
import MoT.S34J1Def

/-!
# Piece 29.N3a, words

`place`: the common contour in the closed chain of the middle. `Pre`: what is known on one sample before 29.N3a. `zed`, `tau`: coordinate and passage time
of a boundary point of the disk of a jump. `Fine`: the good boundary points. `sweepOf`: the sweep of the disk of a jump.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S29N3A

open MoT.For MoT.Zip MoT.Sk28 MoT.S28C1 MoT.S33J1

/-- The point of the common contour at the time `u`. -/
def place (γ : ℝ) (x : HField × Curve) (φ : Side → Pos → Pos) (u : ℝ≥0) : Pos := φ .left (contourPt γ bare (forestOf γ x .left) u)

/-- One sample, before 29.N3a. -/
structure Pre (γ : ℝ) (x : HField × Curve) (t N : ℝ≥0 → ℝ≥0) (d : CutData) (φ : Side → Pos → Pos) : Prop where
  glue : Glue γ x t d φ
  left : ∀ u, N (t u) = u
  right : ∀ q, t (N q) = q
  cont : Continuous (capOf x.2).η
  dense : ∀ a c : ℝ≥0, a < c → ∃ q ∈ Ioo a c, OneVisit (forestOf γ x) q
  fin : ∀ s n y, (d.out n).isSome → 0 < y → bankPos γ d.out s n y < ⊤
  core : ∀ e, Lev.IsLooptreeCore (forestOf γ x e).path
  root : ∀ e, ∀ v ∈ Lev.jumps (forestOf γ x e).path, ∀ u, Lev.contour (forestOf γ x e).path u = Lev.contour (forestOf γ x e).path v →
    u = v ∨ u = Lev.circleTime (forestOf γ x e).path v 0
  circ : ∀ e, ∀ r ∈ Lev.jumps (forestOf γ x e).path, ∀ᵐ u ∂volume.restrict (Ioo 0 (Lev.jump (forestOf γ x e).path r)),
    OneVisit (forestOf γ x) (Lev.circleTime (forestOf γ x e).path r u) ∧ ∀ s', ¬ OnLine (forestOf γ x) s' (Lev.circleTime (forestOf γ x e).path r u)
  nice : ∀ e, ∀ v ∈ Lev.jumps (forestOf γ x e).path, S34J1.Nice γ ((forestOf γ x e).disk v).rep
  per : ∀ e, ∀ v ∈ Lev.jumps (forestOf γ x e).path, perim γ ((forestOf γ x e).disk v).rep = Lev.jump (forestOf γ x e).path v

/-- The coordinate of the boundary point `y` of the disk of `v`. -/
def zed (γ : ℝ) (x : HField × Curve) (s : Side) (v : ℝ≥0) (y : ℝ) : ℝ := zCoord γ s ((forestOf γ x s).disk v).rep y

/-- The passage time of the boundary point `y` of the disk of `v`. -/
def tau (γ : ℝ) (x : HField × Curve) (s : Side) (v : ℝ≥0) (y : ℝ) : ℝ≥0 :=
  Lev.circleTime (forestOf γ x s).path v (Lev.jump (forestOf γ x s).path v - zed γ x s v y)

/-- The good boundary points. -/
def Fine (γ : ℝ) (x : HField × Curve) (s : Side) (v : ℝ≥0) (G : SphereMap) (y : ℝ) : Prop :=
  OneVisit (forestOf γ x) (tau γ x s v y) ∧ (∀ s', ¬ OnLine (forestOf γ x) s' (tau γ x s v y)) ∧ G (realPt y) ≠ pt 0 ∧ G (realPt y) ≠ pole

/-- The sweep of the disk of `v`. -/
def sweepOf (γ : ℝ) (x : HField × Curve) (t : ℝ≥0 → ℝ≥0) (d : CutData) (s : Side) (v : ℝ≥0) (n : ℕ) (G : SphereMap) : Sweep :=
  ⟨(d.piece n).F ∘ G, ⊥, fun y => t (tau γ x s v y)⟩

end MoT.S29N3A
