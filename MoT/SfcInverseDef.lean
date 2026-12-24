import MoT.SfcLength

/-! # Definitions and lemmas for `SfcInverse` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Sfc

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### Section 20 -/

/-- The conclusions of Theorem 20.1 for one colour: `η` the curve, `z` the contour `Z^i`, `S` the times of the marks.
The tree is the line with the pseudo-distance `treeDist z`; its point at distance `u` below the leaf `t` is
`lastTime z t u`; the map to the plane is induced by `η`. -/
structure TreeOf (γ : ℝ) (h : PlaneField) (η : Contour) (i : Side) (z : ℝ → ℝ) (S : Set ℝ) : Prop where
  cont : Continuous z
  low : Tendsto (fun t => sInf (z '' Icc 0 t)) atTop atBot ∧ Tendsto (fun t => sInf (z '' Icc t 0)) atBot atBot
  /-- (20.1) at the marks: the length of the arc joining two leaves through their merger -/
  dist : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → let A := walk (γ ^ 2) η s i; let B := walk (γ ^ 2) η t i
    treeDist z s t = (wallLen γ h A (Icc 0 (A.merger B).1)).toReal + (wallLen γ h B (Icc 0 (A.merger B).2)).toReal
  /-- the net lengths are the differences of `z` -/
  net : ∀ s ∈ S, ∀ t ∈ S, increment γ h η i s t = z t - z s
  /-- `e_i(q_i(t)) = η(t)` is well defined on the tree -/
  glue : ∀ s t, (s, t) ∈ treeRel z → η.η s = η.η t
  /-- and continuous, on each compact interval of time -/
  contMap : ∀ a b, ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, treeDist z s t < δ → ‖η.η s - η.η t‖ < ε
  /-- at a mark, the rootward walk of the tree is the directed ray, parametrized by its length -/
  ray : ∀ t ∈ S, ∀ a ∈ Ico (0 : ℝ) 1, let A := walk (γ ^ 2) η t i
    A.run a = pt (lengthWalk η.η z t (wallLen γ h A (Icc 0 a)).toReal)
  /-- (19.1) at every time: the walks of two times run together from the lengths `u`, `v` on, and the net length `u - v` is `Z_t - Z_s` -/
  merge : ∀ s t, ∃ u ≥ 0, ∃ v ≥ 0, u - v = z t - z s ∧ u + v = treeDist z s t ∧
    ∀ w ≥ 0, lengthWalk η.η z t (u + w) = lengthWalk η.η z s (v + w)
  /-- every interior point of an arc is in a finite tree of marks: from there on the walk is that of a mark -/
  inner : ∀ t, ∀ u > 0, ∃ s ∈ S, ∃ v ≥ 0, (lastTime z t u, lastTime z s v) ∈ treeRel z ∧
    ∀ w ≥ 0, lengthWalk η.η z t (u + w) = lengthWalk η.η z s (v + w)
  /-- the walk at every time is a continuous path from the tip to `∞` -/
  walks : ∀ t, ContinuousOn (lengthWalk η.η z t) (Ici 0) ∧ lengthWalk η.η z t 0 = η.η t ∧
    Tendsto (fun u => ‖lengthWalk η.η z t u‖) atTop atTop

/-! ### Section 23 -/

/-- The similarity `w = a z` applied to field and curve together; the quantum clock is kept. -/
def similar (γ : ℝ) (a : ℂ) (p : PlaneField × Contour) : PlaneField × Contour :=
  (chg γ ⊤ (fun z => a⁻¹ * z) p.1, dilate a p.2)

/-- The compact set `K` has logarithmic capacity `r`: its outer map is `w ↦ r w + O(1)` at infinity. -/
def HasCap (K : Set ℂ) (r : ℝ) : Prop := 0 < r ∧ ∃ f, reciprocalDisk K (Real.log r) f

/-! ### First tests -/

theorem similar_one_snd (γ : ℝ) (p : PlaneField × Contour) : (similar γ 1 p).2 = p.2 := by
  simp [similar, dilate]

/-- A rotation of the plane rotates the curve of the pair. -/
theorem similar_cis_snd (γ θ : ℝ) (p : PlaneField × Contour) : (similar γ (cis θ) p).2 = rotate θ p.2 := rfl

end MoT.Sfc
