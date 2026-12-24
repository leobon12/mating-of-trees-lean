/-
The property of one time from which the contact clauses of 18.N18.5 and the tail clause of 18.N18.6 follow: the walks of
this time against the walks from points of the plane.
-/
import MoT.SfcCurve
import MoT.SfcLength

set_option autoImplicit false
noncomputable section

open MeasureTheory Set IGBlueprint MoT MoT.Sfc

namespace MoT.Pf.S18_N5s

/-- The walk of colour `j` from the first visit of the point `w`. -/
def pwalk (γ : ℝ) (c : Contour) (w : ℂ) (j : Side) : Curve := walk (γ ^ 2) c (c.through w) j

/-- The times of `A` at which `B` is met; when `same` holds, only the meetings after which the two do not go on together. -/
def contacts (A B : Curve) (same : Prop) : Set ℝ :=
  {a ∈ Ioo 0 1 | ∃ b ∈ Ioo (0 : ℝ) 1, A.run a = B.run b ∧ (same → A.part a 1 ≠ B.part b 1)}

/-- The contacts of the walks of the time `u` with the walks from almost every point have no length. -/
def NullAt (γ : ℝ) (h : PlaneField) (c : Contour) (u : ℝ) : Prop :=
  ∀ᵐ w : ℂ, ∀ i j : Side,
    let A := walk (γ ^ 2) c u i
    wallLen γ h A (contacts A (pwalk γ c w j) (j = i)) = 0

/-- Each walk of the time `u` shares tails, from arbitrarily early on, with the walks from a set of points of positive area. -/
def DenseAt (γ : ℝ) (c : Contour) (u : ℝ) : Prop :=
  ∀ i : Side, ∀ δ > (0 : ℝ), volume {w : ℂ | ∃ p ∈ (walk (γ ^ 2) c u i).tailPairs (pwalk γ c w i), p.1 < δ} ≠ 0

/-- A walk of the time `u` is at each point at countably many of its times only. -/
def ThinAt (γ : ℝ) (c : Contour) (u : ℝ) : Prop :=
  ∀ (i : Side) (x : Sph), {a ∈ Ioo (0 : ℝ) 1 | (walk (γ ^ 2) c u i).run a = x}.Countable

/-- The walks of the time `u` lie in the common boundary of past and future. -/
def CutAt (γ : ℝ) (c : Contour) (u : ℝ) : Prop := ∀ i : Side, (walk (γ ^ 2) c u i).finiteTrace ⊆ cut c u

/-- The point visited at the time `u` is visited at no other time. -/
def SingleAt (c : Contour) (u : ℝ) : Prop := c.η ⁻¹' {c.η u} = {u}

/-- **The property of the time `u`.** -/
def GoodAt (γ : ℝ) (h : PlaneField) (c : Contour) (u : ℝ) : Prop :=
  NullAt γ h c u ∧ DenseAt γ c u ∧ ThinAt γ c u ∧ CutAt γ c u ∧ SingleAt c u

end MoT.Pf.S18_N5s
