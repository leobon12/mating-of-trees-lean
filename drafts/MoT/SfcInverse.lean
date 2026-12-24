import MoT.SfcCone

/-!
# Theorems 20.1 and 23.3

Propositions 23.4 to 23.6 are not part of the project (`DECISIONS.md`, T14).
-/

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

/-- **Theorem 20.1**, with the last sentence before (1.9) of the paper for all times at once: on one event, for both colours,
the coordinate `Z^i` is the contour of the completed tree of the rays of a dense list of marks, and at every time the two
rootward walks are the common boundary of past and future. -/
theorem thm20_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (hz : DenseRange z) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let Z := fun i t => coord i (lengthPair γ (h x) η t)
      (∀ i, TreeOf γ (h x) η i (Z i) (markTimes η z)) ∧
        ∀ t, cut η t = ⋃ i, lengthWalk η.η (Z i) t '' Ici 0 := by
  sorry

/-! ### Section 23 -/

/-- The similarity `w = a z` applied to field and curve together; the quantum clock is kept. -/
def similar (γ : ℝ) (a : ℂ) (p : PlaneField × Contour) : PlaneField × Contour :=
  (chg γ ⊤ (fun z => a⁻¹ * z) p.1, dilate a p.2)

/-- The compact set `K` has logarithmic capacity `r`: its outer map is `w ↦ r w + O(1)` at infinity. -/
def HasCap (K : Set ℂ) (r : ℝ) : Prop := 0 < r ∧ ∃ f, reciprocalDisk K (Real.log r) f

/-- **Theorem 23.3**, item 1.11 with the convention on the scale. The path `Z` alone determines, by one Borel function,
(i) field and curve in the embedding of `coneField`, whose scale is read from the field, up to a rotation; hence in every
embedding up to a similarity fixing `0` and `∞`; (ii) the same after the scaling which gives `η([-1,1])` capacity one;
(iii) at a fixed time each intrinsic half, as a surface decorated by its filling, from its own increments. -/
theorem thm23_3 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    let Z := fun x => lengthPair γ (h x) (η x)
    (∃ G : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable G ∧
      ∀ᵐ x ∂P, ∃ θ : ℝ, (h x, η x) = similar γ (cis θ) (G (Z x))) ∧
    (∃ G : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable G ∧
      ∀ᵐ x ∂P, ∃ r, HasCap ((η x).interval (-1) 1) r ∧
        ∃ θ : ℝ, similar γ ((r⁻¹ : ℝ) : ℂ) (h x, η x) = similar γ (cis θ) (G (Z x))) ∧
    ∀ (a : ℝ) (e : Side), ∃ G : (ℝ → ℝ × ℝ) → Chain (DBead γ 1), Measurable G ∧
      ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (η x) a e r →
        beads γ r = G (fun u => if 0 ≤ u then Z x (a + e.sign * u) - Z x a else 0) := by
  sorry

/-! ### First tests -/

theorem similar_one_snd (γ : ℝ) (p : PlaneField × Contour) : (similar γ 1 p).2 = p.2 := by
  simp [similar, dilate]

/-- A rotation of the plane rotates the curve of the pair. -/
theorem similar_cis_snd (γ θ : ℝ) (p : PlaneField × Contour) : (similar γ (cis θ) p).2 = rotate θ p.2 := rfl

end MoT.Sfc
