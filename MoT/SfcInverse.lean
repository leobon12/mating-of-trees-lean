import MoT.Pf.S23_3

/-!
# Theorems 20.1 and 23.3 (statements)

Propositions 23.4 to 23.6 are not part of the project.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Sfc

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### Section 20 -/

/-- **Theorem 20.1**, with the last sentence before (1.9) of the paper for all times at once: on one event, for both colours,
the coordinate `Z^i` is the contour of the completed tree of the rays of a dense list of marks, and at every time the two
rootward walks are the common boundary of past and future. -/
theorem thm20_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (hz : DenseRange z) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let Z := fun i t => coord i (lengthPair γ (h x) η t)
      (∀ i, TreeOf γ (h x) η i (Z i) (markTimes η z)) ∧
        ∀ t, cut η t = ⋃ i, lengthWalk η.η (Z i) t '' Ici 0 :=
  MoT.JNH.thm20_1 γ hγ P h ξ hC z hz

/-! ### Section 23 -/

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
        beads γ r = G (fun u => if 0 ≤ u then Z x (a + e.sign * u) - Z x a else 0) :=
  MoT.Pf.S23_3.thm23_3 γ hγ P h ξ hC

end MoT.Sfc
