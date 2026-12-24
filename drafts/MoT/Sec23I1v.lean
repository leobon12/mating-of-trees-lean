/- 23.I1, the named need beside it: versions of the quantum curve and of the pair which can be used in
`t23_3_indep` and `t23_3_cond`: `η` continuous for every `x` with a measurable value at each time, and
`Z` a random element of `C(ℝ, ℝ²)`. `i23_1` (file `Sec23I1.lean`) takes any such versions.

For `Z` this is Theorem 19.3 (`MoT.Sfc.thm19_3`: a continuous version with measurable values). For `η` it
asks that the quantum curve at a fixed time is almost everywhere measurable in the sample, that is, that
the quantum clock is measurable in the field; no earlier node states this. No new word. -/
import MoT.SfcCone

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set IGBlueprint MoT MoT.Sfc

theorem i23_1_versions {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∃ (η : Ω → ℝ → ℂ) (Z : Ω → C(ℝ, ℝ × ℝ)),
      (∀ t, Measurable fun x => η x t) ∧ (∀ x, Continuous (η x)) ∧ Measurable Z ∧
      (∀ᵐ x ∂P, η x = (quantumCurve γ (h x) (ξ x)).η) ∧
      ∀ᵐ x ∂P, IsPair γ (h x) (quantumCurve γ (h x) (ξ x)) (Z x) := sorry
