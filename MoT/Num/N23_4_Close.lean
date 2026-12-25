import MoT.Num.N23_4_Fibres
import MoT.Num.N23_4_Colours

/-! # Proposition 23.4: the plane map and the two colours -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint

namespace MoT.N23

variable (γ : ℝ) (hγ : γ ∈ Ioo 0 2)

include hγ

variable (A : Contour → ℝ → ℝ × ℝ) (hAm : Measurable A) (hAc : ∀ c, Continuous (A c))
  (hA : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour),
    Sfc.Coupled γ P h ξ → ∀ᵐ x ∂P, ∀ i, areaRel γ i (h x) (ξ x) = relOf A i (ξ x))

include hAm hAc hA

/-- (c) Two copies of `ξ` given `E` differ by a homeomorphism of the plane which keeps Lebesgue measure. -/
theorem n23_4_map (Q : Measure (Contour × Contour)) (hQ : IsResample γ A Q) :
    ∀ᵐ p ∂Q, ∃ φ : ℂ ≃ₜ ℂ, (∀ t, φ (p.1.η t) = p.2.η t) ∧ (∀ x, φ x = p.2.η (hit p.1 x)) ∧ φ 0 = 0 ∧
      volume.map φ = volume :=
  PlaneMap.map_of_fibres hγ hAc (n23_4_fibres γ hγ A hAm hAc hA) hQ

/-- (c) The two relations differ. -/
theorem n23_4_colours : ∀ᵐ c ∂Sfc.curveLaw γ, relOf A .left c ≠ relOf A .right c :=
  PlaneMap.colours_of_fibres hγ hAc (n23_4_fibres γ hγ A hAm hAc hA)

end MoT.N23
