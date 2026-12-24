import MoT.SfcCone

/-!
# 18.N18.7, the measurability half: the walk at a time with its quantum length (statement, no proof)

The second and third conjunct of `MoT.Sfc.lemma18_1` (drafts/MoT/SfcCone.lean), word for word.

None of 18.N18.4, N18.5, N18.6, 17.N17.7, 17.N17.W says anything about them. A proof needs a Borel version of `wallLen` as a
function of the field and the walk: shore charts chosen measurably (5.M2, `exists_measurable_normalizedRiemannMap`), the time of
the walk read on the boundary, and the Borel length of Lemma 3.1.

-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint

namespace MoT.Sfc

/-- **18.N18.7m.** The walk at a time, with its length, is measurable in the sample, and jointly in the sample and the time. -/
theorem n18_7m {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    (∀ t i, AEMeasurable (fun x => (walk (γ ^ 2) (η x) t i, wallLen γ (h x) (walk (γ ^ 2) (η x) t i))) P) ∧
      ∀ i, AEMeasurable (fun p : Ω × ℝ =>
        (walk (γ ^ 2) (η p.1) p.2 i, wallLen γ (h p.1) (walk (γ ^ 2) (η p.1) p.2 i))) (P.prod volume) := by
  sorry

end MoT.Sfc
