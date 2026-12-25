import MoT.Num.N23_RootDef
import MoT.Num.N23_5

/-! # 23.5, step e: the chaos on the chord is a multiple of its length

One open statement. The inputs which are proved, each in its own file of this folder: `n23_5_energy` (N23_5_energy),
`n23_5_chaos` (N23_5_chaos), `n23_5_length_weyl` (N23_weyl), `n23_ratio` (N23_ratio), `measurable_content_image`
(N23_image), `content_change_of_chart` (N23_C1; here the hypothesis `hchart`), `n23_5_lenA`, `n23_5_lenB`. Being proved elsewhere, to be used as they
stand: `n23_5_lenC` (coupling of the free field with the wedge field), `n23_5_lenD`, `n23_zip` (N23_Zip, the zipper).
The proof in steps, with the points which need care: docs/reading/n23_5_proportional.md. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

/-- **23.5, e.** The chaos on the chord is a multiple of its length, by a positive finite number which may still depend on
the realization. The argument of the text: on the wedge of weight four with an independent chord, moving the mark along the
chord by common length keeps the law (the zipper), and adding a constant only dilates; so the mean density over every
interval of length has one law (`n23_ratio`); then the passage to the free field, which differs locally from the wedge field
by a continuous function (`n23_5_chaos`, `n23_5_length_weyl`). -/
theorem n23_5_proportional (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (g : Ω → PlaneField) (A : Ω → Curve)
    (hg : HasLawOn P g planeGFF) (hA : HasLawOn P A (adjLaw (γ ^ 2) 0 0)) (hi : IndepFun g A P)
    (m : Curve → Measure ℝ) (hm : IsChordContent γ m) (hchart : type_of% @content_change_of_chart) :
    ∀ᵐ x ∂P, ∀ M : Measure ℂ,
      QuantumZipper.IsVagueLimitOn IGBlueprint.H (chaosSeq γ (g x) ((m (A x)).map (point (A x)))) M →
      ∀ ν : Measure ℝ, Sfc.IsCommonLength γ (g x) (A x) ν →
        ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ M = C • (ν.restrict (Ioo 0 1)).map (point (A x)) := by
  sorry

end MoT.N23.Piece
