import MoT.Num.N23_RootDef
import MoT.Num.N23_5Def
import MoT.Num.N23_5e_Main

/-! # 23.5, step e: the chaos on the chord is a multiple of its length

The proof is in the files `N23_5e_*.lean`; `ChordChaos.proportional_of` in `N23_5e_Main.lean` is the statement, with the zipper `n23_zip`
(N23_Zip) and the coupling `n23_5_lenC` (N23_5_lenC) as hypotheses. The statement here rests on these two and on nothing else which is
open. The hypothesis `hchart` is not used: the change of chart for the content is proved (N23_C1), and the proof takes it from there.

The proof in short, on the wedge of weight four with an independent chord:
* the chaos exists with its rule for all charts and all continuous additions (N23_5e_WedgeChaos); it moves with the cut (N23_5e_ChaosMove),
  and so does the length (N23_5e_LengthMove); the capacity time is a function of the length, the clock (N23_5e_Clock);
* the law of the pair is kept by the cut and by adding a constant, up to a dilation; the dilation is undone by a Borel choice of the
  chart (N23_5e_Laws); all quantities are measurable (N23_5e_MeasTime, N23_5e_MeasChaos, N23_5e_MeasArc);
* the ratio lemma gives the multiple on the wedge (N23_5e_Wedge), the coupling carries it to the plane (N23_5e_Main).
The proof on paper is docs/reading/n23_5_proportional.md. In Lean the main additions are the Borel choice of the chart, the clock, and the
measurability of the time at a given length. -/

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
        ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ M = C • (ν.restrict (Ioo 0 1)).map (point (A x)) :=
  ChordChaos.proportional_of @n23_zip @n23_5_lenC γ hγ Ω P g A hg hA hi m hm

end MoT.N23.Piece
