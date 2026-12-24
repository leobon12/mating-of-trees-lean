import MoT.S22G6AC
import MoT.SkBJoinBase

/-!
# 22.G6a: the chord in the future half

Text 29-records 104-118. The proof is `half_chord_of` (part C), from the conclusion of 19.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S22G6A

open scoped Real in
/-- **22.G6a.** For `k ≤ 2` the future half at time zero, in its first-hit chart, is a field of the thick wedge of weight `2 - k/2` with an independent
ordinary chordal `SLE_K` in capacity time. Text 29-records 104-118. -/
theorem half_chord : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hγ : γ ∈ Ioo 0 2) (hk : γ ^ 2 ≤ 2) (hC : MoT.Sfc.Coupled γ P h ξ),
    ∃ (h₀ : Ω → HField) (X : Ω → Stage), MoT.Sk22.HalfChord γ P h ξ h₀ X := by
  intro γ Ω _ P h ξ hγ hk hC
  obtain ⟨r, hr, hH, hl⟩ := MoT.SkB.prop19_1 γ hγ P h ξ hC 0
  have hp := hC.prob
  have hm : ∀ e, AEMeasurable (fun x => beads γ (r e x)) P := fun e => (measurable_beads γ 1).comp_aemeasurable (hr e)
  have hprob : IsProbabilityMeasure (Sfc.halfLaw γ) := by
    unfold Sfc.halfLaw; exact (Measure.isProbabilityMeasure_map_iff (measurable_beads γ 1).aemeasurable).2 inferInstance
  refine half_chord_of hγ hk (hr .right) (hH.mono fun x hx => hx .right) ?_
  have h1 := congrArg (Measure.map Prod.snd) hl
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable ((hm _).prodMk (hm _)), Measure.map_snd_prod, measure_univ, one_smul] at h1
  exact h1

end MoT.S22G6A
