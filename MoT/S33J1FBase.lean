import MoT.ZipItemsBase

/-! # Definitions and lemmas for `S33J1F` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33J1

open MoT.For MoT.Zip MoT.Sk28

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

theorem forest_law (hγ : Range γ) (H : Setting γ P h c) (e : Side) : HasLawOn P (fun ω => forestOf γ (h ω, c ω) e) (forestLaw γ e) := by
  have h1 := (thm31_1_sides hγ H).1
  have : IsProbabilityMeasure (wedge γ (γ ^ 2 - 2)) := (inferInstance)
  have h3 : HasLawOn P (fun ω => (exterior γ e (one (h ω, c ω)), forestOf γ (h ω, c ω) e)) ((wedge γ (γ ^ 2 - 2)).prod (forestLaw γ e)) := by
    cases e
    · exact HasLawOn.trans' h1 ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
    · exact HasLawOn.trans' h1 ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  exact HasLawOn.trans' h3 ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩

end MoT.S33J1
