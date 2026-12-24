import MoT.ZipItemsBase

/-!
# Piece 29.N3a, part E: the perimeter of the disk of a jump is the size of the jump

`ae_perim`: almost surely, for all jumps of a forest at once, the disk of the jump can be read in every chart and its length is the size of the jump.
`pair_law`: the two forests of the welded pair are independent forested lines.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S29N3A

open MoT.For MoT.Zip MoT.Sk28 MoT.S33J1

variable {γ : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-- **The two forests are independent forested lines.** -/
theorem pair_law (hγ : Range γ) (H : Setting γ P h c) :
    HasLawOn P (fun ω => (forestOf γ (h ω, c ω) .left, forestOf γ (h ω, c ω) .right)) ((forestLaw γ .left).prod (forestLaw γ .right)) := by
  have h1 := (thm31_1_sides hγ H).1
  have : IsProbabilityMeasure (wedge γ (γ ^ 2 - 2)) := (inferInstance)
  refine HasLawOn.trans' h1 ⟨((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)).aemeasurable, ?_⟩
  have e : (fun q : (Chain (Bead γ) × Forest γ .left) × Chain (Bead γ) × Forest γ .right => (q.1.2, q.2.2)) = Prod.map Prod.snd Prod.snd := rfl
  have h2 := Measure.map_prod_map ((wedge γ (γ ^ 2 - 2)).prod (forestLaw γ .left)) ((wedge γ (γ ^ 2 - 2)).prod (forestLaw γ .right))
    (measurable_snd (α := Chain (Bead γ)) (β := Forest γ .left)) (measurable_snd (α := Chain (Bead γ)) (β := Forest γ .right))
  rw [Measure.map_snd_prod, Measure.map_snd_prod, measure_univ, one_smul, one_smul] at h2
  exact h2.symm

end MoT.S29N3A
