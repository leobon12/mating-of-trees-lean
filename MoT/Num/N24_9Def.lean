import MoT.Num.N24_8Def

/-!
# 24.9: the words of the statement

`paper/proof.tex`, lines 12439 to 12461 (label `l:captest`): the records of the filling in a round cap, and a rule which reads them from the field there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num

namespace DiskHost

/-- The closed image of the filling between the visits of `z` and `z'`, in either order. -/
def image (E : DiskHost) (K : ℝ) (z z' : ℂ) (g : HField) : Set ℂ :=
  pt ⁻¹' ((E.fill K g).run '' uIcc ((E.fill K g).firstTime {pt z}) ((E.fill K g).firstTime {pt z'}))

/-- **The record of 24.9**: the closed image if it is in `V`, otherwise the empty set, which is the cemetery symbol (an image has the two seeds). The text asks also that the
two arcs which join the seeds, with the pieces of the matching walls between them, are in `V`. This condition is not written here, because it is no restriction: the
lemma of the text says itself that it holds whenever the image is in `V`. (That remark is not proved in Lean.) -/
def record (E : DiskHost) (K : ℝ) (V : Set ℂ) (z z' : ℂ) (g : HField) : Set ℂ := if E.image K z z' g ⊆ V then E.image K z z' g else ∅

end DiskHost

/-- `T` is a measurable rule (the events "the record meets `U`", `U` open in the plane) which gives the records of the host `E` for the list `z`, from the restriction of the field to `V' ∩ 𝔻`. -/
def ReadsRecords (K : ℝ) (V V' : Set ℂ) (E : DiskHost) (z : ℕ → ℂ) (T : ℕ → ℕ → Fld (win V') → Set ℂ) : Prop :=
  (∀ i j, ∀ U : Set ℂ, IsOpen U → MeasurableSet {x | (T i j x ∩ U).Nonempty}) ∧
    ∀ᵐ g ∂Word.bare.field K, ∀ i j, z i ≠ z j → E.record K V (z i) (z j) g = T i j (E.restr K V' g)

end MoT.Num
