import MoT.Num.N24_8Def

/-!
# 24.9: the words of the statement

`paper/proof.tex`, lines 12439 to 12461 (label `l:captest`): the records of the filling in a round cap, a rule which reads them from the field there, and the two arcs
which join two seeds.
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
two arcs which join the seeds, with the pieces of the matching walls between them (`N24_9.joinArc`), are in `V`, and adds: "The arc condition is automatic if `I ⊂ V`." This is the
third part of `n24_9`; so the condition is not repeated here, and almost surely this is the record of the text (`N24_9.record_text`). -/
def record (E : DiskHost) (K : ℝ) (V : Set ℂ) (z z' : ℂ) (g : HField) : Set ℂ := if E.image K z z' g ⊆ V then E.image K z z' g else ∅

end DiskHost

/-- `T` is a measurable rule (the events "the record meets `U`", `U` open in the plane) which gives the records of the host `E` for the list `z`, from the restriction of the field to `V' ∩ 𝔻`. -/
def ReadsRecords (K : ℝ) (V V' : Set ℂ) (E : DiskHost) (z : ℕ → ℂ) (T : ℕ → ℕ → Fld (win V') → Set ℂ) : Prop :=
  (∀ i j, ∀ U : Set ℂ, IsOpen U → MeasurableSet {x | (T i j x ∩ U).Nonempty}) ∧
    ∀ᵐ g ∂Word.bare.field K, ∀ i j, z i ≠ z j → E.record K V (z i) (z j) g = T i j (E.restr K V' g)

/-! ### The arcs which join two seeds -/

namespace N24_9

/-- From the time `t` on the curve `A` is a final piece of the curve `B`: the two have joined. -/
def Joined (A B : Curve) (t : ℝ) : Prop := ∃ t' ∈ Icc (0 : ℝ) 1, A.part t 1 = B.part t' 1

/-- The arc of `A` from its start up to its meeting with `B`, with the meeting point; all of `A` if the two do not join before the end of `A`. (A mere contact of the two curves, after which they
do not go on together, is no meeting.) -/
def upTo (A B : Curve) : Set Sph := A.run '' {t ∈ Icc (0 : ℝ) 1 | ∀ r ∈ Ico 0 t, ¬ Joined A B r}

/-- The piece of the wall between the ends of `A` and `B`, with these two points, if the curves do not join before their ends; otherwise the empty set. The wall is the image under the chart of the real
line without `∞`, so for two ends on one bank the piece is on this bank and misses the two corners.
(The set is also empty if a curve does not end at such a point. Almost surely this does not happen for two arms of one colour: both end on the bank of their colour, by `MoT.Num.N24_9.ends_ae` in
`N24_9Joining.lean`. So the joining arc has no hole there.) -/
def wallPiece (E : DiskHost) (A B : Curve) : Set Sph :=
  {w | (∀ r ∈ Ico (0 : ℝ) 1, ¬ Joined A B r) ∧ ∃ x y r : ℝ, E.f (realPt x) = A.finish ∧ E.f (realPt y) = B.finish ∧ r ∈ uIcc x y ∧ w = E.f (realPt r)}

/-- **The joining arc of colour `s`** between the seeds `z` and `z'`: the arms of colour `s` of the two seeds up to their meeting or, if they do not meet, both whole arms up to their matching attachments
and the piece of the matching wall between these. -/
def joinArc (E : DiskHost) (K : ℝ) (s : Side) (z z' : ℂ) (g : HField) : Set Sph :=
  upTo (E.arm K s z g) (E.arm K s z' g) ∪ upTo (E.arm K s z' g) (E.arm K s z g) ∪ wallPiece E (E.arm K s z g) (E.arm K s z' g)

end N24_9

end MoT.Num
