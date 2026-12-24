import MoT.S27ODJDef
import MoT.ForTest
import MoT.S27OCDef
import MoT.S27ODI

/-! # Definitions and lemmas for `S27ODK` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27OD

open MoT.For MoT.Lev MoT.S27F6 MoT.S29N3B MoT.S27OC
open MoT.S27OB (fo)

variable {γ : ℝ} {s : Side}

theorem fo_some {A : Forests γ} {G : Forest γ s} (h : A s = some G) : fo A s = G := by unfold fo; rw [h]; rfl

/-- The record of the bare forested line of side `s`. -/
def bareRec (s : Side) (R : Rec γ) : Rec γ := (default, only s (fo R.2 s))

theorem measurable_bareRec (s : Side) : Measurable (bareRec s : Rec γ → Rec γ) :=
  measurable_const.prodMk ((measurable_only s).comp (measurable_fo s))

theorem wf_only {G : Forest γ s} (h : Fine G) {x : Chain (Bead γ)} (hx : x = default ∨ ∃ r, plainBeads γ r = x ∧ Good γ r) : Wf (x, only s G) :=
  ⟨of_only (p := fun _ G => Fine G) h, hx⟩

end MoT.S27OD
