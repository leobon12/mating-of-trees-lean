import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.S53Dual
import MoT.S27OCI

/-!
# 27.O2: singly and doubly forested wedges (40a-order.tex 114-226)

The set of full measure: the wedge is good (`Good`), the forests are rooted at inner points of the banks of
the beads (`Rooted`, by 33.P2), and they lie in the set of 27.O1. On it the proof is deterministic: by `same_of_glued` the glued surface determines the
chain and, on each side, the surface of the forested line; then 27.O1 gives the forest.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27OC

open MoT.For MoT.Lev MoT.S27F6

variable {γ : ℝ} {s : Side}

theorem of_only {p : (t : Side) → Forest γ t → Prop} {G : Forest γ s} (h : p s G) : ∀ t G', only s G t = some G' → p t G' := by
  intro t G' hG'
  by_cases ht : t = s
  · subst ht
    rw [only_self] at hG'
    obtain rfl := Option.some.inj hG'
    exact h
  · simp [only, noForest, Function.update_of_ne ht] at hG'

end MoT.S27OC
