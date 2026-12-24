import MoT.S27OAF
import MoT.S27F8
import MoT.S27FO

/-!
# 27.O1: the order of a forested line is intrinsic (40a-order.tex 18-112)

The set of full measure: good path with regular disks (27.F4, 27.F6), the stack property (33.M1), and
the clock with the recovery of the path (27.F8). On it the proof is deterministic: `record_eq`.

Shorter than the plan: the projections to line and circles are treated as one kind of retraction (`Retr`), on the looptree without the open disks; the
line is the set of the points which are projected to the root of every circle, so the end at infinity is not needed; no compensation formula and no
marked filtration (27.F2, 27.F3) is used directly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S27OA

open MoT.For MoT.Lev

variable {γ : ℝ} {s : Side}

theorem ae_clocked (hγ : γ ∈ Ioo (√2) 2) : ∀ᵐ F : Forest γ s ∂forestLaw γ s, Clocked (4 / γ ^ 2) F.path := by
  filter_upwards [S27F8.clock (index_range hγ) (MoT.S27FO.path_isPosStable (s := s) hγ)] with F ⟨_, h1, h2⟩
  exact ⟨fun t => (h1 t).tendsto_at (mem_Iic.2 le_rfl), h2⟩

end MoT.S27OA
