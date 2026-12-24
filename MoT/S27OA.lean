import MoT.S27OAF
import MoT.S27OAC
import MoT.S27OADef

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

/-- **27.O1** (40a-order 18-112). On a set of full measure two forested lines of the same side with the same surface have the same record. -/
theorem n27_O1 (hγ : γ ∈ Ioo (√2) 2) (s : Side) :
    ∃ 𝒢 : Set (Forest γ s), (∀ᵐ F ∂forestLaw γ s, F ∈ 𝒢) ∧
      ∀ F ∈ 𝒢, ∀ F' ∈ 𝒢, SameRec γ (default, only s F) (default, only s F') → F = F' := by
  refine ⟨{F | S27F6.Reg F ∧ Stack F.path ∧ Clocked (4 / γ ^ 2) F.path}, ?_, ?_⟩
  · have h1 := S27F6.ae_reg (s := s) hγ
    filter_upwards [h1, ae_stack (index_range hγ) (MoT.S27FO.path_isPosStable (s := s) hγ) (h1.mono fun F h => h.path), ae_clocked (s := s) hγ]
      with F a b c using ⟨a, b, c⟩
  · rintro F ⟨H, hS, hC⟩ F' ⟨H', -, hC'⟩ ⟨r, r', hr, hr', h⟩
    obtain rfl := bare_of hr
    obtain rfl := bare_of hr'
    exact record_eq H H' hS hC hC' h

end MoT.S27OA
