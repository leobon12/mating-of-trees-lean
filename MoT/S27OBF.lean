import MoT.S27OBEDef
import MoT.S27OBFDef

/-!
# Piece 27.O1b, part F: a chain with beads does not have the surface of a forested line (deterministic)

`Thread A`: a connected set with more than one point which contains the initial point and does not meet the closure of any disk. The bare line with forests
has one, the line (`line_thread`). A background with beads has none (`chain_thread`): off the closed disks of the forests the coordinates of these disks are
constant, so such a set would pass through the inside of a bank of a bead.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27OB

open MoT.Lev MoT.For MoT.S27F6 MoT.Sec27

variable {γ : ℝ} {A B : Forests γ} {r : RawChain HField} {s t : Side} {i j : ℕ} {y : ℝ} {p : Pos}

theorem line_thread (H : ∀ s G, B s = some G → Reg G) (hB : ∃ s, (B s).isSome) : Thread (glued γ bare B) := by
  have hX := pts_eq H hB
  have hm : ∀ y : ℝ, lam (max y 0) ∈ pts γ bare B := fun y => by rw [hX]; exact lam_X (reg_fo H) (le_max_right _ _)
  let l : ℝ → pts γ bare B := fun y => ⟨lam (max y 0), hm y⟩
  have hl : Continuous l := (lam_cont.comp (continuous_id.max continuous_const)).subtype_mk _
  have h0 : l 0 = ⟨origin, mem_insert _ _⟩ := Subtype.ext (by show lam (max 0 0) = origin; rw [max_self]; rfl)
  refine ⟨range l, isPreconnected_range hl, ⟨0, h0⟩, ⟨l 1, mem_range_self _, fun h => ?_⟩, ?_⟩
  · have h1 : max (1 : ℝ) 0 = 0 := congrArg (fun z : pts γ bare B => z.1.1) h
    norm_num at h1
  · rintro i _ ⟨y, rfl⟩ h
    obtain ⟨q, rfl⟩ := (ixE B).surjective i
    have h1 : closure ((glued γ bare B).chart (ixE B q) '' points hWin) ⊆ (Subtype.val ⁻¹' closedDisk (fo B q.1.1) q.1.2 : Set (pts γ bare B)) := by
      refine closure_minimal ?_ ((closedDisk_compact _ _).isClosed.preimage continuous_subtype_val)
      rintro _ ⟨z, hz, rfl⟩
      show ((glued γ bare B).chart (ixE B q) z : pts γ bare B).1 ∈ closedDisk _ _
      rw [ixE_chart q hz]; exact S27OA.open_mem _ _ hz
    obtain ⟨a, ha⟩ := disk_not_line (reg_fo H) q.2 (h1 h)
    exact ha rfl

end MoT.S27OB
