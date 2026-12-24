import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.S53Dual
import MoT.Pf.S27_F1b
import MoT.S27F6G

/-!
# Piece 27.O1, part F: two good records with the same surface are equal (deterministic)

The equivalence of the surfaces gives a homeomorphism of the looptrees which carries circles to circles (`Iso.pre`), hence roots to roots; so the
charts of the disks differ by `z ↦ a z + b` (`Iso.affine`), and the disks are equal as rooted disks. Their perimeters agree, and the order of the jumps
(`Match.order`); the clock gives the times, and the jumps give the path (`record_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27OA

open MoT.Lev MoT.For MoT.S27F6

variable {γ p : ℝ} {s : Side} {F F' : Forest γ s} {φ φ' : Pos → Pos} {E : ℝ≥0 → ℝ≥0} {v t : ℝ≥0} {Θ : Looptree F.path ≃ₜ Looptree F'.path}

/-- The time and the path are read from the jumps. -/
def Clocked (p : ℝ) (x : ℝ≥0 → ℝ) : Prop :=
  (∀ t : ℝ≥0, Tendsto (fun δ : ℝ => p / cStable p * δ ^ p * ({r | r ≤ t ∧ δ < jump x r}.ncard : ℝ)) (𝓝[>] 0) (𝓝 (t : ℝ))) ∧
    x = fun t => Pf.S27_F1.Phi 1 p (markMeasure (jumps x) (jump x)) t

theorem disk_pole (H : Reg F) (hv : v ∈ jumps F.path) : diskPt γ bare F v pole = contourPt γ bare F (circleTime F.path v 0) := by
  have h0 : (0 : ℝ) ∈ Icc 0 (jump F.path v) := ⟨le_rfl, H.path.up v⟩
  have h : F.onCircle v 0 = pole := by
    unfold Forest.onCircle
    rw [ite_eq_left hv, bdryPt_eq]
    cases s
    · show bp _ (jump F.path v - 0) = pole
      rw [sub_zero]; exact (H.disk v hv).bp_end
    · exact bp_zero
  rw [← diskPt_circle H hv h0, h]

end MoT.S27OA
