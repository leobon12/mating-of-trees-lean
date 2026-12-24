import MoT.S34J1D
import MoT.S34J1E

/-!
# 33.P5a, part G: the disks of the forest

The disks of the forest are the class of a good field or the default value, so the normal form (part A) is a representative of the disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P5A

open MoT.For MoT.Zip MoT.Sk33

variable {γ : ℝ} {g : HField}

theorem full2_good (hγ : γ ∈ Ioo 0 2) (H : S34J1.Full2 γ g) : GoodBead γ g := by
  have h1 := S34J1.Full2.nice hγ H
  refine S33P1.Nice.good hγ ⟨⟨H.1.1.lim, H.1.1.bands⟩, h1.fin, h1.diffuse.1, fun p q hpq => ?_⟩
  exact h1.diffuse.2 _ (subset_univ _) isOpen_Ioo (nonempty_Ioo.2 (by exact_mod_cast hpq))

/-- **The disks of the forest are good.** -/
theorem ae_disks (hγ : Range γ) (e : Side) :
    ∀ᵐ F ∂forestLaw γ e, ∀ v, F.disk v = default ∨ ∃ g, GoodBead γ g ∧ RDisk.mk γ g = F.disk v := by
  have hγ' := MoT.S34J1.Zrange hγ
  have hs : SFinite (diskSeed γ) := by have := MoT.GEN.isProb_diskSeed hγ'; infer_instance
  obtain ⟨A, a1, a2, a3, a4, a5⟩ := S34J1.exists_full (μ := diskSeed γ) hγ' (S34J1.seed_full2 hγ)
  filter_upwards [S34J1.forest_ae hγ e a1 a4 a5 a3] with F hF v
  rcases hF v with h | h
  · right
    obtain ⟨g, hg⟩ : ∃ g, RDisk.mk γ g = F.disk v := Quot.exists_rep (F.disk v)
    rw [← hg] at h
    exact ⟨g, full2_good hγ' (a2 g h), hg⟩
  · exact Or.inl h

end MoT.S33P5A
