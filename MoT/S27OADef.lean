import MoT.S27OAFDef
import MoT.S27F8
import MoT.S27FO

/-! # Definitions and lemmas for `S27OA` -/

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
