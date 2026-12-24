import MoT.S27F4
import MoT.S27F8
import MoT.S27FO

/-!
# Open obligations about the words of the forested lines

These are not numbered statements of the text. They say that the words of `ForBase`, `ForSurf`, `ForCut` are neither empty nor
arbitrary.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.For

variable {γ : ℝ} {s : Side}

/-! ## 1. -/

/-- Almost every forested line is good, in particular its time is its generalized boundary length. -/
theorem ae_good (hγ : γ ∈ Ioo (√2) 2) : ∀ᵐ F ∂forestLaw γ s, F.Good := by
  have hp := index_range hγ
  filter_upwards [MoT.S27F4.ae_isGoodPath hp one_pos (MoT.S27FO.path_isPosStable (s := s) hγ), MoT.S27F8.jumpClock hp (MoT.S27FO.path_isPosStable (s := s) hγ)]
    with F h1 h2
  exact ⟨h1, fun t => (tendstoLocallyUniformlyOn_univ.2 h2).tendsto_at (mem_univ t)⟩

end MoT.For
