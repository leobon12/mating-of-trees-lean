import MoT.Pf.S24_N8
import MoT.Sec24N8

set_option autoImplicit false

namespace MoT.JnH2

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
/-- 24.N8 (c) for the bead. -/
theorem n8_bead : ∀ (γ : ℝ) (hγ : γ ∈ Set.Ioo 0 2) (a : ℝ) (ha : 0 < a), ∀ᵐ h ∂beadMeasure γ a, MoT.Sec24N8.Good γ h := by
  intro γ hγ a ha
  exact Pf.S24_N8.n8_bead γ hγ a ha

end MoT.JnH2
