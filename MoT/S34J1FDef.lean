import MoT.S34J1DDef
import MoT.Sk28JoinDef

/-! # Definitions and lemmas for `S34J1F` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S34J1

open MoT.For MoT.Zip MoT.Sk33

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

theorem crit_le (hγ : Range γ) : crit (dual (γ ^ 2)) ≤ 0 := by
  have := (ctr_range hγ).2; unfold ctr at this; unfold crit; linarith

/-- The exterior beads can be listed, and every list gives the exterior chain. -/
theorem ext_list (hγ : Range γ) (H : Setting γ P h c) :
    ∀ᵐ ω ∂P, ∀ e, (∃ d, IsExtList γ (h ω, c ω) e d) ∧
      ∀ d, IsExtList γ (h ω, c ω) e d → plainBeads γ d.out = For.exterior γ e (one (h ω, c ω)) := by
  filter_upwards [HasLawOn.ae (one_law hγ H) (MoT.Sk28.join_ae_counter_cut (Zrange hγ) (crit_le hγ) (crit_le hγ))] with ω hω e
  exact ⟨(hω.2 e).1, fun d hd => ((hω.2 e).2 d hd).symm⟩

end MoT.S34J1
