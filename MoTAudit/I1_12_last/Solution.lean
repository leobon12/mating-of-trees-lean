import MoT.Num.N23_6Remark

/-! Proof of the statement of `Challenge.lean` from the library (`item_1_12_last` of `MoT/Num/N23_6Remark.lean`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal
open IGBlueprint

namespace MoT.N23

theorem _root_.MoTAudit.item_1_12_last (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    (∃ H : Contour → ℝ → ℝ × ℝ, IsContentPair γ H) ∧
      ∀ H : Contour → ℝ → ℝ × ℝ, IsContentPair γ H →
        ∃ G : (ℝ → ℝ × ℝ) → Contour, Measurable G ∧ ∀ᵐ c ∂Sfc.curveLaw γ, ∃ θ : ℝ, c = Sfc.rotate θ (G (H c)) :=
  _root_.MoT.N23.item_1_12_last γ hγ

end MoT.N23
