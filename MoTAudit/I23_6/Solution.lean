import MoT.Num.N23_Root

/-! Proof of the statement of `Challenge.lean` from the library (`n23_6_root` of `MoT/Num/N23_Root.lean`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open IGBlueprint

namespace MoT.N23

theorem _root_.MoTAudit.item_23_6 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ H : Contour → ℝ → ℝ × ℝ, IsContentPair γ H ∧
      ∃ G : (ℝ → ℝ × ℝ) → Contour, Measurable G ∧ ∀ᵐ c ∂Sfc.curveLaw γ, ∃ θ : ℝ, c = Sfc.rotate θ (G (H c)) :=
  n23_6_root γ hγ

end MoT.N23
