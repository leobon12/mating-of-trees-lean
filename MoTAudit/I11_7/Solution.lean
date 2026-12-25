import MoT.Num.N11_7

/-! Proof of the statement of `Challenge.lean` from the library (`MoT.Num.n11_7`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real BoundedContinuousFunction

namespace MoT.Num

theorem _root_.MoTAudit.item_11_7 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∃ path : Stage → C(ℝ≥0∞, Sph),
      (∀ ρ, γ ^ 2 / 2 - 2 ≤ ρ →
        IsStageLaw (γ ^ 2) (.adjacent ρ 0) (rhoLaw γ ρ) ∧
        @AEMeasurable _ _ (borel C(ℝ≥0∞, Sph)) _ path (rhoLaw γ ρ) ∧
        ∀ᵐ a ∂rhoLaw γ ρ, a.life = ⊤ ∧ ∀ u, path a u = S11G.zoom a 1 u) ∧
      ∀ F : C(ℝ≥0∞, Sph) →ᵇ ℝ,
        Tendsto (fun ρ => ∫ a, F (path a) ∂rhoLaw γ ρ) (𝓝[>] (γ ^ 2 / 2 - 2))
          (𝓝 (∫ a, F (path a) ∂rhoLaw γ (γ ^ 2 / 2 - 2))) :=
  n11_7 hγ

end MoT.Num
