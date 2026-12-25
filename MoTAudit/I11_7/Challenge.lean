import MoTAudit.DefsN11

/-! # Mating of trees, statement 11.7 (challenge)

The statement is copied word for word from `MoT/Num/N11_7.lean`; only its name is changed. It stands in the namespace of its
source, so that every name in it is resolved as there. `MoTAudit/DefsN11.lean` imports Mathlib only and copies, under their
own names, the declarations which the statement uses. The comparator checks that each of them is identical to the one the
proof is checked against.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real BoundedContinuousFunction

namespace MoT.Num

/-- **Text 11.7.** As `ρ` decreases to `k/2 - 2`, the chord `SLE_k(ρ; 0)` converges in law to the one at `k/2 - 2`, as a
path on compactified capacity time `[0, ∞]` with values in the sphere, for uniform spherical convergence.
`path` is the chord as such a path: at `u < ∞` it is at `η(u)` and at `∞` at the point `∞`. Since `[0, ∞]` and the sphere
are compact, the topology of `C(ℝ≥0∞, Sph)` is that of uniform spherical convergence. -/
theorem _root_.MoTAudit.item_11_7 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∃ path : Stage → C(ℝ≥0∞, Sph),
      (∀ ρ, γ ^ 2 / 2 - 2 ≤ ρ →
        IsStageLaw (γ ^ 2) (.adjacent ρ 0) (rhoLaw γ ρ) ∧
        @AEMeasurable _ _ (borel C(ℝ≥0∞, Sph)) _ path (rhoLaw γ ρ) ∧
        ∀ᵐ a ∂rhoLaw γ ρ, a.life = ⊤ ∧ ∀ u, path a u = S11G.zoom a 1 u) ∧
      ∀ F : C(ℝ≥0∞, Sph) →ᵇ ℝ,
        Tendsto (fun ρ => ∫ a, F (path a) ∂rhoLaw γ ρ) (𝓝[>] (γ ^ 2 / 2 - 2))
          (𝓝 (∫ a, F (path a) ∂rhoLaw γ (γ ^ 2 / 2 - 2))) := by
  sorry

end MoT.Num
