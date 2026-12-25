import MoT.Num.N11_7Cut

/-! # Statement 11.7 (text Lemma 11.7, `l:criticalcurve`) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real BoundedContinuousFunction

namespace MoT.Num

/-- The chord `SLE_k(ρ; 0)` in `ℍ` from `0` to `∞`, `k = γ²`: driver, force points and trace in capacity time. -/
abbrev rhoLaw (γ ρ : ℝ) : Measure Stage := stageLaw (γ ^ 2) (.adjacent ρ 0)

/-- **Text 11.7.** As `ρ` decreases to `k/2 - 2`, the chord `SLE_k(ρ; 0)` converges in law to the one at `k/2 - 2`, as a
path on compactified capacity time `[0, ∞]` with values in the sphere, for uniform spherical convergence.
`path` is the chord as such a path: at `u < ∞` it is at `η(u)` and at `∞` at the point `∞`. Since `[0, ∞]` and the sphere
are compact, the topology of `C(ℝ≥0∞, Sph)` is that of uniform spherical convergence. -/
theorem n11_7 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∃ path : Stage → C(ℝ≥0∞, Sph),
      (∀ ρ, γ ^ 2 / 2 - 2 ≤ ρ →
        IsStageLaw (γ ^ 2) (.adjacent ρ 0) (rhoLaw γ ρ) ∧
        @AEMeasurable _ _ (borel C(ℝ≥0∞, Sph)) _ path (rhoLaw γ ρ) ∧
        ∀ᵐ a ∂rhoLaw γ ρ, a.life = ⊤ ∧ ∀ u, path a u = S11G.zoom a 1 u) ∧
      ∀ F : C(ℝ≥0∞, Sph) →ᵇ ℝ,
        Tendsto (fun ρ => ∫ a, F (path a) ∂rhoLaw γ ρ) (𝓝[>] (γ ^ 2 / 2 - 2))
          (𝓝 (∫ a, F (path a) ∂rhoLaw γ (γ ^ 2 / 2 - 2))) :=
  N11_7.n11_7_of_cut hγ

end MoT.Num
