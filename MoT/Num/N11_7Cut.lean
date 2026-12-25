import MoT.Num.N11_7Unif
import MoT.Num.N11_7Finite

/-! # Statement 11.7 from the two estimates

`tendsto_stopped` and `tail_uniform` are the two hypotheses of `of_estimates`. The second follows from the first, by
`tail_of_fin`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real BoundedContinuousFunction
namespace MoT.Num.N11_7

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- What the chord does after a large time is small in probability, uniformly for the weights just above the critical
one. -/
theorem tail_uniform {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ᶠ ρ in 𝓝[>] (γ ^ 2 / 2 - 2),
      (stageLaw (γ ^ 2) (.adjacent ρ 0)).real {a | δ < dist (chord a) (stopAt T (chord a))} ≤ ε :=
  tail_of_fin hγ (tendsto_stopped hγ 1) hδ hε

/-- Statement 11.7 from the two estimates. -/
theorem n11_7_of_cut {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∃ path : Stage → C(ℝ≥0∞, Sph),
      (∀ ρ, γ ^ 2 / 2 - 2 ≤ ρ →
        IsStageLaw (γ ^ 2) (.adjacent ρ 0) (stageLaw (γ ^ 2) (.adjacent ρ 0)) ∧
        @AEMeasurable _ _ (borel C(ℝ≥0∞, Sph)) _ path (stageLaw (γ ^ 2) (.adjacent ρ 0)) ∧
        ∀ᵐ a ∂stageLaw (γ ^ 2) (.adjacent ρ 0), a.life = ⊤ ∧ ∀ u, path a u = S11G.zoom a 1 u) ∧
      ∀ F : C(ℝ≥0∞, Sph) →ᵇ ℝ,
        Tendsto (fun ρ => ∫ a, F (path a) ∂stageLaw (γ ^ 2) (.adjacent ρ 0)) (𝓝[>] (γ ^ 2 / 2 - 2))
          (𝓝 (∫ a, F (path a) ∂stageLaw (γ ^ 2) (.adjacent (γ ^ 2 / 2 - 2) 0))) :=
  of_estimates hγ (tendsto_stopped hγ) fun _ hδ _ hε => tail_uniform hγ hδ hε

end MoT.Num.N11_7
