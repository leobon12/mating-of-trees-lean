import MoT.Num.N23_ray_dens

/-! # 23.6, the local comparison, part 1: the truncated first moment of the chaos over a measure on the patch

Text (from "Use the insertion formula" to eq:minkcomp): under sampling by the chaos the cone gets the insertion
`(γ/2) K(·, z)`, the area then has the extra factor `‖· - z‖^(-γ²/2)`, which is integrable, so the event that the area near the
centre is at most `A` keeps probability at least `1/2`, uniformly in `z` on the disk. No curve occurs. The disk may lie anywhere
in the plane, so the densities are those without the condition on `ℍ`. **Open.** -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

open MoT.N23

theorem ray_mom (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (w : ℂ) (n : ℕ) (hn : 2 ≤ n) :
    ∃ A K : ℝ≥0, ∀ σ : Measure ℂ, σ (Metric.ball w (1 / 10))ᶜ = 0 →
      (∃ p : ℝ, γ ^ 2 / 4 < p ∧ ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂σ ∂σ < ⊤) →
      ∃ M : PlaneField → Measure ℂ,
        (∀ᵐ h ∂coneField γ (4 - γ ^ 2), QuantumZipper.IsVagueLimitOn (Metric.ball w (1 / 10))
          (chaosSeqAll γ (shiftField γ (patchCentre w) h) σ) (M h)) ∧
        σ univ ≤ K * ∫⁻ h in {h | planeArea γ h (Metric.ball 0 n) ≤ A}, M h univ ∂coneField γ (4 - γ ^ 2) := by
  sorry

end MoT.N23.Piece
