import MoT.S34Z1

/-!
# Pieces 34.Z1'a, 34.Z1'c, part G: the data at all rational times

For a fixed time `v` the cut surface is a dilation of a second sample `x'` (31.B5a); `second` collects what is known of `x'`. With 34.Z1 at the
rational times this gives `RatData` almost surely (`ae_ratData`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S34ZA

open MoT.S29N0 MoT.S35J3 MoT.Zip

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-! ## All rational times -/

/-- **What is known at the rational times**, almost surely, for both sides. -/
theorem ae_ratData (hγ : Zip.Range γ) (H : Setting γ P h c) : ∀ᵐ ω ∂P, ∀ e,
    RatData γ (h ω, c ω) e (qnt γ (h ω, c ω)) (netPath γ (h ω, c ω) e) (range fun q : ℚ => (q : ℝ).toNNReal) := by
  filter_upwards [ae_goodClock hγ H, ae_net hγ H, ae_all_iff.2 fun q : ℚ => MoT.S34Z1.net_fixed hγ H (q : ℝ).toNNReal, ae_all_iff.2 fun q : ℚ => second hγ H (q : ℝ).toNNReal]
    with ω h1 h2 h3 h4 e
  have hD : DenseRange fun q : ℚ => (q : ℝ).toNNReal :=
    (Function.Surjective.denseRange fun y : ℝ≥0 => ⟨(y : ℝ), Real.toNNReal_coe⟩ : DenseRange Real.toNNReal).comp Rat.denseRange_cast continuous_real_toNNReal
  refine ratData h1.chord h1.cont h1.mono hD (fun u => ?_) ?_ ?_
  · exact (h2 e).isRightContinuous u
  · rintro _ ⟨q, rfl⟩ y hy
    exact h3 q e y hy
  · rintro _ ⟨q, rfl⟩
    exact h4 q

end MoT.S34ZA
