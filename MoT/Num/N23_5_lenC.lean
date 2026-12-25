import MoT.Num.N23_5_lengthDef

/-! # 23.5, d, step (c): the whole-plane field and the wedge field on `ℍ` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc MoT.Anc

namespace MoT.N23.Piece

/-- With independent extra randomness `ρ`, a wedge field of weight `4` can be read from the whole-plane field so that the two
differ on `ℍ` by a continuous function. -/
theorem n23_5_lenC (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (ρ : Measure Z) (_ : IsProbabilityMeasure ρ) (W : PlaneField × Z → HField),
      HasLawOn (planeGFF.prod ρ) W (thickField γ 4) ∧
        ∀ᵐ p ∂planeGFF.prod ρ, ∃ φ : ℂ → ℝ, ContinuousOn φ IGBlueprint.H ∧ restrictField hWin p.1 = W p + regular hWin φ := by
  sorry

end MoT.N23.Piece
