import MoT.Num.N23_5_lengthDef

/-! # 23.5, d, step (d): from the length in `ℍ` to the length in the plane -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc MoT.Anc

namespace MoT.N23.Piece

/-- No probability: the field `G` of the plane is `h` plus a continuous function on `ℍ`, and `h` has a length along the chord.
The length of `G` is that of `h` with the density `exp (γ φ / 2)`, glued over the charts of `hcov`. -/
theorem n23_5_lenD (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (A : Curve) (hA : OpenChord A) (hcov : HalfCover A) (h : HField) (G : PlaneField)
    (φ : ℂ → ℝ) (hφ : ContinuousOn φ IGBlueprint.H) (hG : restrictField hWin G = h + regular hWin φ) (ν : Measure ℝ)
    (hν : HalfLength γ h A ν) : ∃ ν' : Measure ℝ, Sfc.IsCommonLength γ G A ν' := by
  sorry

end MoT.N23.Piece
