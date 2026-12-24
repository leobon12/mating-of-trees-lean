import MoT.Sk27Def

/-!
# Section 27, the pieces of 27.6 (proofs open)

Text `41-unforest.tex` 11 to 196. `A` = the two forests (`halfPair`), `B` = the area-timed fillings of their disks
(`fillings`), `C` = the chain of the half with its critical chords. All three are functions of one `Sample`, in the clock `ℓ / κ`; `κ > 0` is any constant
(in the join it is the one of `S27CD.n27_C4`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk27

open MoT.For MoT.Lev MoT.Sfc MoT.Sk26

variable {γ : ℝ}

/-- **27.U2, the path from the forests and the loops** (`41-unforest` 57-67, 165-182). One Borel map gives the path `z` on `[0,∞)` from the two
forests and the timed fillings of their disks.
Proof: `T_v` is the sum of the areas of the disks up to `v`, so `z` is known at the retained times; inside a gap the increments are read from the beads
of 27.U1 by the rule of 19.N19.5, at almost all pairs of times, then by continuity. Two samples which are independent given `(A,B)` have the same path;
then 5.M1. -/
theorem n27_U2 (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {σ : ℝ}
    {ℓ : ℝ≥0 → Ω → ℝ≥0} (hS : Sample γ σ P h ξ ℓ) {κ : ℝ≥0} (hκ : 0 < κ) :
    ∃ Ψ : (Forest γ .left × Forest γ .right) × Measure (ℝ≥0 × TDisk) → ℝ≥0 → ℝ × ℝ, Measurable Ψ ∧
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        Ψ (halfPair γ κ (h x) η (path ℓ x), fillings γ κ (h x) η (path ℓ x)) = futPath γ (h x) η := by
  sorry

end MoT.Sk27
