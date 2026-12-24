import MoT.S28K1T
import MoT.S28K1U

/-!
# Piece 28.K1 (report docs/reading/sections-27-28.md): the two banks and the middle of the whole-plane counterflow line

Text: `paper/parts/42-general.tex`, proof of Theorem 28.2. `k = γ²`, `K = 16/k`, `w = 2 - k/2` (`For.midW`), `W ≥ w`.
The law `curveLaw` is in `S28K1Q`; the clauses are proved in `S28K1Q` (1, 2, 5), `S28K1U` (3), `S28K1T` (4).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S28K1

open MoT.For

/-- **28.K1.** Let `c` have the law `wpTrace K (4W/k - 2) 0`, `2 < k < 4`, `W ≥ w = 2 - k/2`. The two walls are `coneWall c .left`,
`coneWall c .right`.
1. Almost surely the walls exist and are unique; they come from one lift of `c`; the components between the two lines are bounded, project
   injectively and disjointly, and are the pieces of the sector `coneMid`; `c` crosses them in their order (`ConeCut`).
2. Each wall has the law `wpTrace k (W-2) 0`.
3. If `W > w`, then given the right wall `a` the left wall runs through the slit plane of `a` with independent chords
   `SLE_k(W-w-2; w-2)`.
4. If `W = w`, the two walls have the same projection, their lifts are neighbours, and there is no piece of the background.
5. Given both walls, `c` crosses the pieces between them with independent critical chords. -/
theorem banks_and_middle (γ W : ℝ) (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W) :
    (∀ᵐ c ∂curveLaw γ W, ConeCut c) ∧
    (∀ s, HasLawOn (curveLaw γ W) (fun c => coneWall c s) (wpTrace (γ ^ 2) (W - 2) 0)) ∧
    (midW γ < W → Conditional (curveLaw γ W) (fun c => coneWall c .right) (fun c => coneWall c .left)
      fun a ν => ChordsIn (fun _ => a) (adjLaw (γ ^ 2) (W - midW γ - 2) (midW γ - 2)) ν) ∧
    (W = midW γ → ∀ᵐ c ∂curveLaw γ W, coneWall c .left = coneWall c .right ∧
      (∀ ℓ v, OneLift c ℓ v → ∀ t ∈ Ioo (0 : ℝ) 1, v .left t = v .right t + 2 * π * Complex.I) ∧
      ∀ p, ¬ IsPiece (planeRegion \ c.trace) (fun t => coneWall c t.opp) p) ∧
    Conditional (curveLaw γ W) coneWall id fun A ν => ChordsIn A (critical (dual (γ ^ 2))) ν := by
  obtain ⟨p, H⟩ := exists_param hγ hW
  exact ⟨clause1 H, clause2 H, clause3 H, clause4 H, clause5 H⟩

end MoT.S28K1
