import MoT.S28C5Q

/-!
# Piece 28.K2: the outward counterflow line cuts the cone into background and middle

Main theorem: `cone_cut`. Text: `paper/parts/42-general.tex`, 318 to 327 and 368 to 382. The parts are in `S28C5E` to `S28C5J`, `S28C5L` to `S28C5S`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C5

open MoT.For MoT.S28K1

/-- A quantum cone of weight `W ≥ w = 2 - γ²/2` is decorated by an independent outward counterflow
line. (1) The background and the middle with its traversals are independent; the background is a wedge of weight `W - w` (empty for `W = w`), the middle a
wedge of weight `w` with independent critical chords. (2) The lists exist, and the background does not depend on the list. (3) The banks of the two
chains are matched along both walls; for `W = w` the two banks of the middle are matched. (4) The two chains determine the decorated sphere. -/
theorem cone_cut : ∀ (γ W : ℝ) (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W),
    let P := counterCone γ W
    HasLawOn P (fun q => (coneRest γ q, beads γ (MoT.Sk28.coneMiddle γ q))) ((wedge₀ γ (W - midW γ)).prod ((MoT.Sk28.critOut γ).map (beads γ))) ∧
    (∀ᵐ q ∂P, (∃ m, IsMiddle γ planeRegion coneMid (RawChain.single q) m) ∧
      (∃ d : CutData, d.Of γ (planeRegion \ (q.2 0).trace) coneRestWalls (RawChain.single q)) ∧
      ∀ d : CutData, d.Of γ (planeRegion \ (q.2 0).trace) coneRestWalls (RawChain.single q) → coneRest γ q = plainBeads γ d.out) ∧
    (∀ᵐ q ∂P, ∀ d e : CutData,
      d.Of γ (planeRegion \ (q.2 0).trace) coneRestWalls (RawChain.single q) → e.Of γ planeRegion coneMid (RawChain.single q) →
        (midW γ < W → ∀ s, Matched γ d s e s.opp) ∧ (W = midW γ → Matched γ e .left e .right)) ∧
    Recovers P (fun q => (coneRest γ q, beads γ (MoT.Sk28.coneMiddle γ q))) (DSphere.mk γ) := by
  intro γ W hγ hW
  exact ⟨clause_one hγ hW, clause_two hγ hW, clause_three hγ hW, clause_four hγ hW⟩

end MoT.S28C5
