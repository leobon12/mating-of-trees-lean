import MoT.Anc13Def

/-! # Anchor 13.1 (text Proposition 13.1, `p:element`, `paper/parts/17-splits.tex`) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- **Text 13.1 (two elementary splits).** The laws `P_w = auxLaw γ w`, `w > 0`, have these properties.
1. They agree "with the ones already given": `P_w = W_w` for `w ≥ k/2` (critical weight included).
2. Each `P_w` is the law of a chain of beads: it is represented by a law of labelled fields. For every
   representation: the law is invariant under the reflection `z ↦ -z̄` of all beads; and for `w < k/2` the chain
   consists of finite marked disks, with the properties of `ThinChain`.
3. In `W_{2+w}` at position two: cut by an independent `SLE_k(0; w-2)`, the parts from left to right are
   independent with the laws `P_2`, `P_w`, and the cut matches. The reflected assertion: cut by
   `SLE_k(w-2; 0)` the laws are `P_w`, `P_2`.
4. In `W_2` at position `u ∈ (0,2)`: cut by an independent `SLE_k(u-2; -u)`, the parts are independent with the
   laws `P_u`, `P_{2-u}`, and the cut matches.

Repair G14 (`docs/reading/sections-11-13.md`): the text uses the name `P_w` for the law of one marked disk if `w ≥ k/2` and of an
ordered chain if `w < k/2`; here it is always a law on ordered chains, and a thick wedge is a chain with one
bead. The text says "there are laws `P_w`"; they are named here, because 13.3 and 13.4 speak about them
(`auxLaw_unique`: property 3 determines them). That `P_w = W_w` also for `w < k/2` is part of 15.4. -/
theorem anc_13_1 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    (∀ w, γ ^ 2 / 2 ≤ w → auxLaw γ w = wedge γ w) ∧
    (∀ w > 0, (∃ ρ, Represents γ w ρ) ∧ ∀ ρ, Represents γ w ρ →
      HasLawOn ρ (fun r => plainBeads γ (r.map flip)) (auxLaw γ w) ∧
      (w < γ ^ 2 / 2 → ∀ᵐ r ∂ρ, ThinChain γ r)) ∧
    (∀ w > 0,
      (HasLawOn (cutWedge γ 2 w) (fun r => (sector γ 0 r, sector γ 1 r))
        ((auxLaw γ 2).prod (auxLaw γ w)) ∧ CutMatches γ (cutWedge γ 2 w)) ∧
      HasLawOn (cutWedge γ w 2) (fun r => (sector γ 0 r, sector γ 1 r))
        ((auxLaw γ w).prod (auxLaw γ 2)) ∧ CutMatches γ (cutWedge γ w 2)) ∧
    ∀ u ∈ Ioo (0 : ℝ) 2,
      HasLawOn (cutWedge γ u (2 - u)) (fun r => (sector γ 0 r, sector γ 1 r))
        ((auxLaw γ u).prod (auxLaw γ (2 - u))) ∧ CutMatches γ (cutWedge γ u (2 - u)) := by
  sorry

/-- The ambient wedge of the last clause has weight two. -/
theorem cutWedge_two (γ u : ℝ) : cutWedge γ u (2 - u) =
    decorate (rawWedge γ 2) (oneCurve (adjLaw (γ ^ 2) (u - 2) (-u))) := by
  unfold cutWedge
  rw [rawDecorated_eq, show u + (2 - u) = 2 by ring, show 2 - u - 2 = -u by ring]

end MoT.Anc
