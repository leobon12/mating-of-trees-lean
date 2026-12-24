import MoT.AncItems

/-! # DMS 1.4 (the two sides determine the wedge and the interface) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

/-- **DMS 1.4**, text Theorem 15.4, for all `W₁, W₂ > 0`.
1. The right bank of the left side and the left bank of the right side are matched by quantum length.
2. The two ordered sides determine the ambient wedge with its curve almost surely, by a measurable map
   (unordered data would not do: text, end of §16).
3. The conformal structure on the length quotient is unique up to marked equivalence, "even among
   realizations with no field specified": every competitor is the sampled one up to a dilation.
4. The quantum area exists and the curve has none, the field lies in `H^{-1/8}_loc`, and it is the only extension of its
   restriction to the complement of the curve in that class. -/
theorem item1_4 (γ W₁ W₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    (∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ d : Side → CutData, (∀ s, (d s).Of γ half (walls (sideOf s)) r) →
      Matched γ (d .left) .right (d .right) .left) ∧
    Recovers (cutWedge γ W₁ W₂) (fun r => (sector γ 0 r, sector γ 1 r)) (beads γ) ∧
    (∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ d : Side → CutData, (∀ s, (d s).Of γ half (walls (sideOf s)) r) →
      ∀ i l h c, r i = some (l, h, c) → ∀ p G, Competitor d i p G →
        ∃ t : ℝ, 0 < t ∧ (∀ u ∈ unitInterval, p u = dilation t ((c 0).run u)) ∧
          ∀ s m, ((d s).out m).isSome → (d s).idx m = i →
            EqOn (G s m) (dilation t ∘ ((d s).piece m).F) half) ∧
    ∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ i l h c, r i = some (l, h, c) →
      QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ h) (qArea γ h) ∧
      qArea γ h (c 0).finiteTrace = 0 ∧ NegSobolev (1 / 8) h ∧
      ∀ h' : HField, NegSobolev (1 / 8) h' →
        restrictField (win (H \ (c 0).finiteTrace)) h' =
          restrictField (win (H \ (c 0).finiteTrace)) h → h' = h :=
  MoT.Anc.item1_4_of γ W₁ W₂ hγ h₁ h₂

end MoT
