import MoT.SrfFan

/-! # DMS 1.4 (the two sides determine the wedge and the interface) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

/-- A competing conformal realization of the length quotient inside the bead `i`. `d .left`, `d .right`
list the pieces of the two sides of the sampled curve. The competitor is a continuous path `p` in the
closed half-plane from `0` to `∞`, in the clock of the sampled curve, that is in the common length
clock of the two inner banks (`Matched`), with conformal maps `G s m` of the input disks.
* the disks fill the components of `ℍ \ p`, each component once;
* for a dense set of times both inner bank points land on `p` at the prescribed time;
* the outer banks go to the boundary of `ℍ`.
No regularity or injectivity of `p` is assumed (`paper/README.md` on 1.4). -/
structure Competitor (d : Side → CutData) (i : ℕ) (p : ℝ → Sph) (G : Side → ℕ → SphereMap) :
    Prop where
  cont : ContinuousOn p unitInterval
  start : p 0 = pt 0
  finish : p 1 = pole
  inside : MapsTo p unitInterval (closure half)
  conf : ∀ s m, ((d s).out m).isSome → (d s).idx m = i →
    ∃ U, IsComp (half \ p '' unitInterval) U ∧ IsUniformization (G s m) half U
  fill : ∀ U, IsComp (half \ p '' unitInterval) U →
    ∃! q : Side × ℕ, ((d q.1).out q.2).isSome ∧ (d q.1).idx q.2 = i ∧ G q.1 q.2 '' half = U
  land : ∃ T ⊆ Ioo (0 : ℝ) 1, Ioo (0 : ℝ) 1 ⊆ closure T ∧
    ∀ s m x, ((d s).out m).isSome → (d s).idx m = i → 0 < x → ((d s).piece m).u s.opp x ∈ T →
      Tendsto (G s m) (𝓝[half] realPt (s.opp.sign * x)) (𝓝 (p (((d s).piece m).u s.opp x)))
  outer : ∀ s m x, ((d s).out m).isSome → (d s).idx m = i → 0 < x →
    ∃ q ∈ frontier half, Tendsto (G s m) (𝓝[half] realPt (s.sign * x)) (𝓝 q)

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
          restrictField (win (H \ (c 0).finiteTrace)) h → h' = h := by
  sorry

end MoT
