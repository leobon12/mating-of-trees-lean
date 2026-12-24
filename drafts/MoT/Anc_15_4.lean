import MoT.Anc15Def

/-! # Anchor of Theorem 15.4 (label `t:wedge`; DMS 1.2 and 1.4; `paper/parts/21-thin.tex`, lines 204 to 223) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- **Theorem 15.4 (cutting and welding of wedges)**, for all `W₁, W₂ > 0`: thin, critical and thick, also `W₁ + W₂ < k/2`.

The wedge of weight `W₁ + W₂` is cut from opening to closing by an independent `SLE_k(W₁-2; W₂-2)`, in a thin wedge by independent such paths
in the ordered beads (`cutWedge`; independent *given the wedge*, repair P6 of `docs/reading/sections-14-16.md`). On each side the *entire ordered chain* of
components is taken (`sector`).
1. "The two sides, in order from left to right, have law `W_{W₁} ⊗ W_{W₂}`." The lists of the pieces exist, and the cut *matches* in the
   sense of §13 (`CutMatches`): the inner bank lengths agree along the interface; the outer bank lengths of the two chains are the ambient
   bank lengths, as measures (repair `docs/reading/sections-15-16-second.md` 1.6, point 4); contacts have no length, the interface has no area.
2. "This is a measurable inverse": the ordered pair of sides determines the ambient wedge with its interface, by a Borel map.
3. "Matching the right bank of the first to the left bank of the second by ordinary quantum boundary length recovers the ambient wedge and
   the interface": there is one length clock `ℓ` of the interface, a homeomorphism in each bead, which reads the length on the right bank of
   the left side and on the left bank of the right side; the sampled beads with the sampled interface in this clock are a realization of
   the length quotient of the two sides. "The conformal structure on the length quotient is unique, even among
   realizations with no field specified": every realization of the quotient (`LenRealization`) has the same ambient beads (`e`), with the
   same length intervals, hence in the same order, and is in each bead the sampled one up to a dilation.
4. "The quantum field is the unique extension in `H^{-1/8}_loc` in the open ambient disks". The area of the bead exists as a limit, and
   the interface has none (the existence is said here since `qArea` is `0` without a limit: `docs/reading/surfaces-second.md`, repair 2).

Clause 3 is stated in the stronger form which `item1_4` needs: a competitor is a *continuous* path with landings at a dense set of times.
It covers the paragraph "Comparison with a slit given just by its banks" of the proof. -/
theorem anc_15_4 (γ W₁ W₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    HasLawOn (cutWedge γ W₁ W₂) (fun r => (sector γ 0 r, sector γ 1 r)) ((wedge γ W₁).prod (wedge γ W₂)) ∧
    CutMatches γ (cutWedge γ W₁ W₂) ∧
    Recovers (cutWedge γ W₁ W₂) (fun r => (sector γ 0 r, sector γ 1 r)) (beads γ) ∧
    (∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ d, IsCut γ r d →
      ∃ (ℓ : ℕ → ℝ → ℝ≥0∞) (p₀ : ℕ → ℝ≥0∞ → Sph), InterfaceClock γ r d ℓ ∧
        LenRealization γ (fun s => (d s).out) {i | (r i).isSome} (fun i => ℓ i 0) (fun i => ℓ i 1) (fun s => (d s).idx) p₀
          (fun s m => ((d s).piece m).F) ∧
        (∀ i l h c, r i = some (l, h, c) → ∀ u ∈ unitInterval, p₀ i (ℓ i u) = (c 0).run u) ∧
        ∀ I a b t p G, LenRealization γ (fun s => (d s).out) I a b t p G →
          ∃ e : ℕ → ℕ, BijOn e I {i | (r i).isSome} ∧ (∀ s m, ((d s).out m).isSome → e (t s m) = (d s).idx m) ∧
            ∀ i ∈ I, a i = ℓ (e i) 0 ∧ b i = ℓ (e i) 1 ∧ ∃ x : ℝ, 0 < x ∧
              (∀ l h c, r (e i) = some (l, h, c) → ∀ u ∈ unitInterval, p i (ℓ (e i) u) = dilation x ((c 0).run u)) ∧
              ∀ s m, ((d s).out m).isSome → t s m = i → EqOn (G s m) (dilation x ∘ ((d s).piece m).F) half) ∧
    ∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ i l h c, r i = some (l, h, c) →
      QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ h) (qArea γ h) ∧
      qArea γ h (c 0).finiteTrace = 0 ∧ NegSobolev (1 / 8) h ∧
      ∀ h' : HField, NegSobolev (1 / 8) h' →
        restrictField (win (H \ (c 0).finiteTrace)) h' = restrictField (win (H \ (c 0).finiteTrace)) h → h' = h := by
  sorry

end MoT.Anc
