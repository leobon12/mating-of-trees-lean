import MoT.Sk16Join

/-! # Anchor of Theorem 16.2 (label `t:cone`; DMS 1.5; `paper/parts/22-zip.tex`, lines 763 to 770) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- **Theorem 16.2.** "For every `W > 0`, cutting the weight-`W` cone by the independent outward whole-plane `SLE_k(W-2)` gives `W_W`, with its
ordered doubly marked components. Welding its banks by length recovers the cone and the directed curve almost surely."
1. The law of the cut, on ordered chains of beads (thin for `W < k/2`; the order from `0` to `∞` is part of the data: text, "Why the order
   matters").
2. The ordered cut determines the cone with its directed curve, up to `z ↦ a z`, by a Borel map.
3. Welding by length: there is a common clock `ℓ`, a homeomorphism of `[0,1]` onto `[0,∞]`, which reads the length on either bank (that both
   banks have the same length is 16.1); the sampled beads with the sampled curve in this clock are a realization of the welded cone; and
   every realization (`ConeRealization`: "even with a competing continuous curve") is the sampled one up to a similarity `z ↦ a z`.

The uniqueness of the field in `H^{-1/8}_loc` is `anc_16_text_field`. -/
theorem anc_16_2 (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    HasLawOn (coneSlit γ W) (coneCut γ) (wedge γ W) ∧
    Recovers (coneSlit γ W) (coneCut γ) (DSphere.mk γ) ∧
    ∀ᵐ q ∂coneSlit γ W, (∃ d, IsSlitCut γ q d) ∧ ∀ d, IsSlitCut γ q d →
      ∃ (ℓ : ℝ → ℝ≥0∞) (p₀ : ℝ≥0∞ → Sph),
        StrictMonoOn ℓ unitInterval ∧ ContinuousOn ℓ unitInterval ∧ ℓ 0 = 0 ∧ ℓ 1 = ⊤ ∧
        (∀ s m x, (d.out m).isSome → 0 < x → ℓ ((d.piece m).u s x) = bankPos γ d.out s m x) ∧
        (∀ u ∈ unitInterval, p₀ (ℓ u) = (q.2 0).run u) ∧
        ConeRealization γ d.out p₀ (fun m => (d.piece m).F) ∧
        ∀ p G, ConeRealization γ d.out p G →
          ∃ a : ℂ, a ≠ 0 ∧ (∀ u ∈ unitInterval, p (ℓ u) = atInfinity (mulChart a) ((q.2 0).run u)) ∧
            ∀ m, (d.out m).isSome → EqOn (G m) (atInfinity (mulChart a) ∘ (d.piece m).F) half :=
  MoT.Sk16.j16_2 γ W hγ hW

end MoT.Anc
