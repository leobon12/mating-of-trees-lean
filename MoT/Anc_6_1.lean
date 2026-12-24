import MoT.Sk06JoinB

/-!
# Statement 6.1: vertical averages of a component field (text Lemma 6.1, `l:modes`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

open Anc6

/-- **Lemma 6.1** (`paper/parts/08-crosscuts.tex`, lines 11 to 47). `F : S → C` is conformal onto a
subdomain of `D = ℂ, ℍ` or `𝔻`, and `H = G ∘ F + Q log|F'| + ∑ c_j log|F - p_j| + A` with `p_j ∉ C`, `G`
free on `D` and `A` a finite constant, possibly random.

There are fixed Borel rules `R n` such that almost surely the vertical coefficients `a_n` of `H` exist as
continuous functions, read from the distribution on the open strip; the bound `eq:polymodes` holds;
`P_u` tends to zero as `u → -∞` with all derivatives, uniformly on closed bands; and, for all `n` and all
cuts `x₀` at once, `a_n(x₀)` is the rule `R n` applied to the field strictly to the left of the cut, in
the chart of the cut. So the coefficients commute with all translations simultaneously.

* "The same statements hold conditionally on geometric data": `F, p, c` are random and known to a
  σ-algebra `𝒟`, given which `G` is free modulo constants. `𝒟 = ⊥` is the case of fixed data.
* The pin: `G` is only given modulo constants, its additive constant and `A` are arbitrary functions on
  the probability space. This contains every smooth pin, also a random one.
* Last sentence of the lemma: the same for the thick wedge (`W ≥ k/2`) and for the bead measure (`c > 0`)
  in the strip chart; there `a_0` is the radial process, for all continuous radial processes at once. -/
theorem anc_6_1 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∃ R : ℕ → Fld leftStrip → ℝ, (∀ n, Measurable (R n)) ∧
      (∀ (U : Window) (K : ℂ → ℂ → ℝ), S03F1.Model U K →
        ∀ (Ω : Type) (𝒟 : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω) (G : Ω → Fld U)
          (F : Ω → ℂ → ℂ) (m : ℕ) (p : Ω → Fin m → ℂ) (c : Ω → Fin m → ℝ) (A : Ω → ℝ),
        FreeGiven 𝒟 P U K (fun _ _ => 0) G →
        (∀ z ∈ points quantumStrip, Measurable[𝒟] fun ω => F ω z) →
        (∀ j, Measurable[𝒟] fun ω => p ω j) → (∀ j, Measurable[𝒟] fun ω => c ω j) →
        (∀ᵐ ω ∂P, Conf (F ω) quantumStrip U ∧ ∀ j, p ω j ∉ F ω '' points quantumStrip) →
        ∀ᵐ ω ∂P, ∀ H : Fld quantumStrip,
          H = chg γ quantumStrip (F ω) (G ω) +
            regular quantumStrip (fun z => ∑ j, c ω j * Real.log ‖F ω z - p ω j‖ + A ω) →
          GoodModes H ∧ ReadLeft R H) ∧
      (∀ W, γ ^ 2 / 2 ≤ W → ∀ᵐ h ∂thickField γ W,
        GoodModes (toStrip γ h) ∧ ReadLeft R (toStrip γ h)) ∧
      (∀ c, 0 < c → ∀ᵐ h ∂beadMeasure γ c,
        GoodModes (toStrip γ h) ∧ ReadLeft R (toStrip γ h)) ∧
      ∀ᵐ Y ∂gaussField hWin latH, ∀ X : ℝ → ℝ, Continuous X →
        IsMode 0 (toStrip γ (radField γ X Y)) X :=
  MoT.Sk06.lemma_6_1 hγ

end MoT.Anc
