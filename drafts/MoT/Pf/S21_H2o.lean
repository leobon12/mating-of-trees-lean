import MoT.Sec21H1

/-!
# The one new open statement behind 21.H2: the banks of the blocks at a time (`h21_2_banks`)

This is 19.N19.1 (the lengths of the walls are those of the banks of the pieces), 19.N19.3 (the order along the wall is the
order in which the curve visits the pieces) and 19.N19.4 (the walk of colour `i` is the bank of colour `i`), at every time
of a countable list instead of time `0`, and for every choice of charts. The point of the walk at length `l` is written as
`lengthWalk`. The text is that of `docs/reading/sections-21-22.md`, node H2, "laws and lengths of section 4".
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sec21H

open MoT MoT.Sfc

/-- `V'` is visited before `V`. -/
def Earlier (c : Contour) (a : ℝ) (e : Side) (V' V : Region) : Prop :=
  ∀ u ∈ timesIn c a e V', ∀ v ∈ timesIn c a e V, u < v

/-- The total bank length, on the side `σ`, of the blocks visited before `V`. -/
def bankBefore (γ : ℝ) (h : PlaneField) (c : Contour) (a : ℝ) (e : Side) (F : Region → SphereMap) (σ : Side)
    (V : Region) : ℝ≥0∞ :=
  ∑' V' : {V' : Region // IsComp (onSphere (win (halfImage c a e))) V' ∧ V' ≠ V ∧ Earlier c a e V' V},
    bankTotal γ (chg γ hWin (localCoord (F V'.1)) h) σ

/-- What holds of the chart `f` of one block `V`: the filling has one point of the closed half-plane at each time and reaches
`∞` only at the end (`f` itself need not be one to one on the boundary, `shortcuts/blocks-not-jordan.md`), the bank length of the side `σ` is a continuous strictly increasing function of the point, the length before the block is
finite, and the point of the bank at length `r` is the point of the walk at the length before the block plus that of the bank. -/
structure BankChart (γ : ℝ) (h : PlaneField) (c : Contour) (a : ℝ) (e i : Side) (F : Region → SphereMap)
    (V : Region) : Prop where
  single : ∀ u w w', (w, u) ∈ landing c a e (F V) → (w', u) ∈ landing c a e (F V) → w = w'
  last : ∀ u, (pole, u) ∈ landing c a e (F V) → ∀ v ∈ timesIn c a e V, v ≤ u
  before : bankBefore γ h c a e F (chartSide e i) V < ⊤
  fin : ∀ r, bankLen γ (chg γ hWin (localCoord (F V)) h) (chartSide e i) (Ioc 0 r) < ⊤
  cont : ContinuousOn (fun r => bankLen γ (chg γ hWin (localCoord (F V)) h) (chartSide e i) (Ioc 0 r)) (Ici 0)
  mono : StrictMonoOn (fun r => bankLen γ (chg γ hWin (localCoord (F V)) h) (chartSide e i) (Ioc 0 r)) (Ici 0)
  walk : ∀ r, 0 ≤ r → F V (realPt ((chartSide e i).sign * r)) =
    pt (lengthWalk c.η (fun t => coord i (lengthPair γ h c t)) a
      (bankBefore γ h c a e F (chartSide e i) V +
        bankLen γ (chg γ hWin (localCoord (F V)) h) (chartSide e i) (Ioc 0 r)).toReal)

/-- **The banks at a time.** Every block has a chart; for every choice of charts and both colours, every block is as in
`BankChart`, and the banks leave no length of the walk. -/
theorem h21_2_banks (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (T : ℕ → ℝ) :
    ∀ᵐ x ∂P, ∀ a ∈ range T ∪ range ((↑) : ℚ → ℝ), ∀ (e : Side),
      let η := quantumCurve γ (h x) (ξ x)
      let W := onSphere (win (halfImage η a e))
      (∀ V, IsComp W V → ∃ f b, BlockChart (outward η a e) V f b) ∧
      ∀ F : Region → SphereMap, (∀ V, IsComp W V → ∃ b, BlockChart (outward η a e) V (F V) b) → ∀ i : Side,
        (∀ V, IsComp W V → BankChart γ (h x) η a e i F V) ∧
        ∀ᵐ l : ℝ, 0 < l → ∃ V, IsComp W V ∧ ∃ r > 0, ENNReal.ofReal l =
          bankBefore γ (h x) η a e F (chartSide e i) V +
            bankLen γ (chg γ hWin (localCoord (F V)) (h x)) (chartSide e i) (Ioc 0 r) := by
  sorry

end MoT.Sec21H
