import MoT.SfcCone
import MoT.LevCone

/-!
# 22.C1: residual times are the simultaneous records (statements; the proofs are open)

`docs/reading/sections-21-22.md`, C1; `paper/proof.tex`, "Simultaneous minima in a thin half". `2 < k < 4`, `k = γ²`.
Used by 22.C3, 24.N1, 27.U1, 31.B1.

No new words. `IsHalf`, `IsBlock`, `outward`, `halfImage`, `lengthPair` are typed in `MoT.Sfc`; `simMin`, `IsGap`,
`IsStableSub` in `MoT.Lev`; bank lengths are `bankTotal`.

* "Typical cut": one event, then all rational `a` and both sides `e`. `e = .right` is the future, `e = .left` the past.
* The clock of the half is `u ≥ 0`, the time `a + e.sign * u`; `z u = Z (a + e.sign * u) - Z a`. The set `F` of the text is
  `simMin z`: the simultaneous running minima of the two coordinates (for the past, the minimum over `[t, a]`).
* A bead is a component `V` of the interior of the half-image. Its traversal interval is `(c V, d V)`, the first and last
  `u` at which the curve is in `V`; the curve touches the boundary of `V` in between.
* "The point at a record time is the pinch with bank coordinates `-z`": `-z_i t` is the total length of one bank of all beads
  closed by the time `t`. The bank of colour `i` is `i` in the future and `i.opp` in the past ("colours exchanged").
* "The label is the inverse local time of the area subordinator": `F` is the closed range of a stable subordinator of index
  `1 - 2 / γ²`. The constant of the local time is absorbed, so that the Laplace exponent is `q ^ (1 - 2 / γ²)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open IGBlueprint MoT.Sfc MoT.Lev

namespace MoT

/-- **22.C1**, the set: the records are the complement of the open traversal intervals of the beads, each interval is a gap,
different beads have disjoint intervals, different records have different pairs, and the pairs of records are Lebesgue null in
each coordinate. -/
theorem c22_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hthin : 2 < γ ^ 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, ∀ (a : ℚ) (e : Side),
      let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      let z : ℝ≥0 → ℝ × ℝ := fun u => Z (a + e.sign * u) - Z a
      let W := onSphere (win (halfImage η a e))
      let S : Region → Set ℝ≥0 := fun V => {u | pt (η.η (a + e.sign * u)) ∈ V}
      simMin z = (⋃ (V : Region) (_ : IsComp W V), Ioo (sInf (S V)) (sSup (S V)))ᶜ ∧
      (∀ V, IsComp W V → BddAbove (S V) ∧ IsGap (simMin z) (sInf (S V)) (sSup (S V))) ∧
      (∀ V V', IsComp W V → IsComp W V' → V ≠ V' →
        Disjoint (Ioo (sInf (S V)) (sSup (S V))) (Ioo (sInf (S V')) (sSup (S V')))) ∧
      InjOn z (simMin z) ∧
      ∀ i, volume ((fun t => coord i (z t)) '' simMin z) = 0 := by
  sorry

/-- **22.C1**, the pinch: every bead has a chart, and at a record time each coordinate of `-z` is the total length of the bank of
that colour of the beads closed before. -/
theorem c22_1_pinch (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hthin : 2 < γ ^ 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, ∀ (a : ℚ) (e : Side),
      let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      let z : ℝ≥0 → ℝ × ℝ := fun u => Z (a + e.sign * u) - Z a
      let W := onSphere (win (halfImage η a e))
      let S : Region → Set ℝ≥0 := fun V => {u | pt (η.η (a + e.sign * u)) ∈ V}
      (∀ V, IsComp W V → ∃ p, IsBlock γ (h x) (outward η a e) V p) ∧
      ∀ p : Region → Dec hWin 1, (∀ V, IsComp W V → IsBlock γ (h x) (outward η a e) V (p V)) →
        ∀ t ∈ simMin z, ∀ i, coord i (z t) ≤ 0 ∧
          ENNReal.ofReal (-coord i (z t)) =
            ∑' V : {V : Region // IsComp W V ∧ sSup (S V) ≤ t}, bankTotal γ (p V.1).1 (e.select i.opp i) := by
  sorry

/-- **22.C1**, the index: the set of records is the closed range of a stable subordinator of index `1 - 2 / γ²`, the area of
the beads as a function of the local time. -/
theorem c22_1_index (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hthin : 2 < γ ^ 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℚ) (e : Side) :
    ∃ T : ℝ≥0 → Ω → ℝ, IsStableSub (1 - 2 / γ ^ 2) 1 T P ∧
      ∀ᵐ x ∂P,
        let η := quantumCurve γ (h x) (ξ x)
        let Z := lengthPair γ (h x) η
        let z : ℝ≥0 → ℝ × ℝ := fun u => Z (a + e.sign * u) - Z a
        NNReal.toReal '' simMin z = closure (range fun v => T v x) := by
  sorry

end MoT
