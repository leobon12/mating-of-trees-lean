import MoT.SfcCone



/-!
# 20.N20.3: no jump at the merger (statement, no proof)

Reading: `docs/reading/sections-17-20.md`, N20.3; map node 20.N20.3, which also asks for the point of the first visit of a
prescribed point (first conjunct: the continuous version there is the net length).

`τ` is any Borel landing time with the property of 20.N20.2 (`Section20.N20-2`): the hypothesis `hτ` is its conclusion, word for
word, so that `n20_2` gives such a `τ`. It is a time of the curve alone, in area time; in quantum time it is
`clock (planeArea γ (h x)) (ξ x) (τ (ξ x))` (`quantum_clock`). The approach by intervals is needed: the merger point may be
visited more than once.

Inputs: `lemma18_1`, `thm19_3` (anchors), 20.N20.2, 20.N20.1 (`Section20.N20-1`), 18.N18.6, 17.N17.7, 17.N17.W, Cameron-Martin.
Check: put the file into drafts/MoT and run mot-lean.sh.

The last two clauses of `hτ` say which visit of the merger point is meant: the walk of `v (a q)` joins that of `v n` before
the merger of the walks of `n` and `m`, and the walk of `v (b q)` joins that of `v n` at this merger, not before (positions on
the walk of `n`, no points: a walk from an interior time may pass a point twice, and the joining path alone does not say
which visit is meant).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint

namespace MoT.Sfc

/-- **20.N20.3.** -/
theorem n20_3 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (hz : DenseRange z) (n m : ℕ) (i : Side)
    (τ : Contour → ℝ) (hτm : Measurable τ)
    (hτ : ∀ᵐ c ∂curveLaw γ,
      let v := fun q : ℕ => c.through (z q)
      let W := fun t : ℝ => walk (γ ^ 2) c t i
      let p := (W (v n)).run ((W (v n)).merger (W (v m))).1
      v n < v m →
        τ c ∈ Icc (v n) (v m) ∧ pt (c.η (τ c)) = p ∧
        ∃ a b : ℕ → ℕ, Monotone (fun q => v (a q)) ∧ Antitone (fun q => v (b q)) ∧
          (∀ q, v (a q) ∈ Icc (v n) (τ c) ∧ v (b q) ∈ Icc (τ c) (v m)) ∧
          Tendsto (fun q => v (a q)) atTop (𝓝 (τ c)) ∧ Tendsto (fun q => v (b q)) atTop (𝓝 (τ c)) ∧
          ∀ q, p ∈ ((W (v (a q))).joinPath (W (v (b q)))).trace ∧
            (v (a q) = v n ∨ ((W (v n)).merger (W (v (a q)))).1 < ((W (v n)).merger (W (v m))).1) ∧
            ((W (v n)).merger (W (v (b q)))).1 = ((W (v n)).merger (W (v m))).1) :
    ∀ᵐ x ∂P,
      let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      let s := η.through (z n)
      let A := walk (γ ^ 2) η s i
      let B := walk (γ ^ 2) η (η.through (z m)) i
      coord i (Z s) = increment γ (h x) η i 0 s ∧
        ((ξ x).through (z n) < (ξ x).through (z m) →
          coord i (Z (clock (planeArea γ (h x)) (ξ x) (τ (ξ x)))) =
            coord i (Z s) - (wallLen γ (h x) A (Icc 0 (A.merger B).1)).toReal) := by
  sorry

end MoT.Sfc
