import MoT.SfcCone

/-!
# 20.N20.5: the coded tree (statement, no proof)

Reading: `docs/reading/sections-17-20.md`, N20.5; map node 20.N20.5. The seven clauses are, word for word, the fields
`cont`, `low`, `dist`, `net`, `glue`, `contMap`, `ray` of `MoT.Sfc.TreeOf` (`drafts/MoT/SfcInverse.lean`), for `Z^i` of the
boundary length pair and `S` the visits of the dense list, so that N20.6 can fill `TreeOf` from this and `merge`, `inner`,
`walks`. The last sentence of the map row (cuts at deterministic and typical times placed at their vertex) is not a field
of `TreeOf` and is not typed here.

Inputs: `quantum_clock`, `lemma18_1`, `thm19_3` (anchors), 20.N20.1, 20.N20.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint

namespace MoT.Sfc

/-- **20.N20.5.** -/
theorem n20_5 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (hz : DenseRange z) :
    ∀ᵐ x ∂P,
      let η := quantumCurve γ (h x) (ξ x)
      let S := markTimes η z
      ∀ i : Side,
        let Z := fun t => coord i (lengthPair γ (h x) η t)
        Continuous Z ∧
        (Tendsto (fun t => sInf (Z '' Icc 0 t)) atTop atBot ∧
          Tendsto (fun t => sInf (Z '' Icc t 0)) atBot atBot) ∧
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → let A := walk (γ ^ 2) η s i; let B := walk (γ ^ 2) η t i
          treeDist Z s t = (wallLen γ (h x) A (Icc 0 (A.merger B).1)).toReal +
            (wallLen γ (h x) B (Icc 0 (A.merger B).2)).toReal) ∧
        (∀ s ∈ S, ∀ t ∈ S, increment γ (h x) η i s t = Z t - Z s) ∧
        (∀ s t, (s, t) ∈ treeRel Z → η.η s = η.η t) ∧
        (∀ a b, ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, treeDist Z s t < δ → ‖η.η s - η.η t‖ < ε) ∧
        ∀ t ∈ S, ∀ a ∈ Ico (0 : ℝ) 1, let A := walk (γ ^ 2) η t i
          A.run a = pt (lengthWalk η.η Z t (wallLen γ (h x) A (Icc 0 a)).toReal) := by
  sorry

end MoT.Sfc
