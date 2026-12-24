import MoT.SfcCone

/-!
# 20.N20.4: the minimum formula (statement, no proof)

Reading: `docs/reading/sections-17-20.md`, N20.4; map node 20.N20.4 (equation `treeheight` of the text). For all pairs of
marks `s < t` and both colours `i`, the minimum of `Z^i` over `[s,t]` is `Z^i_s` minus the length of the walk from `s` up to
its merger with the walk from `t`, and this is also `Z^i_t` minus the length of the walk from `t` up to there.

Times are quantum times: `s` and `t` are the visits of two points of the list by the quantum curve, so `s < t` is the order
in which they are visited. All pairs are on one event.

Inputs: `thm19_3` (anchor), 20.N20.2 and 20.N20.3 (the minimum is attained and is at most the right side), 18.N18.6 (the
walk from an intermediate mark passes through the merger), 19.N19.7.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint

namespace MoT.Sfc

/-- **20.N20.4.** -/
theorem n20_4 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (hz : DenseRange z) :
    ∀ᵐ x ∂P,
      let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      ∀ (n m : ℕ) (i : Side),
        let s := η.through (z n)
        let t := η.through (z m)
        let A := walk (γ ^ 2) η s i
        let B := walk (γ ^ 2) η t i
        s < t →
          IsLeast ((fun u => coord i (Z u)) '' Icc s t)
              (coord i (Z s) - (wallLen γ (h x) A (Icc 0 (A.merger B).1)).toReal) ∧
            coord i (Z s) - (wallLen γ (h x) A (Icc 0 (A.merger B).1)).toReal =
              coord i (Z t) - (wallLen γ (h x) B (Icc 0 (A.merger B).2)).toReal := by
  sorry

end MoT.Sfc
