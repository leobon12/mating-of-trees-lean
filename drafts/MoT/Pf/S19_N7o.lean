import MoT.SfcCone
import MoT.SrfOpen

/-!
# 19.N19.7: the open statements used by the proof of Theorem 19.3

No proofs here. Besides these, the proof uses the typed statements `MoT.Sfc.prop19_1` and `MoT.Sfc.lemma18_1` as they stand.

Not typed before, to be read:
* `n19_7_scale`: the scaling of the increments (the field `h + b`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N7o

/-- **Scaling of the increments.** -/
theorem n19_7_scale (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (c : ℝ) (hc : 0 < c) :
    let D := fun (t : ℝ) x =>
      let η := quantumCurve γ (h x) (ξ x)
      ((increment γ (h x) η .left 0 t, increment γ (h x) η .right 0 t) : ℝ × ℝ)
    IdentDistrib (D (c ^ 2)) (fun x => c • D 1 x) P P := by
  sorry

end MoT.Pf.S19_N7o
