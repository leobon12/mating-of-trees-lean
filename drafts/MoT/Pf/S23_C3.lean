import MoT.Pf.S23_C3b
import MoT.Pf.S23_P7

/-!
# 23.C3, large windows

The large windows estimate, from the reduction to the disk in every interval image (`c3_of_holderDisk`) and node P7.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Pf.S23_C3

open MoT.Sfc

/-- **23.C3.** The image of a fixed quantum time window has a large diameter with polynomially small probability. -/
theorem c3_large_window {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (T : ℝ) (hT : 0 < T) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ R : ℝ, 1 ≤ R →
      P {x | R ≤ Metric.diam ((quantumCurve γ (h x) (ξ x)).η '' Icc (-T) T)} ≤ ENNReal.ofReal (C * R ^ (-c)) :=
  c3_of_holderDisk γ hγ (MoT.Pf.S23_P7.P7_holder γ hγ) P h ξ hC T hT

end MoT.Pf.S23_C3
