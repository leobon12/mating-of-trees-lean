import MoT.SfcCone

/-!
# 23.C3, large windows: `P(diam η[-T,T] ≥ R) ≤ C R^(-c)` (typed statement; body open)

Reading: `docs/reading/section-23.md`, node C3; text: proof of the lemma on the summable bound (`l:powercost`), the tail of large
diameters. `η = quantumCurve γ (h x) (ξ x)`, the field in the chart of `coneField` (first hit), the same chart as in 23.C2.
Outside the unit disk the radial part of this chart is Brownian motion with drift `Q - γ > 0`, without conditioning, so the area
of a disk near the circle of radius `R` is large; the text's last-zero chart is not needed.

`diam` is the honest diameter: `η` is continuous almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Sec23

open MoT.Sfc

/-- **23.C3.** The image of a fixed quantum time window has a large diameter with polynomially small probability. -/
theorem c3_large_window {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (T : ℝ) (hT : 0 < T) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ R : ℝ, 1 ≤ R →
      P {x | R ≤ Metric.diam ((quantumCurve γ (h x) (ξ x)).η '' Icc (-T) T)} ≤ ENNReal.ofReal (C * R ^ (-c)) := by
  sorry

end MoT.Sec23
