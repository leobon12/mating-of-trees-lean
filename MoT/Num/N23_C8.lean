import MoT.Num.N23_C8Mean
import MoT.Num.N23_C8Start
import MoT.Num.N23_C8Full

/-! # Every arc of the chord has positive content

Three steps. (i) The mean of the limit on a square is positive: the lower one-point bound, and the scaled areas are bounded in
`L²`. (ii) The arcs near the start have positive content: by scaling, the probability of positive mass in the half-disc of radius
`ρ` about `0` does not depend on `ρ`; it is positive by (i); the event for all `ρ` is a germ event, so its probability is one.
(iii) The curve is cut at the fixed clock levels `q > 0`, `q` rational (`IGBlueprint.Lib.N1_1.clockStop q`, valid by
`clockStop_valid`); for a curve of clock length `L` the times `q / L` are dense in `(0,1)`. A cut at a multiple of the whole length
would not be a valid stop, since the past does not determine `L`. The rest is the image of a fresh chord under a conformal chart
(`IGBlueprint.Lib.StrongMarkov.restart_bare_of_pos`), and the change of chart for contents (`content_change_of_chart`) carries
(ii) to it; the chart is holomorphic and one to one on the open half-plane, which holds the arcs of the fresh chord between
interior times.

The chart is not normalised, and the component `U` of the rest may be any one; neither matters for positivity. The restart
theorem gives the conditional law of the rest on rectangles only, and contents are tied to `m` only almost surely for the law of
the chord. So the event for the rest is replaced by a Borel set of curves (`C8.Thin`).

The zero-one law for the curve needs no Brownian motion here: `germ_chord` below is a special case of a theorem of the library. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint

namespace MoT.N23

/-- The zero-one law for events which every initial stub of the chord decides. -/
theorem germ_chord {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {T : Set Curve} (hT : Lib.N6_3.Germ Lib.N6_3.stubSeq T) :
    adjLaw (γ ^ 2) 0 0 T = 0 ∨ adjLaw (γ ^ 2) 0 0 T = 1 :=
  Lib.N6_3.adj_germ_zeroOne (γ ^ 2) 0 0 (pow_pos hγ.1 2) (by norm_num) (by norm_num) T hT

/-- (i) **The mean on every square is positive.** -/
theorem mean_boxLim_pos {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (h1 : OnePoint γ) (h4 : StepBound γ)
    (h5 : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, BoxLimits (dim γ) A) (n j : ℤ) (k : ℕ) (hk : 0 < k) :
    0 < ∫⁻ A, boxLim (dim γ) A (dyadicSquare n j k) ∂adjLaw (γ ^ 2) 0 0 :=
  C8.mean_pos hγ h1 h4 h5 n j k hk

/-- (ii) **The arcs near the start have positive content.** -/
theorem ae_start_pos {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    (hpos : ∀ (n j : ℤ) (k : ℕ), 0 < k → 0 < ∫⁻ A, boxLim (dim γ) A (dyadicSquare n j k) ∂adjLaw (γ ^ 2) 0 0)
    (h7 : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∃ m : Measure ℝ, IsArcMeasure (dim γ) A m ∧ BoxMass (dim γ) A m) :
    ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∀ m : Measure ℝ, IsArcMeasure (dim γ) A m → ∀ t ∈ Ioo (0 : ℝ) 1, 0 < m (Ioo 0 t) :=
  C8.start_pos hγ hpos h7

/-- (iii) **Every arc has positive content.** -/
theorem ae_full {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    (h7 : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∃ m : Measure ℝ, IsArcMeasure (dim γ) A m)
    (hstart : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∀ m : Measure ℝ, IsArcMeasure (dim γ) A m →
      ∀ t ∈ Ioo (0 : ℝ) 1, 0 < m (Ioo 0 t)) :
    ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∀ m : Measure ℝ, IsArcMeasure (dim γ) A m →
      ∀ s t : ℝ, 0 < s → s < t → t < 1 → 0 < m (Icc s t) :=
  C8.full hγ h7 hstart

end MoT.N23

#print axioms MoT.N23.mean_boxLim_pos
#print axioms MoT.N23.ae_start_pos
#print axioms MoT.N23.ae_full
