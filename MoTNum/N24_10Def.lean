import MoT.Num.N24_8Def
import MoT.Sk24tJoin
import MoT.S26BC
import MoT.Sk26tDef
import MoT.Sk26b

/-!
# 24.10: the words of the statement

`paper/proof.tex`, lines 12564 to 12576 (label `l:coalesce`): thin interval images of the filling, the charts of 24.6, and the tagged curve in such a
chart. A chart of this kind exists (`exists_diskChart`, from 24.6).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint BoundedContinuousFunction
open scoped NNReal ENNReal Real Classical

namespace MoT.Num

open MoT.Sfc MoT.Lev MoT.Sk24 MoT.Sk24t MoT.Sk26 MoT.Sk26t

/-- Some closed interval image of the curve `A` of the closed disk has diameter at least `δ` and contains no closed disk of radius `r`. -/
def ThinInterval (A : Curve) (δ r : ℝ) : Prop :=
  ∃ s ∈ unitInterval, ∃ t ∈ unitInterval, s ≤ t ∧ δ ≤ Metric.diam (pt ⁻¹' (A.run '' Icc s t)) ∧
    ∀ z, ¬ Metric.closedBall z r ⊆ pt ⁻¹' (A.run '' Icc s t)

/-- **`H` is a chart function of 24.6**: in the coordinates `e^H (ζ - e)`, tag at `0`, the observations of the long tagged beads converge to those of the disk. There is one by
`Sk24t.thm24_6` (`exists_diskChart`). -/
def DiskChart (γ : ℝ) (H : HField → ℝ) : Prop :=
  Measurable H ∧ ∀ φ : ℕ → C(Sph, ℝ), (∀ R : ℝ, AEMeasurable (fun q => tagObs γ φ H R (atTag γ 1 q)) (tagBead γ)) ∧
    ∀ Φ : Obs →ᵇ ℝ, Tendsto (fun R : ℝ => ∫ q, Φ (tagObs γ φ H R (atTag γ 1 q)) ∂ProbabilityTheory.cond (tagBead γ) (longBead γ R)) atTop
      (𝓝 (∫ h, Φ (diskObs γ φ h) ∂ProbabilityTheory.cond (diskField γ 2) {h | 1 < perimeter γ h}))

theorem exists_diskChart {γ : ℝ} (hγ : Zip.Range γ) : ∃ H, DiskChart γ H := (thm24_6 hγ).2.2.1

variable {Ω : Type} [MeasurableSpace Ω]

/-- **`(c, d)` is the tagged curve of the experiment `q` at the scale `R`, with its duration, in the closed disk coordinates of 24.6.** `F` is the chart of the tagged bead from `ℍ`, opening mark `0`,
closing mark `∞`, `k` the field and `β` the curve in it; `t` is the tag, at the length `u Y` of the right bank of the prefix. The coordinate is `e^H (ζ - e)` after the
dilation which puts the tag at `e`, then the Cayley map: tag at `-1`, closing mark at `1`, and the opening mark tends to `1`. The time is the area divided by `R²`,
from the opening of the bead on; `d` is the duration; after it `c` is constant. -/
def IsTaggedCurve (γ : ℝ) (h : Ω → PlaneField) (η : Ω → Contour) (m : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (H : HField → ℝ) (R : ℝ) (q : Exper Ω)
    (c : C(ℝ≥0, ℂ)) (d : ℝ) : Prop :=
  ∃ (F : SphereMap) (k : HField) (β : ℝ → Sph) (t : ℝ),
    S26B.Lift γ (h q.1.1) (η q.1.1) (tagOpen m Z q) (tagClose m Z q) F k β ∧ β (tagOpen m Z q) = pt 0 ∧ β (tagClose m Z q) = pole ∧
    0 < t ∧ bankLen γ k .right (Ioc 0 t) = ENNReal.ofReal (q.2 * bankY Z q.1 - bankY Z (q.1.1, tagOpen m Z q)) ∧
    d = ((tagClose m Z q : ℝ) - tagOpen m Z q) / R ^ 2 ∧
    ∀ u : ℝ≥0, c u = cayley (translate (-(Real.exp (H (atTag γ 1 (k, t))) * Real.exp 1 : ℝ)) (dilation (Real.exp (H (atTag γ 1 (k, t))) * Real.exp 1 / t)
      (β (tagOpen m Z q + R ^ 2 * min (u : ℝ) d))))

end MoT.Num
