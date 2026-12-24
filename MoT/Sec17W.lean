import MoT.SrfOpen
import MoT.SfcCurve

/-!
# N17.W: a smooth function added to the cone field (typed statements)

Reading: the proof of Theorem 1.9 (`eq:clockweyl`, and the paragraph on shifts of `h` by small multiples of bumps supported away
from `0` and the unit circle). Uses `coneField`, `planeArea`, `AreaReadings` (drafts `Srf*`), `Contour`, `clocked`, `MeasureTime`
(drafts `Sfc*`), `IGBlueprint.tv`.

* The area rule of `h + f` for all `f` at once is not typed again: it is `GEN.ae_cone_area` (field `add` of `AreaReadings`);
  `planeArea_add` carries it to the plane field.
* `clock_withDensity`: the clock of `h + f` is the corresponding change of time of the same curve. The curve of the clock of `h`
  comes from `Pf.S17_N17_3.quantum_clock`.
* `tv_shift`: the law of the cone field changes little in total variation, for small multiples of finitely many bumps.
* `ac_shift`: absolute continuity of the shifted law, under a sign condition. The condition cannot be dropped: inside the unit disc
  the radial process is negative (the chart is the first hit of its level), and adding a bump with positive circle averages
  there gives positive probability to an event of probability zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical

namespace MoT.Sec17N17W

/-- The area of `h + f` is `e^{γ f}` times the area of `h`. -/
theorem planeArea_add (γ : ℝ) (h : PlaneField) (hA : AreaReadings γ (restrictField deletedPlane h)) (f : ℂ → ℝ)
    (hf : Continuous f) (hs : HasCompactSupport f) :
    planeArea γ (h + regular ⊤ f) = (planeArea γ h).withDensity fun z => ENNReal.ofReal (Real.exp (γ * f z)) := by
  sorry

/-- **The clock of `h + f`.** If `a` is parametrized by `μ`, then parametrizing by `e^{γ f} μ` is the change of time
`t ↦ T(t) = ∫_0^t e^{γ f(a(v))} dv` of `a`. -/
theorem clock_withDensity (γ : ℝ) (μ : Measure ℂ) (a : Contour) (σ : ℝ ≃o ℝ) (hσ : σ 0 = 0) (ha : Continuous a.η)
    (hμ : MeasureTime μ a) (f : ℂ → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ (∀ t, τ.symm t = ∫ v in (0 : ℝ)..t, Real.exp (γ * f (a.η v))) ∧
      clocked (μ.withDensity fun z => ENNReal.ofReal (Real.exp (γ * f z))) (retime a σ) = retime a τ := by
  sorry

/-- **Small bumps change the law of the cone field little in total variation.** -/
theorem tv_shift (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (n : ℕ) (f : Fin n → PlaneTest)
    (hf : ∀ i, tsupport (f i) ⊆ {z : ℂ | z ≠ 0 ∧ ‖z‖ ≠ 1}) :
    Tendsto (fun u : Fin n → ℝ => IGBlueprint.tv
        ((coneField γ W).map fun h => h + regular ⊤ (fun z => ∑ i, u i * f i z)) (coneField γ W))
      (𝓝 0) (𝓝 0) := by
  sorry

/-- **Absolute continuity of the shifted law**, if the circle averages of the bump are not positive inside the unit disc. -/
theorem ac_shift (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (f : PlaneTest)
    (hf : tsupport f ⊆ {z : ℂ | z ≠ 0 ∧ ‖z‖ ≠ 1})
    (hsign : ∀ r ∈ Ioo (0 : ℝ) 1, ∫ θ in (0 : ℝ)..2 * π, f (circleMap 0 r θ) ≤ 0) :
    (coneField γ W).map (fun h => h + regular ⊤ f) ≪ coneField γ W := by
  sorry

end MoT.Sec17N17W
