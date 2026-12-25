import MoT.Num.N23_C4OneAfterCore
import MoT.Num.N23_C4OneAfterLe

/-! # The one-point estimate after a stopping time

`κ ∈ (0,4)`, `λ = 1 - κ/8`. The curve lives in an open set `D` which `f` maps conformally onto the upper half-plane. Given the path
up to a stopping time `σ`, the rest of the curve is a chordal curve in what is left of `D`, and the one-point estimate holds there.
`slitRad` at the time `σ` is half the conformal radius of what is left, seen from `w`; by Koebe's quarter theorem the disc about `w`
with half of this radius is free. So the estimate is applied with `R = slitRad / 2`, and its condition `ε ≤ R / 2` reads
`4 ε ≤ slitRad`. Both statements are integrated over an event `A` of the past of `σ`. The times may be infinite outside of `A`.

The first estimate is proved in `N23_C4OneAfterCore`, from the formula for the restarted curve in `N23_C4Restart`. The upper bound
follows from it in `N23_C4OneAfterLe`. The one-point estimate at the start is the hypothesis `OnePointWith κ c₀ C₀ α`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal

namespace MoT.N23

open QuantumZipper

/-- The main term of the one-point estimate for the point `w` in what is left of the domain at time `t`, without its constant. -/
def leftGreen (κ : ℝ) (f : ℂ → ℂ) (U : ℝ → ℝ) (w : ℂ) (ε t : ℝ) : ℝ :=
  (ε / slitRad f U w t) ^ (1 - κ / 8) * sine (fwdMap U t (f w)) ^ (8 / κ - 1)

/-- **The one-point estimate after a stopping time**, with the constants and the rate of the estimate at the start. -/
theorem one_after {κ c₀ C₀ α : ℝ} (hκ : κ ∈ Ioo 0 4) (h1 : OnePointWith κ c₀ C₀ α) {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hS : Thm18Asm.LWFar.SMSetup P B 𝓕)
    {D : Set ℂ} {f : ℂ → ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hfb : BijOn f D {u | 0 < u.im}) {w : ℂ} (hw : w ∈ D)
    {ε : ℝ} (hε : 0 < ε) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A)
    (hAσ : ∀ᵐ ω ∂P, ω ∈ A → σ ω ≠ ⊤)
    (hAε : ∀ᵐ ω ∂P, ω ∈ A → 4 * ε ≤ slitRad f (drive κ B ω) w ((σ ω).untopD 0).toReal) :
    |P.real (A ∩ {ω | Hits D f (drive κ B ω) w ε}) -
        c₀ * ∫ ω in A, leftGreen κ f (drive κ B ω) w ε ((σ ω).untopD 0).toReal ∂P| ≤
      C₀ * ∫ ω in A, leftGreen κ f (drive κ B ω) w ε ((σ ω).untopD 0).toReal *
        (2 * ε / slitRad f (drive κ B ω) w ((σ ω).untopD 0).toReal) ^ α ∂P :=
  OneAfter.one_after_core hκ h1 hS hD hf hfb hw hε hσ hA hAσ hAε

/-- **The upper bound after a stopping time**, for every radius `ε`. The curve may have met the disc before the time `σ`. -/
theorem one_after_le {κ c₀ C₀ α : ℝ} (hκ : κ ∈ Ioo 0 4) (h1 : OnePointWith κ c₀ C₀ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
      {𝓕 : Filtration ℝ≥0 mΩ}, Thm18Asm.LWFar.SMSetup P B 𝓕 →
      ∀ {D : Set ℂ} {f : ℂ → ℂ}, IsOpen D → DifferentiableOn ℂ f D → BijOn f D {u | 0 < u.im} → ∀ {w : ℂ}, w ∈ D →
      ∀ {ε : ℝ}, 0 < ε → ∀ {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) {A : Set Ω}, MeasurableSet[hσ.measurableSpace] A →
      (∀ᵐ ω ∂P, ω ∈ A → σ ω ≠ ⊤) →
      P (A ∩ {ω | Hits D f (drive κ B ω) w ε}) ≤
        ∫⁻ ω in A, ENNReal.ofReal (C * (ε / slitRad f (drive κ B ω) w ((σ ω).untopD 0).toReal) ^ (1 - κ / 8)) ∂P :=
  one_after_le_of hκ h1 (by
    intro Ω mΩ P _ B 𝓕 hS D f hD hf hfb w hw ε hε σ hσ A hA hAσ hAε
    exact one_after hκ h1 hS hD hf hfb hw hε hσ hA hAσ hAε)

end MoT.N23
