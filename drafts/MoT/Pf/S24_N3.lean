import MoT.Pf.S24_N3d
import MoT.Pf.S24_N2

/-!
# 24.N3 = Lemma 24.1 (`MoT.Lev.lemma_24_1`)
-/

set_option autoImplicit false
noncomputable section

namespace MoT.Sec24N3

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- **Lemma 24.1.** -/
theorem lemma_24_1 (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P) :
    ∃ C : ℝ≥0, 0 < C ∧
      (∀ s : ℝ≥0, 0 < s → ∀ Φ : ℝ≥0 × C(ℝ≥0, ℂ) → ℝ≥0∞, Measurable Φ →
        potInt P ℓ (fun ω T => if s < T then Φ (T, window (backPath σ ρ (path Z ω) T) s (T - s)) else 0) =
          C * ∫⁻ T in Ioi s, (∫⁻ y in sector (angle ρ), ENNReal.ofReal (entrance (expo ρ) s y) *
            killedInt (angle ρ) (T - s) y (fun x => Φ (T, x))) ∂leb) ∧
      ∀ ψ : ℂ → ℝ≥0∞, Measurable ψ →
        potInt P ℓ (fun ω T => ψ (whiten σ ρ (-Z T ω))) =
          C * ∫⁻ y in sector (angle ρ), ψ y * ENNReal.ofReal (potDens (expo ρ) y) :=
  lemma_24_1_of_occ hσ hρ hZ hℓ (MoT.Pf.S24_N2.occTendsto hσ hρ hZ h𝓕 hβ hℓ)

end MoT.Sec24N3
