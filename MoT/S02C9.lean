import MoT.S02C9L

/-!
# 2.C9: the sampled path is a pair of independent spectrally positive stable processes (proofs)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Pf.S02_C0
open scoped NNReal ENNReal

namespace MoT.S02C9

theorem sampled_index : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ}
    (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P),
    β = expo ρ / 2 ∧ β < 1 ∧ 1 < expo ρ ∧ expo ρ < 2 := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ
  obtain ⟨n, _, e, h⟩ := exists_sett hσ hρ hZ h𝓕 hβ hℓ
  exact ⟨e, h.h1, h.hp⟩

theorem sampled_stable : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ}
    (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P),
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ≥0, 0 < a →
      IsPosStablePair (expo ρ) (c / a) (fun v ω => Z (invR (fun t => a * ℓ t ω) v) ω) P := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ
  obtain ⟨n, _, -, h⟩ := exists_sett hσ hρ hZ h𝓕 hβ hℓ
  obtain ⟨c, hc0, hc⟩ := exists_exit h.hG hσ h.hρ' h.hp
  refine ⟨c, hc0, fun a ha => ?_⟩
  have e : (fun v ω => Z (invR (fun t => a * ℓ t ω) v) ω) = fun v => smp Z ℓ (v / a) := by
    funext v ω
    rw [smp, ← invR_mul (path ℓ ω) ha v]
    rfl
  rw [e]
  exact pair_speed (pair h hc0 hc) ha

theorem sampled_jumps : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ}
    (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P),
    ∀ᵐ ω ∂P, ∀ v, jump (fun u => Z (invR (path ℓ ω) u) ω) v = sampledJump (path ℓ ω) (path Z ω) v ∧
      (v ∈ gapLabels (path ℓ ω) → sampledJump (path ℓ ω) (path Z ω) v ∈ axes) ∧
      (v ∉ gapLabels (path ℓ ω) → sampledJump (path ℓ ω) (path Z ω) v = 0) := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ
  obtain ⟨n, _, -, h⟩ := exists_sett hσ hρ hZ h𝓕 hβ hℓ
  exact jumps h

theorem sampled_same : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ}
    (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P),
    ∃ (Φ : Measure (ℝ≥0 × (ℝ × ℝ)) → ℝ≥0 → ℝ × ℝ) (Ψ : (ℝ≥0 → ℝ × ℝ) → Measure (ℝ≥0 × (ℝ × ℝ))), Measurable Φ ∧ Measurable Ψ ∧
      ∀ᵐ ω ∂P, (fun v => Z (invR (path ℓ ω) v) ω) =
          Φ (markMeasure (gapLabels (path ℓ ω)) (sampledJump (path ℓ ω) (path Z ω))) ∧
        markMeasure (gapLabels (path ℓ ω)) (sampledJump (path ℓ ω) (path Z ω)) = Ψ (fun v => Z (invR (path ℓ ω) v) ω) := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ
  obtain ⟨n, _, -, h⟩ := exists_sett hσ hρ hZ h𝓕 hβ hℓ
  obtain ⟨c, hc0, hc⟩ := exists_exit h.hG hσ h.hρ' h.hp
  exact same h hc0 hc

open scoped Real Classical in
/-- With the index: `Lev.theorem_2_4`, the case `θ > π/2`. -/
theorem theorem_2_4 : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P),
    β = expo ρ / 2 ∧ ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ≥0, 0 < a →
      IsPosStablePair (expo ρ) (c / a) (fun v ω => Z (invR (fun t => a * ℓ t ω) v) ω) P := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ
  exact ⟨(sampled_index hσ hρ hZ h𝓕 hβ hℓ).1, sampled_stable hσ hρ hZ h𝓕 hβ hℓ⟩

end MoT.S02C9
