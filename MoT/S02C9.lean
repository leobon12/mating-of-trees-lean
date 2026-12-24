import MoT.S02C9L
import MoT.S02C9M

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

theorem sampled_moments : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ}
    (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P)
    {n : Measure (C(ℝ≥0, ℝ × ℝ) × ℝ≥0)} [SigmaFinite n]
    (hn : IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path Z ω))) (leb.prod n) P),
    ∫⁻ q, Min.min ((⨆ u, ‖q.1 u‖ₑ) ^ 2) (⨆ u, ‖q.1 u‖ₑ) ∂n < ⊤ ∧
      ∀ δ : ℝ≥0, 0 < δ → IntegrableOn (fun q => q.1 q.2 - q.1 δ) {q | δ < q.2} n ∧
        ∫ q in {q | δ < q.2}, (q.1 q.2 - q.1 δ) ∂n = 0 := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ n _ hn
  exact moments (sett_of hσ hρ hZ h𝓕 hβ hℓ hn).2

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

theorem sampled_compensated : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ}
    (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) {c : ℝ}
    (hc : 0 < c) (hs : IsPosStablePair (expo ρ) c (fun v ω => Z (invR (path ℓ ω) v) ω) P) (i : ℝ × ℝ →L[ℝ] ℝ)
    (hi : i = ContinuousLinearMap.fst ℝ ℝ ℝ ∨ i = ContinuousLinearMap.snd ℝ ℝ ℝ),
    (∀ v : ℝ≥0, TendstoInMeasure P (fun (ε : ℝ) ω => largeSum (gapLabels (path ℓ ω))
        (fun w => i (sampledJump (path ℓ ω) (path Z ω) w)) ε v - v * (c * cStable (expo ρ) * ε ^ (1 - expo ρ) / (expo ρ - 1)))
        (𝓝[>] 0) (fun ω => i (Z (invR (path ℓ ω) v) ω))) ∧
      ∀ᵐ ω ∂P, ∀ V : ℝ≥0, TendstoUniformlyOn (fun (m : ℕ) (v : ℝ≥0) => largeSum (gapLabels (path ℓ ω))
        (fun w => i (sampledJump (path ℓ ω) (path Z ω) w)) ((1 / 2) ^ m) v -
          v * (c * cStable (expo ρ) * ((1 / 2 : ℝ) ^ m) ^ (1 - expo ρ) / (expo ρ - 1)))
        (fun v => i (Z (invR (path ℓ ω) v) ω)) atTop (Iic V) := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ c hc hs i hi
  obtain ⟨n, _, -, h⟩ := exists_sett hσ hρ hZ h𝓕 hβ hℓ
  obtain ⟨c', hc0, hc'⟩ := exists_exit h.hG hσ h.hρ' h.hp
  obtain rfl : c = c' := const_unique hs.fst (pair h hc0 hc').fst
  obtain ⟨b, rfl⟩ : ∃ b, i = cr b := by
    rcases hi with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  exact compensated h hc0 hc' b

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

theorem sampled_same_sigma : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ}
    (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P),
    let 𝓢 : MeasurableSpace Ω := ⨆ v : ℝ≥0, MeasurableSpace.comap (fun ω => Z (invR (path ℓ ω) v) ω) inferInstance
    let 𝓙 : MeasurableSpace Ω := MeasurableSpace.comap
      (fun ω => markMeasure (gapLabels (path ℓ ω)) (sampledJump (path ℓ ω) (path Z ω))) inferInstance
    (∀ A, MeasurableSet[𝓢] A → ∃ B, MeasurableSet[𝓙] B ∧ A =ᵐ[P] B) ∧ ∀ B, MeasurableSet[𝓙] B → ∃ A, MeasurableSet[𝓢] A ∧ B =ᵐ[P] A := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ
  obtain ⟨Φ, Ψ, hΦ, hΨ, h⟩ := sampled_same hσ hρ hZ h𝓕 hβ hℓ
  have e := iSup_comap_eq (Ω := Ω) (fun v ω => Z (invR (path ℓ ω) v) ω)
  refine ⟨fun A hA => ?_, fun B hB => ?_⟩
  · rw [e] at hA
    exact sigma_same (Y := fun ω => markMeasure (gapLabels (path ℓ ω)) (sampledJump (path ℓ ω) (path Z ω))) hΦ
      (h.mono fun ω hω => hω.1) hA
  · rw [e]
    exact sigma_same (Y := fun ω v => Z (invR (path ℓ ω) v) ω) hΨ (h.mono fun ω hω => hω.2) hB

open scoped Real Classical in
/-- With the index: `Lev.theorem_2_4`, the case `θ > π/2`. -/
theorem theorem_2_4 : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P),
    β = expo ρ / 2 ∧ ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ≥0, 0 < a →
      IsPosStablePair (expo ρ) (c / a) (fun v ω => Z (invR (fun t => a * ℓ t ω) v) ω) P := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ
  exact ⟨(sampled_index hσ hρ hZ h𝓕 hβ hℓ).1, sampled_stable hσ hρ hZ h𝓕 hβ hℓ⟩

end MoT.S02C9
