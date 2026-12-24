import MoT.S02BSB

/-!
# 2.C8b (e): the joint law of a window of the path and of the end point (bridge)

The constant is `H = n_1(h)` (`Sec2C8b.gapConst`) of the image of `n` under the whitening map.
New: `S02BSA`, `S02BSB`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set MoT.Lev MoT.S02C9 MoT.Sk02x MoT.Pf.S02_C0
open scoped NNReal ENNReal

namespace MoT.S02BS

open scoped Filter Topology in
/-- **2.C8b (e)**: under the gap measure, the density of the end point, and the joint law of the end point and of the path during the ages
`[s,s+t]`: entrance density, killed kernel, exit factor. -/
theorem n2_C8b_x : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) {n : Measure Mk} [SigmaFinite n]
    (hn : IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path Z ω))) (leb.prod n) P),
    ∃ H : ℝ, 0 < H ∧ ∀ (b : Bool) (A : Set ℝ), MeasurableSet A → A ⊆ Ioi 0 →
      n {q | q ∈ Ax b ∧ cr b (endp q) ∈ A} =
          ∫⁻ x in A, ENNReal.ofReal (H * exitVertex (expo ρ) ‖whiten σ ρ (axPt b x)‖ * ‖whiten σ ρ (axPt b 1)‖) ∧
        ∀ s t : ℝ≥0, 0 < s → ∀ Φ : C(ℝ≥0, ℂ) → ℝ≥0∞, Measurable Φ →
          ∫⁻ q, {q : Mk | s + t < q.2 ∧ q ∈ Ax b ∧ cr b (endp q) ∈ A}.indicator
              (fun q => Φ (window (fun u => whiten σ ρ (q.1 u)) s t)) q ∂n =
            ∫⁻ x in A, ENNReal.ofReal (H * ‖whiten σ ρ (axPt b 1)‖) *
              ∫⁻ y in Lev.sector (angle ρ), ENNReal.ofReal (entrance (expo ρ) s y) *
                killedInt (angle ρ) t y (fun z => Φ z * ENNReal.ofReal (exitDens (expo ρ) (whiten σ ρ (axPt b x)) (z t))) := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β h0 h1 ℓ hℓ n _ hn
  have hG := MoT.Pf.S02_C8b3.isGapMeasure_white hσ hρ hZ h𝓕 h0 h1 hℓ hn
  have hF := MoT.Pf.S02_C8b2.firstHalf hG
  refine ⟨_, hF.harmInt.1, fun b A hA hA0 => ⟨?_, fun s t hs Φ hΦ => ?_⟩⟩
  · have h := MoT.Pf.S02_C8b3.exit_axes hσ hρ hF.harmInt.1.le (MoT.Pf.S02_C8b2.map_exit_gapMeasure hG) hA hA0
    cases b
    · refine Eq.trans (congrArg n (Set.ext fun q => ?_)) h.2
      exact ⟨fun hq => ⟨hq.1.2, hq.2⟩, fun hq => ⟨⟨hA0 hq.2, hq.1⟩, hq.2⟩⟩
    · refine Eq.trans (congrArg n (Set.ext fun q => ?_)) h.1
      exact ⟨fun hq => ⟨hq.2, hq.1.2⟩, fun hq => ⟨⟨hA0 hq.1, hq.2⟩, hq.1⟩⟩
  · exact joint hσ hρ hF.harmInt.1.le (hF.path.mono fun _ hq => ⟨hq.1, hq.2.2.1⟩) hF.markov hs
      (MoT.Pf.S02_C8b2.ageMeas_eq hG s hs) b hA hA0 hΦ

open scoped Filter Topology in
/-- **2.C8b (b), (c), last clause of (e)**. -/
theorem gapMeasure : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ}
    {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P)
    (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {ℓ : ℝ≥0 → Ω → ℝ≥0}
    (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) {n : Measure (C(ℝ≥0, ℝ × ℝ) × ℝ≥0)} [SigmaFinite n]
    (hn : IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path Z ω))) (leb.prod n) P),
    β = expo ρ / 2 ∧ MoT.Sec2.IsGapMeasure σ ρ n := @MoT.Pf.S02_C8b3.gapMeasure

end MoT.S02BS
