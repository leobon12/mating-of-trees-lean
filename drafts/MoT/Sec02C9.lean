import MoT.S02C9Def

/-!
# 2.C9: the sampled path is a pair of independent stable processes (statements)

Text 04-cone 135-191 (Theorem 2.4, second part), 330-337 (last paragraph of 2.6); report `docs/reading/sections-01-02.md`, node C9.
`θ > π/2`, that is `0 < ρ < 1`; `p = expo ρ ∈ (1,2)`; `F = ancFree (path Z ω)`, `ℓ` its local time (Lemma 2.1), `T_v = invR ℓ v`,
`J_v = sampledJump ℓ Z v = Z(T_v) - Z(T_{v-})`.

* `sampled_index`: `β = p/2` and `1/2 < β < 1`, `1 < p < 2`.
* `sampled_moments` (a): for the gap measure `n` of Lemma 2.2, `n(M² ∧ M) < ∞`, `M = sup|e|`, and `n(J - e(δ); ζ > δ) = 0`.
* `sampled_stable` (b): `Z(T_v)` is a pair of independent spectrally positive strictly `p`-stable processes with one law; for the
  clock `a ℓ` the speed is `c/a`. This is the second half of `Lev.theorem_2_4`, the first half is `sampled_index`.
* `sampled_jumps`: the gaps are the jumps of the sampled path, and every jump is on an open axis.
* `sampled_compensated` (c): with the `c` of (b), for each coordinate, `Z^i(T_v)` is the limit of the sum of the jumps larger than `ε`
  minus its mean `v c c_p ε^{1-p}/(p-1)`: in probability as `ε ↓ 0`, and almost surely, uniformly on compact sets of labels, along
  `ε = 2^{-m}`.
* `sampled_same` (c): the sampled path is a measurable function of the point measure of (label, `J`), and conversely, almost surely.
* `sampled_same_sigma` (c): `σ(Z(T_v) : v ≥ 0)` and the σ-algebra of the point measure of (label, `J`) agree up to null sets.

The formula with characteristic functions in (b) is replaced by the Laplace exponent `c λ^p` of each coordinate and independence.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.S02C9
open scoped NNReal ENNReal

namespace MoT.Sec2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ}

theorem sampled_index (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ}
    (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) :
    β = expo ρ / 2 ∧ β < 1 ∧ 1 < expo ρ ∧ expo ρ < 2 := by
  sorry

theorem sampled_moments (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ}
    (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P)
    {n : Measure (C(ℝ≥0, ℝ × ℝ) × ℝ≥0)} [SigmaFinite n]
    (hn : IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path Z ω))) (leb.prod n) P) :
    ∫⁻ q, min ((⨆ u, ‖q.1 u‖ₑ) ^ 2) (⨆ u, ‖q.1 u‖ₑ) ∂n < ⊤ ∧
      ∀ δ : ℝ≥0, 0 < δ → IntegrableOn (fun q => q.1 q.2 - q.1 δ) {q | δ < q.2} n ∧
        ∫ q in {q | δ < q.2}, (q.1 q.2 - q.1 δ) ∂n = 0 := by
  sorry

theorem sampled_stable (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ}
    (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ≥0, 0 < a →
      IsPosStablePair (expo ρ) (c / a) (fun v ω => Z (invR (fun t => a * ℓ t ω) v) ω) P := by
  sorry

theorem sampled_jumps (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ}
    (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) :
    ∀ᵐ ω ∂P, ∀ v, jump (fun u => Z (invR (path ℓ ω) u) ω) v = sampledJump (path ℓ ω) (path Z ω) v ∧
      (v ∈ gapLabels (path ℓ ω) → sampledJump (path ℓ ω) (path Z ω) v ∈ axes) ∧
      (v ∉ gapLabels (path ℓ ω) → sampledJump (path ℓ ω) (path Z ω) v = 0) := by
  sorry

theorem sampled_compensated (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ}
    (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) {c : ℝ}
    (hc : 0 < c) (hs : IsPosStablePair (expo ρ) c (fun v ω => Z (invR (path ℓ ω) v) ω) P) (i : ℝ × ℝ →L[ℝ] ℝ)
    (hi : i = ContinuousLinearMap.fst ℝ ℝ ℝ ∨ i = ContinuousLinearMap.snd ℝ ℝ ℝ) :
    (∀ v : ℝ≥0, TendstoInMeasure P (fun (ε : ℝ) ω => largeSum (gapLabels (path ℓ ω))
        (fun w => i (sampledJump (path ℓ ω) (path Z ω) w)) ε v - v * (c * cStable (expo ρ) * ε ^ (1 - expo ρ) / (expo ρ - 1)))
        (𝓝[>] 0) (fun ω => i (Z (invR (path ℓ ω) v) ω))) ∧
      ∀ᵐ ω ∂P, ∀ V : ℝ≥0, TendstoUniformlyOn (fun (m : ℕ) (v : ℝ≥0) => largeSum (gapLabels (path ℓ ω))
        (fun w => i (sampledJump (path ℓ ω) (path Z ω) w)) ((1 / 2) ^ m) v -
          v * (c * cStable (expo ρ) * ((1 / 2 : ℝ) ^ m) ^ (1 - expo ρ) / (expo ρ - 1)))
        (fun v => i (Z (invR (path ℓ ω) v) ω)) atTop (Iic V) := by
  sorry

theorem sampled_same (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ}
    (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) :
    ∃ (Φ : Measure (ℝ≥0 × (ℝ × ℝ)) → ℝ≥0 → ℝ × ℝ) (Ψ : (ℝ≥0 → ℝ × ℝ) → Measure (ℝ≥0 × (ℝ × ℝ))), Measurable Φ ∧ Measurable Ψ ∧
      ∀ᵐ ω ∂P, (fun v => Z (invR (path ℓ ω) v) ω) =
          Φ (markMeasure (gapLabels (path ℓ ω)) (sampledJump (path ℓ ω) (path Z ω))) ∧
        markMeasure (gapLabels (path ℓ ω)) (sampledJump (path ℓ ω) (path Z ω)) = Ψ (fun v => Z (invR (path ℓ ω) v) ω) := by
  sorry

theorem sampled_same_sigma (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ}
    (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) :
    let 𝓢 : MeasurableSpace Ω := ⨆ v : ℝ≥0, MeasurableSpace.comap (fun ω => Z (invR (path ℓ ω) v) ω) inferInstance
    let 𝓙 : MeasurableSpace Ω := MeasurableSpace.comap
      (fun ω => markMeasure (gapLabels (path ℓ ω)) (sampledJump (path ℓ ω) (path Z ω))) inferInstance
    (∀ A, MeasurableSet[𝓢] A → ∃ B, MeasurableSet[𝓙] B ∧ A =ᵐ[P] B) ∧ ∀ B, MeasurableSet[𝓙] B → ∃ A, MeasurableSet[𝓢] A ∧ B =ᵐ[P] A := by
  sorry

end MoT.Sec2
