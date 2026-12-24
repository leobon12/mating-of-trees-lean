import MoT.Pf.S02_C8bDef

/-!
# 2.C8b, second half: the entrance law of the gap measure (statements, no proofs)

`docs/reading/sections-01-02.md`, node C8b. The words are in `drafts/MoT/Pf/S02_C8bDef.lean`:
`IsGapMeasure` ("`n` is the measure of 2.B7 for `X = B`"), `white`, `ageMeas` (`n_u`), `exitRun`, `scaleGap`, `gapConst` (`H`),
`onSides` ("`dr` on either ray"), `fddDens`. `p = expo ρ = π/angle ρ`; `h = harm p`, `f_t = entrance p t`, `J = exitDens p`.
Here (d) and (e). The support, (a), (b) and (c) are proved in `drafts/MoT/Pf/S02_C8b.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.Sec2C8b

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {σ ρ β : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)}

/-- **(d)** `n_t(dy) = H f_t(y) dy` on the sector. -/
theorem ageMeas_eq (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) (t : ℝ≥0) (ht : 0 < t) :
    ageMeas n t = (volume.restrict (sector (angle ρ))).withDensity fun y =>
      ENNReal.ofReal (gapConst n (expo ρ) * entrance (expo ρ) t y) := by
  sorry

/-- **(e)** The finite dimensional densities with the exit point:
`n(e(t_i) ∈ dy_i, t_m < ζ, e(ζ) ∈ dξ) = H f_{t_1}(y_1) ∏ P_{t_i-t_{i-1}}(y_{i-1},y_i) J_ξ(y_m) dy dξ`. -/
theorem gapMeasure_fdd (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) {m : ℕ} (t : Fin (m + 1) → ℝ≥0) (h0 : 0 < t 0)
    (ht : StrictMono t) (Φ : (Fin (m + 1) → ℂ) × ℂ → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ q in {q | t (Fin.last m) < q.2}, Φ (fun i => q.1 (t i), q.1 q.2) ∂n =
      ∫⁻ y in univ.pi fun _ => sector (angle ρ),
        ENNReal.ofReal (gapConst n (expo ρ) * fddDens (angle ρ) t y) *
          ∫⁻ ξ, Φ (y, ξ) ∂onSides (angle ρ) (fun ξ => exitDens (expo ρ) ξ (y (Fin.last m))) := by
  sorry

/-- **(e)** The exit measure is `H (p/π) r^{-p-1} dr` on each ray. -/
theorem map_exit_gapMeasure (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) :
    n.map (fun q => q.1 q.2) = onSides (angle ρ) fun ξ => gapConst n (expo ρ) * exitVertex (expo ρ) ‖ξ‖ := by
  sorry

end MoT.Sec2C8b
