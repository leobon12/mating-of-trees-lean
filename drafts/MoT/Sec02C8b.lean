import MoT.Pf.S02_C8bDef

/-!
# 2.C8b: the gap measure: Markov property, index, entrance law (statements, no proofs)

`docs/reading/sections-01-02.md`, node C8b. The words are in `drafts/MoT/Pf/S02_C8bDef.lean` (branch `s02-c8b2`):
`IsGapMeasure` ("`n` is the measure of 2.B7 for `X = B`"), `white`, `ageMeas` (`n_u`), `exitRun`, `scaleGap`, `gapConst` (`H`),
`onSides` ("`dr` on either ray"), `fddDens`. `p = expo ρ = π/angle ρ`; `h = harm p`, `f_t = entrance p t`, `J = exitDens p`.
First half: support, (a), (b), (c). Second half: (d), (e).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.Sec2C8b

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {σ ρ β : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)}

/-! ## First half -/

/-- `n`-almost every path starts at `0`, is inside the sector before its lifetime, ends on a side away from the vertex and is
constant afterwards. -/
theorem ae_gap_path (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) :
    ∀ᵐ q ∂n, q.1 0 = 0 ∧ 0 < q.2 ∧ (∀ s ∈ Ioo 0 q.2, q.1 s ∈ sector (angle ρ)) ∧
      q.1 q.2 ∈ frontier (sector (angle ρ)) \ {0} ∧ ∀ s, q.2 ≤ s → q.1 s = q.1 q.2 := by
  sorry

/-- **(a)** On `ζ > u`, given the path to age `u`, the rest is Brownian motion from `e(u)` run to its exit from the sector. -/
theorem gapMeasure_markov (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) (u : ℝ≥0) (hu : 0 < u)
    (Φ : C(ℝ≥0, ℂ) × (C(ℝ≥0, ℂ) × ℝ≥0) → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ q in {q | u < q.2}, Φ (window (fun s => q.1 s) 0 u, (toC fun s => q.1 (u + s), q.2 - u)) ∂n =
      ∫⁻ q in {q | u < q.2}, ∫⁻ w, Φ (window (fun s => q.1 s) 0 u, exitRun (angle ρ) (q.1 u) w) ∂wienerC ∂n := by
  sorry

/-- **(a)** `n_{u+t} = n_u P_t`. -/
theorem ageMeas_add (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) (u t : ℝ≥0) (hu : 0 < u) (ht : 0 < t) :
    ageMeas n (u + t) = (volume.restrict (sector (angle ρ))).withDensity fun z =>
      ∫⁻ y, ENNReal.ofReal (MoT.Pf.S02_C2i.coneKernel (angle ρ) t y z) ∂ageMeas n u := by
  sorry

/-- **(b)** The image of `n` under `S_c` is `c^{2β} n`. -/
theorem gapMeasure_scaling (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) (c : ℝ≥0) (hc : 0 < c) :
    n.map (scaleGap c) = ENNReal.ofReal ((c : ℝ) ^ (2 * β)) • n := by
  sorry

/-- **(b)** `n(sup |e| > r) = C r^{-2β}`, `C < ∞`. -/
theorem gapMeasure_sup (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → n {q | ∃ u, r < ‖q.1 u‖} = ENNReal.ofReal (C * r ^ (-(2 * β))) := by
  sorry

/-- **(c)** `H = n_1(h)` is positive, and `n_u(h) = H` (finite) for every `u > 0`. -/
theorem integral_harm_ageMeas (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) :
    0 < gapConst n (expo ρ) ∧ ∀ u : ℝ≥0, 0 < u →
      Integrable (harm (expo ρ)) (ageMeas n u) ∧ ∫ y, harm (expo ρ) y ∂ageMeas n u = gapConst n (expo ρ) := by
  sorry

/-- **(c)** The index is `p/2`. -/
theorem index_eq (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) : β = expo ρ / 2 := by
  sorry

/-! ## Second half -/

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
