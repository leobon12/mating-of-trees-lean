import MoT.Pf.S02_C8bc

/-!
2.C8b, first half: the gap measure of the ancestor free times. The paths of its gaps, the Markov property at a fixed age,
and the law at age `u + t` from the law at age `u`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev MoT.Sec2C8b
open scoped NNReal ENNReal Real

namespace MoT.Pf.S02_C8b

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {σ ρ β : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)}

/-- `n`-almost every path starts at `0`, is inside the sector before its lifetime, ends on a side away from the vertex and is
constant afterwards. -/
theorem ae_gap_path (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) :
    ∀ᵐ q ∂n, q.1 0 = 0 ∧ 0 < q.2 ∧ (∀ s ∈ Ioo 0 q.2, q.1 s ∈ sector (angle ρ)) ∧
      q.1 q.2 ∈ frontier (sector (angle ρ)) \ {0} ∧ ∀ s, q.2 ≤ s → q.1 s = q.1 q.2 :=
  MoT.Pf.S02_C8ba.ae_good h

/-- **(a)** On `ζ > u`, given the path to age `u`, the rest is Brownian motion from `e(u)` run to its exit from the sector. -/
theorem gapMeasure_markov (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) (u : ℝ≥0) (hu : 0 < u)
    (Φ : C(ℝ≥0, ℂ) × (C(ℝ≥0, ℂ) × ℝ≥0) → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ q in {q | u < q.2}, Φ (window (fun s => q.1 s) 0 u, (toC fun s => q.1 (u + s), q.2 - u)) ∂n =
      ∫⁻ q in {q | u < q.2}, ∫⁻ w, Φ (window (fun s => q.1 s) 0 u, exitRun (angle ρ) (q.1 u) w) ∂wienerC ∂n :=
  MoT.Pf.S02_C8bc.markov h u hu Φ hΦ

/-- **(a)** `n_{u+t} = n_u P_t`. -/
theorem ageMeas_add (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) (u t : ℝ≥0) (hu : 0 < u) (ht : 0 < t) :
    ageMeas n (u + t) = (volume.restrict (sector (angle ρ))).withDensity fun z =>
      ∫⁻ y, ENNReal.ofReal (MoT.Pf.S02_C2i.coneKernel (angle ρ) t y z) ∂ageMeas n u :=
  MoT.Pf.S02_C8bc.ageMeas_add h u t hu ht

end MoT.Pf.S02_C8b
