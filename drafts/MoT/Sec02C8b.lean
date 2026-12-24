import MoT.LevCone

/-!
# 2.C8b: the parts of the piece on the gap measure which 2.C9 uses (statement; the proof belongs to the other group)

Written by group L with 2.C9, because no exact statement of 2.C8b existed. Report `docs/reading/sections-01-02.md`, node C8b, (b), (c) and the last
clause of (e); text 04-cone 151-172 and 236-300. The marks are in the coordinates of the quadrant, not in those of the sector.

`gapMeasure`: let `β < 1` and let `n` be σ-finite such that the points (label, path piece, lifetime) of the gaps are Poisson with
intensity `dv n` (this is `Lev.lemma_2_2`, and it determines `n`). Then `β = p/2`, and `n` satisfies `IsGapMeasure`:
* `scale`: the image of `n` under Brownian scaling by `c` is `c^p n`, `p = 2β`;
* `exit_fst`, `exit_snd`: the end point has on the ray at distance `r = |A(x,0)| = |A(0,x)|` the density `H (p/π) r^{-p-1} dr`,
  the same `H` on both rays.
Not stated here, because 2.C9 does not need it: (a) Markov property, (d) entrance law, (e) finite dimensional densities.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal

namespace MoT.Sec2

/-- Brownian scaling of a mark (path piece, lifetime): `S_c(e)(t) = c e(t/c²)`, the lifetime is multiplied by `c²`. -/
def scaleMark (c : ℝ≥0) (q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0) : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 :=
  (toC fun t => (c : ℝ) • q.1 (t / c ^ 2), c ^ 2 * q.2)

/-- What 2.C9 uses of the gap measure `n` of the ancestor-free set, in the coordinates of the quadrant; `p = expo ρ`. -/
structure IsGapMeasure (σ ρ : ℝ) (n : Measure (C(ℝ≥0, ℝ × ℝ) × ℝ≥0)) : Prop where
  scale : ∀ c : ℝ≥0, 0 < c → n.map (scaleMark c) = ENNReal.ofReal ((c : ℝ) ^ expo ρ) • n
  exit : ∃ H : ℝ, 0 < H ∧ ∀ A : Set ℝ, MeasurableSet A → A ⊆ Ioi 0 →
    n {q | (q.1 q.2).1 ∈ A ∧ (q.1 q.2).2 = 0} =
        ∫⁻ x in A, ENNReal.ofReal (H * exitVertex (expo ρ) ‖whiten σ ρ (x, 0)‖ * ‖whiten σ ρ (1, 0)‖) ∧
      n {q | (q.1 q.2).1 = 0 ∧ (q.1 q.2).2 ∈ A} =
        ∫⁻ x in A, ENNReal.ofReal (H * exitVertex (expo ρ) ‖whiten σ ρ (0, x)‖ * ‖whiten σ ρ (0, 1)‖)

/-- **2.C8b (b), (c), last clause of (e).** -/
theorem gapMeasure {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ}
    {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P)
    (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {ℓ : ℝ≥0 → Ω → ℝ≥0}
    (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) {n : Measure (C(ℝ≥0, ℝ × ℝ) × ℝ≥0)} [SigmaFinite n]
    (hn : IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path Z ω))) (leb.prod n) P) :
    β = expo ρ / 2 ∧ IsGapMeasure σ ρ n := by
  sorry

end MoT.Sec2
