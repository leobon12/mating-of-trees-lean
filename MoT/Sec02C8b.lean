import MoT.LevConeDef

/-!
# 2.C8b: the parts of the piece on the gap measure which 2.C9 uses (statement)

The marks are in the coordinates of the quadrant, not in those of the sector.

`S02BS.gapMeasure`: let `β < 1` and let `n` be σ-finite such that the points (label, path piece, lifetime) of the gaps are Poisson with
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

end MoT.Sec2
