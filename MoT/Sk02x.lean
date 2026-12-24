import MoT.Sk02xDef

/-!
# 2.C10, 2.C11, 2.coneExc: statements of the pieces (proofs open)

Text 04-cone 135-191 (Theorem 2.4), 236-337 (Lemma 2.6). The joins are in `Sk02xJoin.lean`.
`p = expo ρ`, `θ = angle ρ = π/p`; marks in the coordinates of the quadrant. `n` is the intensity of the marks of the gaps (Lemma 2.2);
it is determined by `hn` (`S02C9.gap_unique_measure`).

* `n2_C8b_x`: 2.C8b (e), the joint law under `n` of a window of the path and of the end point.
* `S02C10A.n2_C10a`: `n` in polar form: size of the end point times the law of the normalized mark (`IsShape`).
* `S02C10B.n2_C10b`: the normalized laws, scaled to size `l`, are the cone excursions to `l e_b`, for every `l > 0`.
* `S02C10C.n2_C10c`: given the sampled path the marks are independent with these laws.
* `S02CE.coneExc`: there is at most one cone excursion law to a given point. (Existence for `0 < ρ` is proved in the join from C10a, C10b.)
* `S02CE.coneExc_swap`: exchange of the two coordinates; for the users in Section 26, not for a numbered result.
* `S02C10A.n2_C11`: the index is `1` for `θ ≤ π/2`. (For `θ > π/2`: `S02C9.sampled_index`.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec2 MoT.S02C9 MoT.Pf.S02_C0
open scoped NNReal ENNReal

namespace MoT.Sk02x

section Setting

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- **2.C8b (e)**, the part which 2.C10 needs and `Sec2.gapMeasure` does not contain.
Text 04-cone 256-300 C8b (d), (e). With one constant `H > 0` (`H = n_1(h)`) for both axes: the end point has on the axis `b`
the density `H j(r) dr`, and for ages `0 < s`, `s + t` the path in whitened coordinates on `[s,s+t]` together with the end point `x e_b`
has the "law" `H f_s(y) dy`, then the killed Brownian motion from `y` for the time `t`, then `J_ξ` at its last position, `ξ = A(x e_b)`.
`r = |ξ| = x |A e_b|`, so `dr = |A e_b| dx`. By the Markov property of the killed motion this contains all finite dimensional densities. -/
theorem n2_C8b_x (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) {n : Measure Mk} [SigmaFinite n]
    (hn : IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path Z ω))) (leb.prod n) P) :
    ∃ H : ℝ, 0 < H ∧ ∀ (b : Bool) (A : Set ℝ), MeasurableSet A → A ⊆ Ioi 0 →
      n {q | q ∈ Ax b ∧ cr b (endp q) ∈ A} =
          ∫⁻ x in A, ENNReal.ofReal (H * exitVertex (expo ρ) ‖whiten σ ρ (axPt b x)‖ * ‖whiten σ ρ (axPt b 1)‖) ∧
        ∀ s t : ℝ≥0, 0 < s → ∀ Φ : C(ℝ≥0, ℂ) → ℝ≥0∞, Measurable Φ →
          ∫⁻ q, {q : Mk | s + t < q.2 ∧ q ∈ Ax b ∧ cr b (endp q) ∈ A}.indicator
              (fun q => Φ (window (fun u => whiten σ ρ (q.1 u)) s t)) q ∂n =
            ∫⁻ x in A, ENNReal.ofReal (H * ‖whiten σ ρ (axPt b 1)‖) *
              ∫⁻ y in Lev.sector (angle ρ), ENNReal.ofReal (entrance (expo ρ) s y) *
                killedInt (angle ρ) t y (fun z => Φ z * ENNReal.ofReal (exitDens (expo ρ) (whiten σ ρ (axPt b x)) (z t))) := by
  sorry

end Setting

end MoT.Sk02x
