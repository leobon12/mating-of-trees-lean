import MoT.Sk24JoinA

/-!
# Probabilistic words, part 6: the path back from a simultaneous record; Lemmas 24.1 and 24.2 of the text

Here `1 < p < 2`, that is `0 < ρ < 1`, `ρ = -cos(πk/4)`, `2 < k < 4`, `p = 4/k`. The local time `ℓ` is that of the simultaneous running
minima `F_* = simMin Z`. The measure `𝔘 = P(dω) dℓ(T)` is used through its integrals, in the label: `𝔘[Φ] = E ∫_0^∞ Φ(ω, T_v) dv`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

section Statements

variable {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- **Lemma 24.1.** Under `𝔘` the path `E(u) = A(Z_{T-u} - Z_T)`, `0 ≤ u ≤ T`, has up to one positive constant `C` this law: integrate
`dT` on `(0,∞)`, start at the vertex with the entrance density `f_s` at `0 < s ≤ T`, continue by the killed Brownian kernels of the
sector through time `T`. In particular the endpoint `A(X,Y)`, `X = -Z¹_T`, `Y = -Z²_T`, has density `C U`. -/
theorem lemma_24_1 (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P) :
    ∃ C : ℝ≥0, 0 < C ∧
      (∀ s : ℝ≥0, 0 < s → ∀ Φ : ℝ≥0 × C(ℝ≥0, ℂ) → ℝ≥0∞, Measurable Φ →
        potInt P ℓ (fun ω T => if s < T then Φ (T, window (backPath σ ρ (path Z ω) T) s (T - s)) else 0) =
          C * ∫⁻ T in Ioi s, (∫⁻ y in sector (angle ρ), ENNReal.ofReal (entrance (expo ρ) s y) *
            killedInt (angle ρ) (T - s) y (fun x => Φ (T, x))) ∂leb) ∧
      ∀ ψ : ℂ → ℝ≥0∞, Measurable ψ →
        potInt P ℓ (fun ω T => ψ (whiten σ ρ (-Z T ω))) =
          C * ∫⁻ y in sector (angle ρ), ψ y * ENNReal.ofReal (potDens (expo ρ) y) :=
  MoT.Sk24.join24_1 hσ hρ hZ h𝓕 hβ hℓ

/-- **Lemma 24.2.** `ℙ°` is `𝔘` weighted by `e^{-X} Y` and normalized (the total weight is finite and not zero). Under `ℙ°( · | Y > R)`
the scaled side length, lifetime and the path seen through finitely many windows converge in total variation as `R → ∞`. In the limit
`l` has density `(p-1) l^{-p}` on `(1,∞)` and the path with its lifetime is the excursion of Lemma 2.6 from the vertex to `A(0,l)`.
For `n = 0` this is the convergence of the law of `(l,T')`. -/
theorem lemma_24_2 (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P)
    {n : ℕ} (a b : Fin n → ℝ≥0) (hab : ∀ i, 0 < a i ∧ a i < b i) :
    (∀ R : ℝ≥0, 0 < potInt P ℓ (fun ω T => tilt R (Z T ω)) ∧ potInt P ℓ (fun ω T => tilt R (Z T ω)) < ⊤) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ≥0 in atTop, ∀ A : Set (ℝ × ℝ≥0 × (Fin n → C(ℝ≥0, ℂ))), MeasurableSet A →
      |(scaledMass P σ ρ Z ℓ a b R A / potInt P ℓ (fun ω T => tilt R (Z T ω))).toReal -
        (∫⁻ l in Ioi (1 : ℝ), ENNReal.ofReal ((expo ρ - 1) * l ^ (-expo ρ)) *
          ∫⁻ q, A.indicator 1 (seen a b l q.2 fun u => whiten σ ρ (q.1 u)) ∂coneExc σ ρ (0, l)).toReal| ≤ ε :=
  MoT.Sk24.join24_2 hσ hρ hZ h𝓕 hβ hℓ a b hab

end Statements

end MoT.Lev
