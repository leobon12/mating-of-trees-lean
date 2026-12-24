import MoT.LevCone

/-!
# Probabilistic words, part 6: the path back from a simultaneous record; Lemmas 24.1 and 24.2 of the text (task LEV)

Here `1 < p < 2`, that is `0 < ρ < 1`, `ρ = -cos(πk/4)`, `2 < k < 4`, `p = 4/k`. The local time `ℓ` is that of the simultaneous running
minima `F_* = simMin Z`. The measure `𝔘 = P(dω) dℓ(T)` is used through its integrals, in the label: `𝔘[Φ] = E ∫_0^∞ Φ(ω, T_v) dv`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- `𝔘[Φ] = ∫ Φ(ω,T) P(dω) dℓ_*(T)`, as an integral in the label. -/
def potInt (P : Measure Ω) (ℓ : ℝ≥0 → Ω → ℝ≥0) (Φ : Ω → ℝ≥0 → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ ω, ∫⁻ v, Φ ω (invR (path ℓ ω) v) ∂leb ∂P

/-- `E(u) = A(Z_{T-u} - Z_T)`, `0 ≤ u ≤ T`; constant for `u ≥ T`. -/
def backPath (σ ρ : ℝ) (z : ℝ≥0 → ℝ × ℝ) (T u : ℝ≥0) : ℂ := whiten σ ρ (z (T - u) - z T)

/-- `U(y) = ∫_0^∞ f_t(y) dt = (2/π) h(y) / |y|^{2p}`. -/
def potDens (p : ℝ) (y : ℂ) : ℝ := 2 / π * harm p y / ‖y‖ ^ (2 * p)

/-- The formula for `U`: a test of the constants. -/
theorem lintegral_entrance {ρ : ℝ} (hρ : -1 < ρ ∧ ρ < 1) {y : ℂ} (hy : y ∈ sector (angle ρ)) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (entrance (expo ρ) t y) = ENNReal.ofReal (potDens (expo ρ) y) := by
  sorry

section Statements

variable {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- Text, before Lemma 24.1 ("a stopping time in `F_*` gives restart by Brownian strong Markov, and §22 gives the closed range and index
`β = 1 - p/2`"): the simultaneous running minima satisfy the hypotheses of Lemma 2.1, with this index. -/
theorem simMin_regen (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) :
    IsRegen 𝓕 (fun ω => simMin (path Z ω)) Z P ∧
      ∀ (β : ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0), 0 < β ∧ β ≤ 1 → IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P → β = 1 - expo ρ / 2 := by
  sorry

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
          C * ∫⁻ y in sector (angle ρ), ψ y * ENNReal.ofReal (potDens (expo ρ) y) := by
  sorry

/-- What is seen of a path `e` with lifetime `T` and side length `l` through finitely many windows `[a_i,b_i]`: the two numbers, and for
each window with `b_i < T` the path on it (the zero path otherwise; the case is known from `T`). -/
def seen {n : ℕ} (a b : Fin n → ℝ≥0) (l : ℝ) (T : ℝ≥0) (e : ℝ≥0 → ℂ) : ℝ × ℝ≥0 × (Fin n → C(ℝ≥0, ℂ)) :=
  (l, T, fun i => if b i < T then window e (a i) (b i - a i) else 0)

/-- The weight `e^{-X} Y 1{Y > R}` of `ℙ°( · | Y > R)`, not normalized. -/
def tilt (R : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ := if R < -z.2 then ENNReal.ofReal (Real.exp z.1 * -z.2) else 0

/-- The unnormalized probability of `A` under `ℙ°( · ; Y > R)` for the scaled data `l = Y/R`, `T' = T/R²`, `E'(u) = E(R²u)/R`. -/
def scaledMass {n : ℕ} (P : Measure Ω) (σ ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ × ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0) (a b : Fin n → ℝ≥0) (R : ℝ≥0)
    (A : Set (ℝ × ℝ≥0 × (Fin n → C(ℝ≥0, ℂ)))) : ℝ≥0∞ :=
  potInt P ℓ fun ω T => tilt R (Z T ω) *
    A.indicator 1 (seen a b (-(Z T ω).2 / R) (T / R ^ 2) fun u => backPath σ ρ (path Z ω) T (R ^ 2 * u) / (R : ℝ))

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
          ∫⁻ q, A.indicator 1 (seen a b l q.2 fun u => whiten σ ρ (q.1 u)) ∂coneExc σ ρ (0, l)).toReal| ≤ ε := by
  sorry

end Statements

end MoT.Lev
