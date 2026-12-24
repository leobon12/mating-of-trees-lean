/-
24.N4 (`docs/map.tsv`; `docs/reading/section-24.md`, node N4; `paper/proof.tex`, up to `eq:Ytail`): bounds of `U` near the sides, the
integrals, the tail of `Y` and the limit law of `(X, Y/R)`.

The first six statements are calculus. The last four speak of `ℙ°` (`drafts/MoT/Pf/S24_RecDef.lean`); they take the end density of
`lemma_24_1` (24.N3), in its exact form, as the hypothesis `hend`, so that they do not depend on an unproved statement.
`endInt` is a word of the same file.
-/
import MoT.Pf.S24_RecDef

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec24Rec
open scoped NNReal ENNReal Real

namespace MoT.Sec24N4

/-- The sector is the image of the quadrant under `A`, whose determinant is `1/(σ² sin θ)`. -/
theorem lintegral_sector {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (f : ℂ → ℝ≥0∞) :
    ∫⁻ y in sector (angle ρ), f y =
      ENNReal.ofReal (σ ^ 2 * Real.sin (angle ρ))⁻¹ * ∫⁻ q in quadrant, f (whiten σ ρ q) := by
  sorry

/-- (a), first part: `U(A(x,y)) ≍ (x ∧ y)(x + y)^{-p-1}`. -/
theorem potDens_whiten_bounds {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      c * min x y * (x + y) ^ (-expo ρ - 1) ≤ potDens (expo ρ) (whiten σ ρ (x, y)) ∧
      potDens (expo ρ) (whiten σ ρ (x, y)) ≤ C * min x y * (x + y) ^ (-expo ρ - 1) := by
  sorry

/-- (a), second part: `y^{p+1} U(A(x,y)) / x → κ₀` as `y → ∞`, uniformly for bounded `x`. -/
theorem potDens_whiten_side {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ M : ℝ, TendstoUniformlyOn
      (fun y x : ℝ => y ^ (expo ρ + 1) * potDens (expo ρ) (whiten σ ρ (x, y)) / x) (fun _ => κ) atTop (Ioc 0 M) := by
  sorry

/-- (b): the total weight is finite and not zero, also beyond every level. -/
theorem endInt_pos_lt_top {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (R : ℝ) (hR : 0 ≤ R) :
    0 < endInt σ ρ R 1 ∧ endInt σ ρ R 1 < ⊤ := by
  sorry

/-- (c): the tail has exact order `R^{1-p}`. -/
theorem tendsto_endInt {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) :
    ∃ κ : ℝ, 0 < κ ∧ Tendsto (fun R : ℝ => R ^ (expo ρ - 1) * (endInt σ ρ R 1).toReal) atTop (𝓝 κ) := by
  sorry

/-- (d): the law of `(x, y/R)` given `y > R` tends in total variation to `x e^{-x} dx ⊗ (p-1) l^{-p} 1{l>1} dl`. -/
theorem tendsto_endLaw {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ A : Set (ℝ × ℝ), MeasurableSet A →
      |(endInt σ ρ R (fun q => A.indicator 1 (q.1, q.2 / R)) / endInt σ ρ R 1).toReal -
        (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x * Real.exp (-x)) *
          ∫⁻ l in Ioi (1 : ℝ), ENNReal.ofReal ((expo ρ - 1) * l ^ (-expo ρ)) * A.indicator 1 (x, l)).toReal| ≤ ε := by
  sorry

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {σ ρ β : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {C : ℝ≥0}

/-- The end density in the two bank totals. -/
theorem potInt_end (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1)
    (hend : ∀ ψ : ℂ → ℝ≥0∞, Measurable ψ → potInt P ℓ (fun ω T => ψ (whiten σ ρ (-Z T ω))) =
      C * ∫⁻ y in sector (angle ρ), ψ y * ENNReal.ofReal (potDens (expo ρ) y))
    (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) :
    potInt P ℓ (fun ω T => g (-Z T ω)) = C * ENNReal.ofReal (σ ^ 2 * Real.sin (angle ρ))⁻¹ *
      ∫⁻ q in quadrant, g q * ENNReal.ofReal (potDens (expo ρ) (whiten σ ρ q)) := by
  sorry

/-- (b) for `ℙ°`: `0 < ∫ e^{-X} Y d𝔘 < ∞`. -/
theorem tagPot_univ_pos_lt_top (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P)
    (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P) (hC : 0 < C)
    (hend : ∀ ψ : ℂ → ℝ≥0∞, Measurable ψ → potInt P ℓ (fun ω T => ψ (whiten σ ρ (-Z T ω))) =
      C * ∫⁻ y in sector (angle ρ), ψ y * ENNReal.ofReal (potDens (expo ρ) y)) :
    0 < tagPot P ℓ Z univ ∧ tagPot P ℓ Z univ < ⊤ := by
  sorry

/-- (c) for `ℙ°`: `R^{p-1} ℙ°(Y > R) → κ ∈ (0,∞)`. -/
theorem tendsto_tagLaw_longBank (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P)
    (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P) (hC : 0 < C)
    (hend : ∀ ψ : ℂ → ℝ≥0∞, Measurable ψ → potInt P ℓ (fun ω T => ψ (whiten σ ρ (-Z T ω))) =
      C * ∫⁻ y in sector (angle ρ), ψ y * ENNReal.ofReal (potDens (expo ρ) y)) :
    ∃ κ : ℝ, 0 < κ ∧ Tendsto (fun R : ℝ => R ^ (expo ρ - 1) * (tagLaw P ℓ Z (longBank Z R)).toReal) atTop (𝓝 κ) := by
  sorry

/-- (d) for `ℙ°`: `ℙ°((X, Y/R) ∈ · | Y > R)` tends in total variation to the product law. -/
theorem tendsto_tagLawLong_banks (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P)
    (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P) (hC : 0 < C)
    (hend : ∀ ψ : ℂ → ℝ≥0∞, Measurable ψ → potInt P ℓ (fun ω T => ψ (whiten σ ρ (-Z T ω))) =
      C * ∫⁻ y in sector (angle ρ), ψ y * ENNReal.ofReal (potDens (expo ρ) y)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ A : Set (ℝ × ℝ), MeasurableSet A →
      |(tagLawLong P ℓ Z R ((fun q => (bankX Z q, bankY Z q / R)) ⁻¹' A)).toReal -
        (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x * Real.exp (-x)) *
          ∫⁻ l in Ioi (1 : ℝ), ENNReal.ofReal ((expo ρ - 1) * l ^ (-expo ρ)) * A.indicator 1 (x, l)).toReal| ≤ ε := by
  sorry

end MoT.Sec24N4
