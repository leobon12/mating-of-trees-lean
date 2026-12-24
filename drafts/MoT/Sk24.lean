import MoT.Sk24Def
import MoT.Sec02C8b
import QuantumZipper.Proofs.Section5.TVLocal

/-!
# Section 24, first part, the Brownian pieces: rows 24.N3, N4 (theirs), 24.N5a, N5b, N17 (statements, proofs open)

Text 34-potential 72-276 and 39-transfer 181-234; report docs/reading/section-24.md, nodes N3, N4, N5a, N5b, N17. The join with Lemmas 24.1 and 24.2 is in
`Sk24Join.lean`. `p = expo ρ ∈ (1,2)`; `ℓ` is the local time of the simultaneous running minima of `Z`; `ℙ° = tagLaw P ℓ Z` lives on pairs `(ω,T)`.

* `n24_N3`, `n24_N4a`, `n24_N4b`: rows of group A; its own forms may replace them.
* `n24_J1`: the excursion laws to `(0,l)`, for all `l > 0`, are the scalings of one law (new piece: without it the limit law is no measure).
* `n24_J2`: the density of the lifetime, last line of 24.N5a in the report (new piece, used by 26.Tr16 and not by the join).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.Sk24

open MoT.Lev
open QuantumZipper.TV (tvDist)

section Setting

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- **24.N3** (group A): Lemma 24.1. Text 34-potential 76-88, 140-164; report of Section 24 N3. The type is that of the numbered lemma: the law of the path from the age
`s > 0` on together with `T`, for every `s`; this contains the finitely many times of the report. Suppliers: 24.N2, 2.C0, 2.C2, 2.C3. -/
theorem n24_N3 (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P) :
    ∃ C : ℝ≥0, 0 < C ∧
      (∀ s : ℝ≥0, 0 < s → ∀ Φ : ℝ≥0 × C(ℝ≥0, ℂ) → ℝ≥0∞, Measurable Φ →
        potInt P ℓ (fun ω T => if s < T then Φ (T, window (backPath σ ρ (path Z ω) T) s (T - s)) else 0) =
          C * ∫⁻ T in Ioi s, (∫⁻ y in Lev.sector (angle ρ), ENNReal.ofReal (entrance (expo ρ) s y) *
            killedInt (angle ρ) (T - s) y (fun x => Φ (T, x))) ∂leb) ∧
      ∀ ψ : ℂ → ℝ≥0∞, Measurable ψ →
        potInt P ℓ (fun ω T => ψ (whiten σ ρ (-Z T ω))) =
          C * ∫⁻ y in Lev.sector (angle ρ), ψ y * ENNReal.ofReal (potDens (expo ρ) y) := by
  sorry

omit mΩ in
/-- **24.N4 (a)** (group A): `U` near the sides, a statement about one explicit function. Text 34-potential 170-177; report of Section 24 N4 (a).
`c (x ∧ y)(x+y)^{-p-1} ≤ U(A(x,y)) ≤ C (x ∧ y)(x+y)^{-p-1}`, and `y^{p+1} U(A(x,y))/x → κ₀ > 0` as `y → ∞`, uniformly for `x ∈ (0,K]`. No supplier. -/
theorem n24_N4a (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      c * (min x y * (x + y) ^ (-expo ρ - 1)) ≤ potDens (expo ρ) (whiten σ ρ (x, y)) ∧
        potDens (expo ρ) (whiten σ ρ (x, y)) ≤ C * (min x y * (x + y) ^ (-expo ρ - 1))) ∧
    ∃ κ : ℝ, 0 < κ ∧ ∀ K : ℝ, 0 < K →
      TendstoUniformlyOn (fun y x => y ^ (expo ρ + 1) * potDens (expo ρ) (whiten σ ρ (x, y)) / x) (fun _ => κ) atTop (Ioc 0 K) := by
  sorry

/-- **24.N4 (b), (c), (d)** (group A): the law `ℙ°`. Text 34-potential 166-181, 200-208; report of Section 24 N4. `X` and `Y` are positive `𝔘`-almost everywhere;
the weight `e^{-X} Y 1{Y > R}` has a finite positive integral; `ℙ°` is a probability measure; `R^{p-1} ℙ°(Y > R)` has a positive limit `eq:Ytail`; under
`ℙ°( · | Y > R)` the pair `(X, Y/R)` converges in total variation to `x e^{-x} dx ⊗ (p-1) l^{-p} dl`, `l > 1`. Suppliers: 24.N3, 24.N4a. -/
theorem n24_N4b (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P) :
    (∀ᵐ q ∂recPot P ℓ, 0 < bankX Z q ∧ 0 < bankY Z q) ∧
    (∀ R : ℝ≥0, 0 < potInt P ℓ (fun ω T => tilt R (Z T ω)) ∧ potInt P ℓ (fun ω T => tilt R (Z T ω)) < ⊤) ∧
    IsProbabilityMeasure (tagLaw P ℓ Z) ∧
    (∃ C : ℝ, 0 < C ∧ Tendsto (fun R : ℝ => R ^ (expo ρ - 1) * (tagLaw P ℓ Z (longSide Z R)).toReal) atTop (𝓝 C)) ∧
    Tendsto (fun R : ℝ => tvDist ((cond (tagLaw P ℓ Z) (longSide Z R)).map fun q => (bankX Z q, bankY Z q / R))
      (gammaTwo.prod (sizeLaw (expo ρ)))) atTop (𝓝 0) := by
  sorry

/-- **24.N5a, Lemma 24.2 for one window** `[u,v]`, `0 < u < v`. Text 34-potential 183-276; report of Section 24 N5a. Under `ℙ°( · | Y > R)` the data `X`, `l = Y/R`,
`T' = T/R²`, and `E'` on `[u,v]` if `v < T'`, converge in total variation as `R → ∞`. In the limit `X` has the density `x e^{-x}` and is independent of the rest,
`l` has the density `(p-1) l^{-p}` on `(1,∞)`, and given `l` the path with its lifetime is the excursion from the vertex to `A(0,l)`. The data are measurable
almost everywhere on both sides, so that the images are the laws. Proof: given `(x,l)` both sides have explicit densities with respect to `f_u` and the killed
motion on `[u,v]`, times `dt`; pointwise convergence and Scheffé (`IGBlueprint.N81_3Fin.scheffe`), then integrate over `(x,l)` with 24.N4b.
Suppliers: 24.N3, 24.N4a, 24.N4b, 24.J1, 2.C2, 2.C3 (e), 2.C8a, 2.C8b (e). -/
theorem n24_N5a (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P)
    {u v : ℝ≥0} (hu : 0 < u) (huv : u < v) :
    (∀ R : ℝ≥0, 0 < R → AEMeasurable (scaledData σ ρ Z ![u] ![v] R) (tagLaw P ℓ Z)) ∧
    AEMeasurable (gapData σ ρ ![u] ![v]) (gammaTwo.prod (gapLaw σ ρ)) ∧
    Tendsto (fun R : ℝ≥0 => tvDist ((cond (tagLaw P ℓ Z) (longSide Z R)).map (scaledData σ ρ Z ![u] ![v] R))
      ((gammaTwo.prod (gapLaw σ ρ)).map (gapData σ ρ ![u] ![v]))) atTop (𝓝 0) := by
  sorry

/-- **24.N5b, finitely many windows** `[a_i,b_i]`, each seen only if `b_i < T'`. Text 34-potential 192-199, 266-276; report of Section 24 N5b. `X` stays in the statement
(26.Tr9 uses its tightness). On `{T' ∈ (b_i, b_j]}`, with `b_i < b_j` neighbours in the order of the right ends, the data are a function of the window from the
smallest `a` to `b_i`; add the errors. For `n = 0` this is the convergence of the law of `(X,l,T')`. Supplier: 24.N5a. -/
theorem n24_N5b (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P)
    {n : ℕ} (a b : Fin n → ℝ≥0) (hab : ∀ i, 0 < a i ∧ a i < b i) :
    (∀ R : ℝ≥0, 0 < R → AEMeasurable (scaledData σ ρ Z a b R) (tagLaw P ℓ Z)) ∧
    AEMeasurable (gapData σ ρ a b) (gammaTwo.prod (gapLaw σ ρ)) ∧
    Tendsto (fun R : ℝ≥0 => tvDist ((cond (tagLaw P ℓ Z) (longSide Z R)).map (scaledData σ ρ Z a b R))
      ((gammaTwo.prod (gapLaw σ ρ)).map (gapData σ ρ a b))) atTop (𝓝 0) := by
  sorry

/-- **24.N17, terminal control**, `eq:terminal`. Text 39-transfer 181-234; report of Section 24 N17 (shorter proof: harmonic measure of a box, no Bessel process). For every
`η > 0` the probability under `ℙ°( · | Y > R)` that the scaled path is at a distance `> η` from `A(0,l)` at some time of the last piece `[T' - ε, T']` tends to
zero as first `R → ∞`, then `ε ↓ 0`. Suppliers: 24.N3, 24.N4a, 24.N4b. -/
theorem n24_N17 (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun ε : ℝ≥0 => limsup (fun R : ℝ≥0 => cond (tagLaw P ℓ Z) (longSide Z R)
      {q | ∃ u : ℝ≥0, q.2 / R ^ 2 - ε ≤ u ∧ u ≤ q.2 / R ^ 2 ∧ η < ‖scaledPath σ ρ Z R q u - whiten σ ρ (0, bankY Z q / R)‖}) atTop)
      (𝓝[>] 0) (𝓝 0) := by
  sorry

end Setting

/-- **24.J1, the excursions of all sizes** (new piece; report of Section 24 N5a uses it silently, report of Sections 1, 2 C10). For `l > 0` the law `coneExc σ ρ (0,l)` exists, that is, it has the
defining properties, and it is the image of the law of size one under Brownian scaling; so it is a measurable function of `l`, also
together with the point `l` (the form needed for `gapLaw`), and `gapLaw` is a probability measure. Suppliers: 2.coneExc, 2.C10 (second part). -/
theorem n24_J1 {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) :
    (∀ l : ℝ, 0 < l → IsConeExc σ ρ (0, l) (coneExc σ ρ (0, l)) ∧
      coneExc σ ρ (0, l) = (coneExc σ ρ (0, 1)).map (Sec2.scaleMark l.toNNReal)) ∧
    AEMeasurable (fun l : ℝ => (coneExc σ ρ (0, l)).map fun e => (l, e)) (volume.restrict (Ioi 0)) ∧ IsProbabilityMeasure (gapLaw σ ρ) := by
  sorry

/-- **24.J2, the lifetime of the excursion to `A(0,l)`** (last line of 24.N5a in the report; text 34-potential 222-229). It has the density
`(π b_p/2) t^{-p-1} r^{2p} e^{-r²/(2t)}`, `r = |A(0,l)|`. Used by 26.Tr16 (area at given perimeter). Suppliers: 24.J1, 2.C3, 2.C8a. -/
theorem n24_J2 {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) {l : ℝ} (hl : 0 < l) (t : ℝ≥0) :
    coneExc σ ρ (0, l) {q | t < q.2} = ∫⁻ s in Ioi (t : ℝ), ENNReal.ofReal (lifeDens (expo ρ) ‖whiten σ ρ (0, l)‖ s) := by
  sorry

end MoT.Sk24
