import MoT.S02C12
import MoT.Sk02xJoin

/-!
# Probabilistic words, part 3: the cone, ancestor-free times, Brownian excursions of the quadrant with given ends;
numbers 2.3 to 2.6 of the text and item 1.13 of the paper

`ρ` is the correlation, `θ = arccos (-ρ) ∈ (0,π)` the angle, `p = π/θ`. A gap exists iff `θ > π/2` iff `ρ > 0` iff `1 < p < 2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-! ## Ancestors -/

section Statements

variable {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- **Lemma 2.3**, first part: the ancestor-free set satisfies the hypotheses of Lemma 2.1, with the observed process `Z`
(the text observes `B = AZ`, a linear image). -/
theorem lemma_2_3 (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) :
    IsRegen 𝓕 (fun ω => ancFree (path Z ω)) Z P :=
  MoT.Pf.S02_C5.lemma_2_3 hσ hρ hZ h𝓕

/-- **Lemma 2.3**, second part: for `θ > π/2`, that is `ρ > 0`, with positive probability there is a gap, and with positive probability
there is `t ∈ [1,2]` at which both coordinates are running minima below `-1`. -/
theorem lemma_2_3_gap (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) :
    0 < P {ω | ∃ a b, IsGap (ancFree (path Z ω)) a b} ∧
      0 < P {ω | ∃ t ∈ Icc (1 : ℝ≥0) 2, t ∈ simMin (path Z ω) ∧ (Z t ω).1 < -1 ∧ (Z t ω).2 < -1} :=
  MoT.Pf.S02_C6.lemma_2_3_gap hσ hρ hZ

/-- **Theorem 2.4**, first part: for `θ ≤ π/2`, that is `ρ ≤ 0`, every time is ancestor free. -/
theorem theorem_2_4_le (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ ≤ 0) (hZ : IsPlanarBM σ ρ Z P) :
    ∀ᵐ ω ∂P, ancFree (path Z ω) = univ :=
  MoT.Sk02x.join2_4_le hσ hρ hZ

/-- **Theorem 2.4**, second part: for `ρ > 0` the index is `β = p/2`, and `Z_{T_v}` consists of two independent, identically
distributed spectrally positive strictly `p`-stable processes. Replacing `ℓ` by `a ℓ` changes only the speed, `c` to `c/a`. -/
theorem theorem_2_4 (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) :
    β = expo ρ / 2 ∧ ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ≥0, 0 < a →
      IsPosStablePair (expo ρ) (c / a) (fun v ω => Z (invR (fun t => a * ℓ t ω) v) ω) P :=
  MoT.Sk02x.join2_4 hσ hρ hZ h𝓕 hβ hℓ

/-- **Lemma 2.5 (A quantifier at a gap opening).** Almost surely, simultaneously for `s ∈ F` and `t > s`: `t ∈ F` if and only if `t`
has no ancestor in `(s,t)`. -/
theorem lemma_2_5 (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) :
    ∀ᵐ ω ∂P, ∀ s ∈ ancFree (path Z ω), ∀ t, s < t → (t ∈ ancFree (path Z ω) ↔ ∀ r ∈ Ioo s t, ¬ IsAnc (path Z ω) r t) :=
  MoT.S02C12.lemma_2_5 hσ hρ hZ

/-- **Lemma 2.6 (The conditional mark).** Almost surely the displacement over each gap is on an open axis, so the gaps are the jumps of
the sampled process. Given `𝓢 = σ(Z_{T_v} : v ≥ 0)`, the increment paths of the gaps with their durations are independent, with the laws
of the normalized excursions of the quadrant from the vertex to the jump vectors. Neither `T` nor the physical times are in `𝓢`. -/
theorem lemma_2_6 (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) :
    (∀ᵐ ω ∂P, ∀ v ∈ gapLabels (path ℓ ω), sampledJump (path ℓ ω) (path Z ω) v ∈ axes) ∧
      CondIndepMarks P (⨆ v : ℝ≥0, MeasurableSpace.comap (fun ω => Z (invR (path ℓ ω) v) ω) inferInstance)
        (fun ω => gapLabels (path ℓ ω)) (fun v ω => gapMark (path ℓ ω) (path Z ω) v)
        (fun v ω => coneExc σ ρ (sampledJump (path ℓ ω) (path Z ω) v)) :=
  MoT.Sk02x.join2_6 hσ hρ hZ h𝓕 hβ hℓ

/-- **Item 1.13 of the paper**, for a Brownian motion with the covariance of Theorems 1.9 and 1.10: for `4 < K < 8` the set of
ancestor-free times has a local time, and for every multiple `a ℓ` of it, `t(s) = inf {u : a ℓ_u > s}`, the processes `L_{t(s)}` and
`R_{t(s)}` are independent totally asymmetric `K/4`-stable processes with upward jumps. `Z` is the pair `(L,R)` on `[0,∞)`. -/
theorem item_1_13 {K : ℝ} (hK : 4 < K ∧ K < 8) (hσ : 0 < σ) (hZ : IsPlanarBM σ (-Real.cos (4 * π / K)) Z P) :
    ∃ ℓ : ℝ≥0 → Ω → ℝ≥0, (∀ t, AEMeasurable (ℓ t) P) ∧ (∀ᵐ ω ∂P, IsClock (ancFree (path Z ω)) (path ℓ ω)) ∧
      (∀ᵐ ω ∂P, GapClock (K / 8) (ancFree (path Z ω)) (path ℓ ω)) ∧
      ∀ a : ℝ≥0, 0 < a →
        IsAsymStable (K / 4) (fun s ω => (Z (invR (fun u => a * ℓ u ω) s) ω).1) P ∧
        IsAsymStable (K / 4) (fun s ω => (Z (invR (fun u => a * ℓ u ω) s) ω).2) P ∧
        IndepFun (path fun s ω => (Z (invR (fun u => a * ℓ u ω) s) ω).1)
          (path fun s ω => (Z (invR (fun u => a * ℓ u ω) s) ω).2) P :=
  MoT.Sk02x.join1_13 hK hσ hZ

end Statements

end MoT.Lev
