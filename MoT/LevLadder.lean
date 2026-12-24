import MoT.Sk31Join

/-!
# Probabilistic words, part 7: excursions of the stable process with downward jumps above its infimum; Lemma 32.1

`Y = -X` with `X` as in §27. The set `F = {t : Y_t = inf_{[0,t]} Y}` is regenerative; its excursions are the gaps `(T_{v-}, T_v)`. Such a
gap ends by a jump from height `a` to `-d` relative to the preceding minimum.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-! ## Lemma 32.1 -/

variable {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {Y : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- **Lemma 32.1 (Complete descending excursions).** Let the jumps of `Y` carry marks, independent given `Y`, of the laws `K_l` for the
magnitude `l`. The index of the zero set of `R` is `1 - 1/p`. With the local time of Lemma 2.1 the complete excursion records are a
Poisson process with intensity (ladder); the sums of the `a` and of the `d` are strictly increasing unbounded stable subordinators of
index `p-1` without drift; `T_v` is the sum of the lifetimes; and `-I` is the sum of the completed `d`.
(The text says "in a deterministic normalization of local time". That it is the normalization `E e^{-qT_v} = e^{-v q^{1-1/p}}` of
Lemma 2.1 follows from its formula `V_q(dx) = (ψ(q)/q) λ e^{-λx} dx`, `λ = q^{1/p}`; both subordinators have exponent `q^{p-1}`.) -/
theorem lemma_32_1 {𝓓 : Type*} [MeasurableSpace 𝓓] [StandardBorelSpace 𝓓] (K : Kernel ℝ 𝓓) [IsMarkovKernel K]
    (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (h𝓕 : IsIncrFilt 𝓕 Y P) (D : ℝ≥0 → Ω → 𝓓)
    (hD : CondIndepMarks P (MeasurableSpace.comap (path Y) MeasurableSpace.pi) (fun ω => {t | jump (path Y ω) t < 0}) D
      (fun t ω => K (-jump (path Y ω) t)))
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => infSet (path Y ω)) Y β ℓ P) :
    β = 1 - 1 / p ∧
    (∃ M : Measure (ℝ≥0 × Rec 𝓓), SigmaFinite M ∧ (∀ f, Measurable f → ∫⁻ q, f q ∂M = ladderInt p K Y P f) ∧
      IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (excRecord (path ℓ ω) (path Y ω) fun t => D t ω)) M P) ∧
    (∀ᵐ ω ∂P, ∀ v ∈ gapLabels (path ℓ ω), 0 < preHeight (path ℓ ω) (path Y ω) v ∧ 0 < undershoot (path ℓ ω) (path Y ω) v ∧
      (∀ t ∈ Ioo (invL (path ℓ ω) v) (invR (path ℓ ω) v), Y (invL (path ℓ ω) v) ω < Y t ω)) ∧
    (∃ A B : ℝ≥0 → Ω → ℝ, IsStableSub (p - 1) 1 A P ∧ IsStableSub (p - 1) 1 B P ∧
      ∀ᵐ ω ∂P, StrictMono (path A ω) ∧ StrictMono (path B ω) ∧ Tendsto (path A ω) atTop atTop ∧ Tendsto (path B ω) atTop atTop ∧
        ∀ v, HasSum (fun w : {w // w ∈ gapLabels (path ℓ ω) ∧ w ≤ v} => preHeight (path ℓ ω) (path Y ω) w) (A v ω) ∧
          HasSum (fun w : {w // w ∈ gapLabels (path ℓ ω) ∧ w ≤ v} => undershoot (path ℓ ω) (path Y ω) w) (B v ω)) ∧
    ∀ᵐ ω ∂P,
      (∀ v, HasSum (fun w : {w // w ∈ gapLabels (path ℓ ω) ∧ w ≤ v} =>
        ((invR (path ℓ ω) w - invL (path ℓ ω) w : ℝ≥0) : ℝ)) (invR (path ℓ ω) v)) ∧
      ∀ t, HasSum (fun w : {w // w ∈ gapLabels (path ℓ ω) ∧ invR (path ℓ ω) w ≤ t} => undershoot (path ℓ ω) (path Y ω) w)
        (-infOn (path Y ω) 0 t) :=
  MoT.Sk31.lemma_32_1 K hp hY h𝓕 D hD hβ hℓ

end MoT.Lev
