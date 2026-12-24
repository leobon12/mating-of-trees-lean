import MoT.LevRegen
import MoT.LevTree

/-!
# Probabilistic words, part 7: excursions of the stable process with downward jumps above its infimum; Lemma 32.1 (task LEV)

`Y = -X` with `X` as in §27. The set `F = {t : Y_t = inf_{[0,t]} Y}` is regenerative; its excursions are the gaps `(T_{v-}, T_v)`. Such a
gap ends by a jump from height `a` to `-d` relative to the preceding minimum.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-! ## Deterministic words -/

/-- The zero set of `R_t = y_t - inf_{[0,t]} y`. -/
def infSet (y : ℝ≥0 → ℝ) : Set ℝ≥0 := {t | y t = infOn y 0 t}

/-- The height `a` of the excursion `v` just before its last jump, above the preceding minimum `y(T_{v-})`. -/
def preHeight (ℓ : ℝ≥0 → ℝ≥0) (y : ℝ≥0 → ℝ) (v : ℝ≥0) : ℝ := Function.leftLim y (invR ℓ v) - y (invL ℓ v)

/-- The undershoot `d`: the decrease of the infimum at the end of the excursion `v`. -/
def undershoot (ℓ : ℝ≥0 → ℝ≥0) (y : ℝ≥0 → ℝ) (v : ℝ≥0) : ℝ := y (invL ℓ v) - y (invR ℓ v)

/-- The excursion `v` read backwards from its pre-jump height to its starting zero, with left limits; zero after its lifetime. -/
def backExc (ℓ : ℝ≥0 → ℝ≥0) (y : ℝ≥0 → ℝ) (v s : ℝ≥0) : ℝ :=
  if s < invR ℓ v - invL ℓ v then Function.leftLim y (invR ℓ v - s) - y (invL ℓ v) else 0

/-- `x` until it first is `≤ 0`, then zero: for a path without downward jumps, stopped on first hitting zero. -/
def untilZero (x : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ := if s < sInf {t | x t ≤ 0} then x s else 0

/-- The time of the jump of `x` with exactly `k` larger jumps: jumps by decreasing size. (For a path of finite length.) -/
def rankJump (x : ℝ≥0 → ℝ) (k : ℕ) : ℝ≥0 :=
  sInf {r | r ∈ jumps x ∧ {r' | r' ∈ jumps x ∧ jump x r < jump x r'}.Finite ∧ {r' | r' ∈ jumps x ∧ jump x r < jump x r'}.ncard = k}

/-- Space of the records `(a, d, V, D, (D_k))`: the two heights, the reversed path, the mark of the last jump, and the marks of the jumps
of `V` in the order of decreasing size. -/
abbrev Rec (𝓓 : Type*) : Type _ := ℝ × ℝ × (ℝ≥0 → ℝ) × 𝓓 × (ℕ → 𝓓)

/-- The complete record of the excursion `v`; `D t` is the mark of the jump at time `t`. A jump of the reversed path at `s` is the jump
of `y` at `T_v - s`. -/
def excRecord {𝓓 : Type*} (ℓ : ℝ≥0 → ℝ≥0) (y : ℝ≥0 → ℝ) (D : ℝ≥0 → 𝓓) (v : ℝ≥0) : Rec 𝓓 :=
  (preHeight ℓ y v, undershoot ℓ y v, backExc ℓ y v, D (invR ℓ v), fun k => D (invR ℓ v - rankJump (backExc ℓ y v) k))

/-- The integral of `f` against the intensity (ladder), `dv c_p (a+d)^{-1-p} da dd P̂_a(dV) K_{a+d}(dD)`, with independent marks of the
laws `K_l` at the jumps of `V`. `P̂_a` is the law of the process `-Y` from `a` until first hitting zero. -/
def ladderInt {𝓓 : Type*} [MeasurableSpace 𝓓] (p : ℝ) (K : Kernel ℝ 𝓓) [IsMarkovKernel K] (Y : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (f : ℝ≥0 × Rec 𝓓 → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ v, (∫⁻ a in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ), ENNReal.ofReal (cStable p * (a + d) ^ (-1 - p)) *
    ∫⁻ ω, (let V := untilZero fun t => a - Y t ω
      ∫⁻ D, ∫⁻ Dk, f (v, a, d, V, D, Dk) ∂Measure.infinitePi (fun k : ℕ => K (jump V (rankJump V k))) ∂K (a + d)) ∂P) ∂leb

/-! ## Lemma 32.1 -/

variable {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {Y : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- **Lemma 32.1**, the regenerative set: the zero set of `R` with the observed process `Y` satisfies the hypotheses of Lemma 2.1. -/
theorem infSet_regen (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (h𝓕 : IsIncrFilt 𝓕 Y P) :
    IsRegen 𝓕 (fun ω => infSet (path Y ω)) Y P := by
  sorry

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
        (-infOn (path Y ω) 0 t) := by
  sorry

end MoT.Lev
