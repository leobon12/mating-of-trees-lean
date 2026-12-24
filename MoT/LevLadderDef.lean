import MoT.LevRegenDef
import MoT.LevTreeDef

/-! # Definitions and lemmas for `LevLadder` -/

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

/-- Space of the records `(a, d, V, D)`: the two heights, the reversed path, the mark of the last jump, and the marks of the jumps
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

end MoT.Lev
