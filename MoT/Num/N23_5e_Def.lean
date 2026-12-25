import MoT.Num.N23_Zip
import MoT.Num.N23_5_lengthDef
import MoT.Num.N23_chaos_chart
import MoT.Pf.S18_N4g
import MoT.S13KD
import MoT.S35J3Def

/-! # 23.5, step e: the definitions of the proof that the chaos on the chord is a multiple of its length

The proof works on the wedge of weight four with an independent chord (`wedgeChord`), the chord being read in capacity time (`tip`).
`ChaosRule`: a measure is the chaos of a field over a base, together with the rule for all continuous additions and all charts at once.
`Fine`: the facts of almost every pair. `Move`: one word for "cut the chord at a time, then dilate". `Clock`: the capacity time as a
function of the quantum length. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.ChordChaos

/-- The wedge of weight `4` with an independent chord. -/
abbrev wedgeChord (γ : ℝ) : Measure (HField × Curve) := Sk11.cutLaw γ 2 2

/-- The chord in capacity time. -/
abbrev tip (c : Curve) (t : ℝ≥0) : ℂ := (Zip.capOf c).η t

/-- **The rule of the chaos** `M` of `h` over the base `ρ`, for every continuous addition `u` and every chart `ψ : V → U` at once: the base in the
chart is `ρ'` with `ψ_*(|ψ'|^d ρ') = ρ`, and the chaos of `(h + u) ∘ ψ + Q log |ψ'|` over `ρ'` is the image under `ψ⁻¹` of `e^{γu/2} M`. -/
def ChaosRule (γ : ℝ) (U : Window) (h : Fld U) (ρ M : Measure ℂ) : Prop :=
  M (points U)ᶜ = 0 ∧ ∀ u : ℂ → ℝ, ContinuousOn u (points U) → ∀ (V : Window) (ψ : ℂ → ℂ), Conf ψ V U → ∀ ρ' : Measure ℂ,
    ρ.restrict (ψ '' points V) =
      ((ρ'.restrict (points V)).withDensity fun z => ENNReal.ofReal (‖deriv ψ z‖ ^ dim γ)).map ψ →
    ∃ M' : Measure ℂ, QuantumZipper.IsVagueLimitOn (points V) (chaosOn γ (chg γ V ψ (h + regular U u)) ρ') M' ∧
      ∀ B ⊆ points V, MeasurableSet B → M' B = ∫⁻ z in ψ '' B, ENNReal.ofReal (Real.exp (γ / 2 * u z)) ∂M

/-- What is known of almost every pair, for all charts of the two pieces at once: the chord is simple and touches the line only at its
start, it has a capacity time, the lengths of its two sides agree (`PieceMatch`), and the field in the chart of a piece obeys the rule of
the length. -/
structure Fine (γ : ℝ) (x : HField × Curve) : Prop where
  nice : S13K.Nice x.2
  drives : ∃ a, Zip.Drives a x.2
  mat : ∀ q, Sk11.PiecesOf x.2 q → Sk11.PieceMatch γ x.1 q
  edge : ∀ q, Sk11.PiecesOf x.2 q → ∀ t, Pf.S18_N4g.Good γ (Sk11.pieceField γ x.1 (q t))

/-- `x'` is `x` in the chart `ψ` of the complement of the chord up to the capacity time `t`; capacity times are multiplied by `lam`. -/
structure Move (γ : ℝ) (x x' : HField × Curve) (ψ : ℂ → ℂ) (t lam : ℝ≥0) : Prop where
  pos : 0 < lam
  conf : Conf ψ hWin hWin
  onto : ψ '' IGBlueprint.H = IGBlueprint.H \ tip x.2 '' Icc 0 t
  field : x'.1 = chg γ hWin ψ x.1
  run : ∀ u : ℝ≥0, 0 < u → tip x'.2 u ∈ IGBlueprint.H ∧ ψ (tip x'.2 u) = tip x.2 (t + lam * u)

/-- The clock of a pair: `τ s` is the capacity time of the point at quantum length `s` from the start, a continuous increasing bijection of
the half-line. -/
structure Clock (γ : ℝ) (x : HField × Curve) (τ : ℝ → ℝ≥0) : Prop where
  zero : τ 0 = 0
  mono : StrictMonoOn τ (Ici 0)
  cont : ContinuousOn τ (Ici 0)
  surj : τ '' Ici 0 = univ
  at_len : ∀ s : ℝ, 0 < s → ∀ t : ℝ≥0, AtLength γ s x t ↔ t = τ s

end MoT.N23.ChordChaos
