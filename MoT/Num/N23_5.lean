import MoT.Num.N23_ContDef
import MoT.S03F1Def
import MoT.SrfLaws

/-! # Lemma 23.5: the chaos on the content of the chord is a constant times its bank length

Text: "On compact interior parts of an independent ordinary chord, `M_h = c_k ν_h` for some deterministic `0 < c_k < ∞`, where
`ν_h` is ordinary bank length from either side. It suffices that locally the field is an independent GFF up to a continuous
addition." `M_h` is obtained from `ε^{b/2} e^{a h_ε(z)} m(dz)`, `a = γ/2`, `b = a²`, `m` the content measure of the chord, with
the smooth averages over log radii `n < s < 2n`, `n = 2^j`, of the area measure. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23

/-- `ε^{k/8} exp((γ/2) h_ε(z)) · exp(-(k/8) I)` with `ε = e^{-s}`; zero where the disk of radius `ε` leaves `ℍ`. -/
def chaosDens (γ : ℝ) (h : PlaneField) (s : ℝ) (z : ℂ) : ℝ :=
  if Metric.closedBall z (Real.exp (-s)) ⊆ IGBlueprint.H then
    Real.exp (-(γ ^ 2 / 8) * (s + logEnergy bulkBump)) * Real.exp (γ / 2 * h (asTest ⊤ (atScale bulkBump z s)))
  else 0

/-- The approximations of the chaos with base measure `ρ`: the densities averaged over `n < s < 2n` with weight `1/n`,
`n = 2^j`. -/
def chaosSeq (γ : ℝ) (h : PlaneField) (ρ : Measure ℂ) (j : ℕ) : Measure ℂ :=
  ρ.withDensity fun z =>
    ENNReal.ofReal (((2 ^ j : ℕ) : ℝ)⁻¹ * ∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * ((2 ^ j : ℕ) : ℝ)), chaosDens γ h s z)

/-- The law of the whole-plane free field, pinned on the unit circle. -/
def planeGFF : Measure PlaneField := gaussField ⊤ (S03F1.pinKer S03F1.kerC S03F1.circ)

/-- **Lemma 23.5.** There is a constant `c > 0`, depending only on `γ`, such that for the free field `g`, an independent chord
`A` and any continuous addition `φ` (which may depend on both), almost surely: for every content measure `m` of the chord, the
approximations of the chaos of `g + φ` over `m` converge vaguely in `ℍ` to a measure `M`, one measure `ν` is the quantum length
of the chord from both sides, and `M = c ν` on the interior times of the chord. -/
theorem n23_5 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (g : Ω → PlaneField) (A : Ω → Curve) (φ : Ω → ℂ → ℝ),
      HasLawOn P g planeGFF → HasLawOn P A (adjLaw (γ ^ 2) 0 0) → IndepFun g A P → (∀ x, Continuous (φ x)) →
      ∀ᵐ x ∂P, ∀ m : Measure ℝ, IsContentMeasure (dim γ) (A x) m →
        ∃ (M : Measure ℂ) (ν : Measure ℝ),
          QuantumZipper.IsVagueLimitOn IGBlueprint.H
            (chaosSeq γ (g x + regular ⊤ (φ x)) (m.map (point (A x)))) M ∧
          Sfc.IsCommonLength γ (g x + regular ⊤ (φ x)) (A x) ν ∧
          M = (c : ℝ≥0∞) • (ν.restrict (Ioo 0 1)).map (point (A x)) := by
  sorry

end MoT.N23
