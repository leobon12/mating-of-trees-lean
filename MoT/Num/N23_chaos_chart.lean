import MoT.Num.N23_5_chaos
import MoT.S03A4E
import MoT.S03A2MB

/-! # 23.5 and 23.6: the chart rule for the chaos over the content

Text: "the simultaneous change of chart rule" for the chaos `M_h` over the content. The chaos has the parameter `a = γ/2`, the
field has the coordinate change `h ∘ ψ + Q log |ψ'|` with `Q = 2/γ + γ/2`, and the base measure (the `d`-dimensional content,
`d = 1 + γ²/8`) is multiplied by `|ψ'|^d`. The three fit: `a Q = 1 + γ²/4 = d + a²/2`.

`chaosOn γ h ρ`: the approximations of `23.5` for a field `h` on any window; `chaosSeq_eq`: for a field on the plane, `chaosSeq` is
`chaosOn` of the restriction to `ℍ`. `ChaosGood γ h ρ M`: the good event, a property of ONE field and ONE base measure. It is kept by
every chart (`chaos_chart`), every continuous addition (`ChaosGood.add`) and every smaller window (`ChaosGood.restrict`): no
probability in them. `chaos_bands`: almost surely it holds for the free field over an independent base of finite energy. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23

/-- The approximations of the chaos with parameter `γ/2` of the field `h` on `U`, with base measure `ρ`: the densities averaged over
`n < s < 2n` with weight `1/n`, `n = 2^j`. The density is zero where the disk of radius `e^{-s}` leaves `U`. -/
def chaosOn (γ : ℝ) {U : Window} (h : Fld U) (ρ : Measure ℂ) (j : ℕ) : Measure ℂ :=
  ρ.withDensity fun z =>
    ENNReal.ofReal (((2 ^ j : ℕ) : ℝ)⁻¹ * ∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * ((2 ^ j : ℕ) : ℝ)), areaDens (γ / 2) h s z)

/-- **The good event for the chaos** of `h` over `ρ` on `U`, with the limit `M`. `fin`: the base is finite on compact parts of `U`.
`lim`: the approximations converge vaguely on `U` to `M`. `bands`: the contributions with the same weight from bands of width `2 L`
around `2^j` and `2^{j+1}` tend locally to zero. `test`: the uniform test estimate, which does not see the base. -/
structure ChaosGood (γ : ℝ) {U : Window} (h : Fld U) (ρ M : Measure ℂ) : Prop where
  fin : ∀ K, IsCompact K → K ⊆ points U → ρ K < ⊤
  lim : QuantumZipper.IsVagueLimitOn (points U) (chaosOn γ h ρ) M
  bands : ∀ (L : ℝ) (K : Set ℂ), IsCompact K → K ⊆ points U →
    Tendsto (fun j : ℕ => ((2 : ℝ≥0∞) ^ j)⁻¹ *
      ∫⁻ s in S03A1B.ends L (2 ^ j), ∫⁻ z in K, ENNReal.ofReal (areaDens (γ / 2) h s z) ∂ρ) atTop (𝓝 0)
  test : Sk03.LocTest h

/-- The base `σ` on `V` and the base `σ'` near `ψ(V)` correspond in dimension `d`: `σ'(ψ(B)) = ∫_B |ψ'|^d dσ` for Borel `B ⊆ V`. -/
def BaseChart (d : ℝ) (ψ : ℂ → ℂ) (V : Window) (σ σ' : Measure ℂ) : Prop :=
  ∀ B ⊆ points V, MeasurableSet B → σ' (ψ '' B) = ∫⁻ z in B, ENNReal.ofReal (‖deriv ψ z‖ ^ d) ∂σ

/-- For a field on the plane, the approximations of `23.5` are those of the restriction of the field to `ℍ`. -/
theorem chaosSeq_eq (γ : ℝ) (h : PlaneField) (ρ : Measure ℂ) : chaosSeq γ h ρ = chaosOn γ (restrictField hWin h) ρ := by
  sorry

/-- The limit is unique. -/
theorem ChaosGood.unique {γ : ℝ} {U : Window} {h : Fld U} {ρ M M' : Measure ℂ} (H : ChaosGood γ h ρ M) (H' : ChaosGood γ h ρ M') :
    M = M' := by
  sorry

/-- **The chart rule for the chaos.** One field `h` on `U`, good over the base `σ'`, and every conformal `ψ : V → U` with a base `σ`
that corresponds to `σ'` in the dimension of the content: the field `h ∘ ψ + Q log |ψ'|` is good over `σ`, and its chaos is the
image of the chaos of `h` under `ψ⁻¹`. -/
theorem chaos_chart {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U V : Window} {h : Fld U} {σ σ' M : Measure ℂ} (H : ChaosGood γ h σ' M)
    {ψ : ℂ → ℂ} (hψ : Conf ψ V U) (hσ : BaseChart (dim γ) ψ V σ σ') :
    ∃ M' : Measure ℂ, ChaosGood γ (chg γ V ψ h) σ M' ∧ ∀ B ⊆ points V, MeasurableSet B → M' B = M (ψ '' B) := by
  sorry

/-- **All continuous additions at once.** The addition need only be continuous in `U`. -/
theorem ChaosGood.add {γ : ℝ} {U : Window} {h : Fld U} {ρ M : Measure ℂ} (H : ChaosGood γ h ρ M) {φ : ℂ → ℝ}
    (hφ : ContinuousOn φ (points U)) :
    ChaosGood γ (h + regular U φ) ρ (M.withDensity fun z => ENNReal.ofReal (Real.exp (γ / 2 * φ z))) := by
  sorry

/-- **The chaos is local.** On a smaller window it is the restriction. -/
theorem ChaosGood.restrict {γ : ℝ} {U W : Window} (hW : W ≤ U) {h : Fld U} {ρ M : Measure ℂ} (H : ChaosGood γ h ρ M) :
    ChaosGood γ (restrictField W h) ρ (M.restrict (points W)) := by
  sorry

/-- **Almost every field is good** (limit, vanishing bands and test estimate), under the hypotheses of `n23_5_chaos`: the free
field of the plane, read in `ℍ`, over an independent random base of finite `p`-energy, `p > γ²/4`. With `ChaosGood.add`,
`ChaosGood.restrict` and `chaos_chart` this is one event for all continuous additions, all smaller windows and all charts, also
random ones. -/
theorem chaos_bands (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → PlaneField) (A : Ω → Curve) (ρ : Curve → Measure ℂ) (hρ : Measurable ρ)
    (hg : HasLawOn P g planeGFF) (hA : HasLawOn P A (adjLaw (γ ^ 2) 0 0)) (hi : IndepFun g A P)
    (he : ∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, ∃ p : ℝ, γ ^ 2 / 4 < p ∧ HasFiniteEnergy (ρ a) p) :
    ∀ᵐ x ∂P, ∃ M : Measure ℂ, ChaosGood γ (restrictField hWin (g x)) (ρ (A x)) M := by
  sorry

end MoT.N23
