import MoT.Num.N23_RayDef

/-! # 23.6, the chaos densities at every point of the plane

`chaosDens` is zero where the disk leaves `ℍ`, which is right for the chord of 23.5 and wrong for a patch of a ray anywhere in
the plane. These are the same densities without that condition; on compact subsets of `ℍ` the two agree for large `s`, so the
vague limits on `ℍ` are the same. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped NNReal ENNReal Real
open IGBlueprint

namespace MoT.N23

/-- `ε^{k/8} exp((γ/2) h_ε(z)) · exp(-(k/8) I)` with `ε = e^{-s}`. -/
def chaosDensAll (γ : ℝ) (h : PlaneField) (s : ℝ) (z : ℂ) : ℝ :=
  Real.exp (-(γ ^ 2 / 8) * (s + logEnergy bulkBump)) * Real.exp (γ / 2 * h (asTest ⊤ (atScale bulkBump z s)))

/-- `chaosSeq` with `chaosDensAll`. -/
def chaosSeqAll (γ : ℝ) (h : PlaneField) (ρ : Measure ℂ) (j : ℕ) : Measure ℂ :=
  ρ.withDensity fun z =>
    ENNReal.ofReal (((2 ^ j : ℕ) : ℝ)⁻¹ * ∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * ((2 ^ j : ℕ) : ℝ)), chaosDensAll γ h s z)

end MoT.N23
