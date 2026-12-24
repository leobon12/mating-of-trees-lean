import IGBlueprint.Lib.N50_2FinZStc
import MoT.ZipDisk

/-!
# Piece 35.J3, words: the dilation of a field with its chord, and of what belongs to them

Two pairs `(h, c)` are the same decorated surface exactly when they differ by a dilation (`exists_dl` in `S35J3A`). `dl γ s x` is the pair `x` in
the chart multiplied by `s`: the chord is `s c`, the field is read through `z ↦ z / s`.
-/

set_option autoImplicit false
noncomputable section

open Set IGBlueprint
open scoped NNReal

namespace MoT.S35J3

/-- The set `s U`. -/
def sc (s : ℝ≥0) (U : Set ℂ) : Set ℂ := (fun z : ℂ => ((s : ℝ) : ℂ) * z) '' U

/-- The pair `(h, c)` in the chart multiplied by `s`. -/
def dl (γ : ℝ) (s : ℝ≥0) (x : HField × Curve) : HField × Curve :=
  (chg γ hWin (mulChart (((s : ℝ)⁻¹ : ℝ) : ℂ)) x.1, x.2.map (dilation s))

/-- A disk of the chord with its sweep, in the chart multiplied by `s`: capacity times are multiplied by `s²`. -/
def dlSw (s : ℝ≥0) (b : Zip.Sweep) : Zip.Sweep := ⟨dilation s ∘ b.F, b.op, fun x => s ^ 2 * b.T x⟩

end MoT.S35J3
