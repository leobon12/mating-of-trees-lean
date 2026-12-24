import MoT.SrfLaws
import MoT.POIADef

/-!
# Words for 24.tagLaw: the tagged bead

A tagged bead is a bead `h` of the thin wedge of weight `w = 2 - k/2` with one point `z > 0` on its right bank (the positive ray).
The filling is not part of the word. `x`, `y` are the total lengths of the left and the right bank. The law of the tag (24.3) is
proportional to `e^{-x} n_w(dB) ν_{B,R}(dz)`; it is used through its integrals, as `MoT.Lev.potInt` is.

The bead of a sample `(ω, T)` of `ℙ°` needs the identification of the gaps of the record set with the beads (24.N1b); here is
only the law which that bead has by 24.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory IGBlueprint MoT MoT.POIA
open scoped NNReal ENNReal

namespace MoT.Sec24Tag

/-- The bead measure `n_w` of the thin wedge of weight `w = 2 - γ²/2`, as in `MoT.thinRaw`; its drift is `(γ² - 2)/γ`. -/
def tagBeads (γ : ℝ) : Measure HField := beadMeasure γ (-wedgeDrift γ (2 - γ ^ 2 / 2))

/-- `∫ n_w(dB) e^{-x} ∫ ν_{B,R}(dz) F(B, z)`, with `e^{-∞} = 0`. -/
def tagBeadInt (γ : ℝ) (F : HField → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ h, nexp (bankTotal γ h .left) * ∫⁻ z, F h z ∂bankLen γ h .right ∂tagBeads γ

/-- `Φ₁ = n_w(y e^{-x})`. -/
def tagNorm (γ : ℝ) : ℝ≥0∞ := tagBeadInt γ fun _ _ => 1

/-- `E F(B, z)` for the tagged bead. (`24.3` says `0 < Φ₁ < ∞`.) -/
def tagBeadMean (γ : ℝ) (F : HField → ℝ → ℝ≥0∞) : ℝ≥0∞ := tagBeadInt γ F / tagNorm γ

/-- `E F(B, z)` for the tagged bead conditioned on `y > R`. -/
def tagBeadLong (γ : ℝ) (R : ℝ≥0∞) (F : HField → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  tagBeadInt γ (fun h z => if R < bankTotal γ h .right then F h z else 0) /
    tagBeadInt γ (fun h _ => if R < bankTotal γ h .right then 1 else 0)

end MoT.Sec24Tag
