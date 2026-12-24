import MoT.S31B4E
import MoT.ZipTests

/-!
# Piece 31.B4: `Π` is conformal from `ℍ` onto `D_s`

Text `45-stationary.tex`, lines 14 to 172 (Theorem 31.1).

*Shorter than the plan.* (a) Each wall alone is an `SLE_k` chord in `ℍ` (28.C2), so 12.R3 is applied to both in `ℍ`; the law of one wall
given the other is not used. (c) The points of `ℍ` which `Π` does not send into `D_s` have no island, as the complement of `D_s` is connected;
so a continuum of them lies in one wall, near one of its points *all* points of the walls are bad, and there is a bank of a piece between the
walls. The bank vector of the welding is continuous, so a set of lengths of positive measure is bad, against `GlueMap.once`.

Not used: 29.N3, 3.A5.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B4

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h h' : Ω → HField} {c c' : Ω → Curve}

theorem ae_clock (hγ : Zip.Range γ) (H : Zip.Setting γ P h c) : ∀ᵐ ω ∂P, Clock γ (h ω, c ω) := by
  filter_upwards [H.ae_drives hγ, ae_qnt hγ H] with ω h1 h2 using ⟨h1, h2.1, h2.2⟩

theorem ae_reg (hγ : Zip.Range γ) (H : Zip.Setting γ P h c) : ∀ᵐ ω ∂P, Reg γ (h ω, c ω) := by
  filter_upwards [ae_clock hγ H, ae_walls hγ H, ae_finite hγ H] with ω h1 h2 h3 using ⟨h1, h2.1, h2.2, h3⟩

/-- **31.B4. `Π` is conformal from `ℍ` onto `D_s`**, for all maps `Π` at once on one null set (text `45-stationary.tex`, Theorem 31.1). `x' = (h', c')` is a second sample of the setting, `Π` a map as in 31.B3. -/
theorem glue_conformal (hγ : Zip.Range γ) (H : Zip.Setting γ P h c) (H' : Zip.Setting γ P h' c') (u : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ q, Sk31.GlueMap γ (h ω, c ω) (h' ω, c' ω) u q →
      DifferentiableOn ℂ q IGBlueprint.H ∧ BijOn q IGBlueprint.H (Sk31.remains γ (h ω, c ω) u) := by
  filter_upwards [ae_clock hγ H, ae_reg hγ H'] with ω h1 h2 q hq using glue_onto h1 h2 hq

end MoT.S31B4
