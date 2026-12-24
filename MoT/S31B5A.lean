import MoT.S31B4
import MoT.S31B5AB
import MoT.S31B5AC

/-!
# Piece 31.B5a: the second sample is the actual cut, up to dilation.

Text `45-stationary.tex`, lines 4 to 13.

`Π` is conformal from `ℍ` onto `D_s` (31.B4, a premise here), so `f_s ∘ Π` is an automorphism of `ℍ`. The chord of `x'` is in `ℍ` at a dense set
of times, and there `f_s ∘ Π` carries it to the continuation. Times going to `0` and to `∞` give that it fixes `0` and `∞`: it is a dilation, and
the curves agree at the same time. The fields agree off the two walls, which are thin (15.O1), hence everywhere, as both are in `H^{-1/8}_loc`
(15.O3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B5A

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h h' : Ω → HField} {c c' : Ω → Curve}

/-- **31.B5a. The second sample is the actual cut**, up to dilation, for all maps `Π` at once on one null set (text `45-stationary.tex`, lines 4
to 13; 2.e, 2.f). `x' = (h', c')` is a second sample of the setting, `Π` a map as in 31.B3 with the conclusion of 31.B4. -/
theorem actual_cut (hγ : Zip.Range γ) (H : Zip.Setting γ P h c) (H' : Zip.Setting γ P h' c') (u : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ q, Sk31.GlueMap γ (h ω, c ω) (h' ω, c' ω) u q → DifferentiableOn ℂ q IGBlueprint.H →
      BijOn q IGBlueprint.H (Sk31.remains γ (h ω, c ω) u) →
        Zip.deco γ (Zip.cutNat γ (h ω, c ω) u) = Zip.deco γ (h' ω, c' ω) := by
  have hO := (S15O3.fields (S31B4.range_two hγ)).2.2.2.1
  filter_upwards [S31B4.ae_clock hγ H, S31B4.ae_clock hγ H', ae_thin hγ H', ae_sob hγ H, ae_sob hγ H']
    with ω h1 h2 h3 h4 h5 q G hd hb
  exact one_sample h1 h2 h3 h5 (fun f hf => hO hWin hWin f _ hf h4) G hd hb

end MoT.S31B5A
