import MoT.Anc6Def
import MoT.LevBasic
import MoT.S07ADef

/-!
# Anchor 7.1: the reverse coupling in the half-plane (text Lemma 7.1, `l:chordkernel`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc7

/-- The path of a real process as a function on the real line (constant before time zero). -/
def line {Ω : Type} (U : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ) : ℝ := U t.toNNReal ω

/-- **The marked reverse driver `eq:chordrev`** through the finite stopping time `T`: the force `V` and
the driving point `U` are adapted, `dV = -2 dt/Z`, `dU = γ dB - r dt/Z` with `Z = V - U`; the gap has one
weak sign, `1/Z` is integrable and the zeros of `Z` form a null set (`S07A.RevMarked`). -/
structure Driver (γ r : ℝ) {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ)
    (B U V : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0) : Prop where
  brown : IsBrownianReal B P
  filt : Lev.IsIncrFilt 𝓕 B P
  adaptedU : ∀ t, Measurable[𝓕 t] (U t)
  adaptedV : ∀ t, Measurable[𝓕 t] (V t)
  stop : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0)
  marked : ∀ᵐ ω ∂P, S07A.RevMarked (line U ω) (line V ω) 0 (T ω)
  drive : ∀ᵐ ω ∂P, ∀ t ≤ T ω,
    U t ω = U 0 ω + γ * B t ω - r * ∫ x in (0 : ℝ)..t, (line V ω x - line U ω x)⁻¹

end MoT.Anc7

namespace MoT.Anc

open Anc6 Anc7

/-- **Lemma 7.1** (`paper/parts/10-reverse.tex`, lines 98 to 145, with the paragraph after the proof).
`F_{σ,T}` is the centered reverse map from the frame at time `σ` to the frame at time `T`. Let `K` be a
field in the frame at the finite stopping time `T` which, given the driver through `T`, is the free field on
`ℍ` plus the current mean `(2/γ) log|z| - (r/γ) log|z - Z_T|`, modulo constants. Then for each stopping time
`σ`, on `σ ≤ T`, given the driver through `σ`, the pullback of `K` by `F_{σ,T}` (with the term `Q log|F'|`)
is the free field plus the mean at `σ`, modulo constants. For `σ = 0` this is the lemma as it is printed.

The second half is the case without force: driver `γ B`, mean `(2/γ) log|z|`. Here `γ > 0` is arbitrary.

Readings and repairs (`docs/reading/sections-07-10.md`): G1, the conditional form at the time `σ`, which §8.3, §11.2 and §16
use (the text gets it by a restart). G2, which starts and stops are meant: `Driver` asks that the gap has
one weak sign, that `1/Z` is integrable through `T` and that the zeros are a null set; so both cases of the
text are included, the killed one (separated start, `T` at most the first zero) and the recurrent one. The
weight `r` is any real number, and `γ > 0` is enough also with force; both are more than the text claims.
The sentence of the text "the terminal Gaussian part is sampled independently of the stopped data" is the
hypothesis on `K`. -/
theorem anc_7_1 {γ r : ℝ} (hγ : 0 < γ) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} :
    (∀ (U V : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0) (K : Ω → HField) (D : Driver γ r P 𝓕 B U V T),
      FreeGiven D.stop.measurableSpace P hWin S03F1.kerH
        (fun ω => Anc6.Frame.half.mean γ r 0 ((V (T ω) ω - U (T ω) ω : ℝ) : ℂ)) K →
      ∀ (σ : Ω → ℝ≥0) (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)),
        FreeGivenOn hσ.measurableSpace P {ω | σ ω ≤ T ω} hWin S03F1.kerH
          (fun ω => Anc6.Frame.half.mean γ r 0 ((V (σ ω) ω - U (σ ω) ω : ℝ) : ℂ))
          (fun ω => chg γ hWin (S07A.FRev (line U ω) (σ ω) (T ω)) (K ω))) ∧
    (IsBrownianReal B P → Lev.IsIncrFilt 𝓕 B P → ∀ (T : Ω → ℝ≥0) (K : Ω → HField)
      (hT : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0)),
      FreeGiven hT.measurableSpace P hWin S03F1.kerH (fun _ z => 2 / γ * Real.log ‖z‖) K →
      ∀ (σ : Ω → ℝ≥0) (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)),
        FreeGivenOn hσ.measurableSpace P {ω | σ ω ≤ T ω} hWin S03F1.kerH
          (fun _ z => 2 / γ * Real.log ‖z‖)
          (fun ω => chg γ hWin (S07A.FRev (fun t => γ * line B ω t) (σ ω) (T ω)) (K ω))) := by
  sorry

end MoT.Anc
