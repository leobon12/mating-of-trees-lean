import MoT.S03F1Def
import MoT.SrfLaws

/-!
# 3.F3, with 3.F1: the pinned free field on the half plane determines its radial and lateral parts

`S03TW.f3_split`: the converse direction of `anc_3_text_radial`. The two one-sided radial motions and the lateral field are measurable functions of the
pinned field `h`, with the product law, and `h` is rebuilt from them.

`S03TW.f1_translate` (change of pin and translation, 3.F1): `h(· + e)`, `e = e^1`, is again the pinned field plus a constant `c`, the average of `h` over the
unit semicircle about `e`. `c` is centered Gaussian, and it is a function of the new field outside the closed unit half disk: the semicircle
`|z + e| = 1` of the old pin lies in `|z| ≥ e - 1 > 1`.

Used by 24.N14.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped NNReal ENNReal Real Classical

namespace MoT.Sec3F3

/-- The law of the free field on the half plane with zero average over the unit semicircle. -/
def pinned : Measure HField := gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi)

/-- The radial part `√2 B(log ‖z‖)` for the two one-sided motions `w`: outer side `w.1`, inner side `w.2`. -/
def radial (w : HalfPath × HalfPath) (z : ℂ) : ℝ :=
  √2 * if 0 ≤ Real.log ‖z‖ then w.1 (Real.log ‖z‖).toNNReal else w.2 (-Real.log ‖z‖).toNNReal

/-- The half plane outside the closed unit half disk. -/
def extWin : Window := ⟨{z | 0 < z.im ∧ 1 < ‖z‖},
  (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt continuous_const continuous_norm)⟩

end MoT.Sec3F3
