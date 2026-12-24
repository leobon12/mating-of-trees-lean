import MoT.Anc7Def

/-!
# Anchor 7.2: the field in the current disk (text Lemma 7.2, `l:diskkernel`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

open Anc7

/-- **Lemma 7.2** (`paper/parts/10-reverse.tex`, lines 224 to 231). Let `w > 0`, let `a` be the whole-plane
`SLE_k(w-2)` and `h = G - α₀ log|z|`, `α₀ = Q - w/(2γ)`, with `G` a whole-plane free field independent of the
entire curve, modulo constants. For each deterministic reverse time `t`, given `𝒟_t`, the field `Φ_t^* h`
is, modulo constants, the free field on the disk plus the mean `eq:kernelmean` with `r = w + 2`, at the
current driving point `U_t` and force point `V_t`.

Readings and repairs (`docs/reading/sections-07-10.md`): G3, `𝒟_t` is the marked driver only (`drivenBy`); if the physical
chart `Φ_t` were in it the statement would be false. The inward process is the image under `1/z` of the
library's outward ray, its reverse time is `t = -s`. All `w > 0` are allowed, with and without collisions. -/
theorem anc_7_2 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {a : Ω → PlaneRay} {h : Ω → PlaneField} (E : InwardPair γ w P a h) (t : ℝ) :
    Anc6.FreeGiven ((drivenBy t).comap a) P dWin S03F1.kerD
      (fun ω => Anc6.Frame.disk.mean γ (w + 2) (rayTip (a ω) t) (rayForce (a ω) t))
      (fun ω => fieldInDisk γ (a ω) (h ω) t) := by
  sorry

end MoT.Anc
