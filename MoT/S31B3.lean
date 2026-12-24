import MoT.S31B3H

/-!
# Piece 31.B3: the map `Π` of the welded surface, continuous on the closed half-plane

The proof for one sample is `glue_det` (part H); almost every sample is good by `ae_ready`.
Text `43-sweep.tex`, lines 300 to 309, and `45-stationary.tex`, lines 14 to 172.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B3

/-- **31.B3. The map `Π`** of the closed half-plane into the closure of `D_s`: conformal off the two walls, at equal times on the two chords,
no real point goes into `D_s`, every disk of `D_s` is met, and almost every point of a wall goes to a point visited once, after `u`, in `ℍ`. -/
theorem glue_map : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h h' : Ω → HField} {c c' : Ω → Curve} (hγ : Zip.Range γ) (H : Zip.Setting γ P h c) (H' : Zip.Setting γ P h' c') (u : ℝ≥0)
    (hT : ∀ᵐ ω ∂P, MoT.Sk31.Triple γ (h ω, c ω) (h' ω, c' ω) u) (hM : ∀ᵐ ω ∂P, ∃ q, MoT.Sk31.MidMap γ (h ω, c ω) (h' ω, c' ω) u q),
    ∀ᵐ ω ∂P, ∃ q, MoT.Sk31.GlueMap γ (h ω, c ω) (h' ω, c' ω) u q := by
  intro γ Ω _ P h h' c c' hγ H H' u hT hM
  filter_upwards [ae_ready hγ H u, ae_ready hγ H' u, hT, hM] with ω R R' T hq
  obtain ⟨q, M⟩ := hq
  exact glue_det R R' T M

end MoT.S31B3
