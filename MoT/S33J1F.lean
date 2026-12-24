import MoT.S29N3AF

/-!
# Piece 29.N3c: a disk has one side

`ae_smp`: almost every sample is as in `Smp`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33J1

open MoT.For MoT.Zip MoT.Sk28

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-- Almost every sample is as in `Smp`. -/
theorem ae_smp (hγ : Range γ) (H : Setting γ P h c) :
    ∀ᵐ ω ∂P, ∃ d φ, Smp γ (h ω, c ω) (cTime γ (h ω, c ω)) (cClock γ (h ω, c ω)) d φ := by
  have hf := ae_all_iff.2 fun e => HasLawOn.ae (forest_law hγ H e) (ae_path hγ e)
  filter_upwards [ae_chord hγ H, clock hγ H, hf, MoT.S29N3A.ae_sweeps hγ H] with ω h1 h2 h3 h4
  obtain ⟨d, φ, hG⟩ := exists_glue (x := (h ω, c ω)) h1.2 h1.1 h2.1
  exact ⟨d, φ, hG, h2.2.1, h2.2.2.1, h2.2.2.2, fun e => (h3 e).path, fun e => (h3 e).path.core, fun e => (h3 e).root, h4.1⟩

/-- **29.N3c, a disk has one side.** -/
theorem disk_side : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} (hγ : Range γ) (H : Setting γ P h c),
    ∀ᵐ ω ∂P, ∀ U e e' b b', IsBubble (capOf (c ω)) e U b → IsBubble (capOf (c ω)) e' U b' → e = e' := by
  intro γ Ω _ P h c hγ H
  filter_upwards [ae_smp hγ H] with ω hω U e e' b b' hb hb'
  obtain ⟨d, φ, S⟩ := hω
  exact one_side_det S hb hb'

end MoT.S33J1
