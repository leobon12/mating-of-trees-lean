import MoT.S29N3BJ
import MoT.S29N3BH

/-!
# Piece 29.N3b: the exterior beads of the chord

Text: `paper/parts/43-sweep.tex`, lines 68 to 195, points 2 and 3 of Lemma 29.1.
Parts A to H are deterministic: on a sample as in `Smp` every exterior piece is a disk with sweep (`Smp.bubble`, `Smp.all`) and every such sweep has the
glued bank as swept arc, in the time of the line (`Smp.exterior`). Parts I, J: almost every sample is as in `Smp`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set IGBlueprint

namespace MoT.S29N3B

open MoT.For MoT.Zip MoT.Sk28

open scoped ProbabilityTheory Filter Topology NNReal ENNReal Real Classical in
/-- **29.N3b. Exterior beads.** In contour time `ExteriorSweepBy` holds on both sides; every component outside the wall of side `s` is an exterior bead of
side `s`. -/
theorem exterior_beads : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} (hγ : Range γ) (H : Setting γ P h c),
    ∀ᵐ ω ∂P, (∀ e, ExteriorSweepBy γ (cClock γ (h ω, c ω)) (h ω, c ω) e) ∧
      ∀ U, IsComp (IGBlueprint.H \ range (capOf (c ω)).η) U → ∀ s, Outer (c ω) s (pt '' U) →
        ∃ b, IsBubble (capOf (c ω)) s U b ∧ b.op ≠ ⊥ := by
  intro γ Ω _ P h c hγ H
  filter_upwards [ae_smp hγ H] with ω hω
  obtain ⟨hN, d, φ, hS⟩ := hω
  refine ⟨fun e => ?_, fun U _ s hO => ?_⟩
  · obtain ⟨E, S⟩ := hS e
    exact S.exterior hN
  · obtain ⟨E, S⟩ := hS s
    exact S.all hO

end MoT.S29N3B
