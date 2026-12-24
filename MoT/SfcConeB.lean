import MoT.SkBJoin

/-! # Continuation of `SfcCone` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Sfc

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### Section 19 -/

/-- **Lemma 19.2 for one bead** (Section 27.6, "a local consequence of the proof of Lemma 19.2"). For each side one Borel function `g` of a decorated bead and a local time: at every fixed `a`, for all
beads of the half at once and almost every pair of times inside the bead, the increment of the lengths is the difference of
the two values of `g`. The lengths of the banks of the earlier beads cancel. -/
theorem lemma19_2_bead (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    ∃ g : Side → DBead γ 1 × ℝ → ℝ × ℝ, (∀ e, Measurable (g e)) ∧
      ∀ (a : ℝ) (e : Side), ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ V p, IsComp (onSphere (win (halfImage η a e))) V → IsBlock γ (h x) (outward η a e) V p →
          ∀ᵐ q : ℝ × ℝ, 0 < q.1 → 0 < q.2 → pt (η.η (a + e.sign * q.1)) ∈ V → pt (η.η (a + e.sign * q.2)) ∈ V →
            ∀ i, increment γ (h x) η i (a + e.sign * q.1) (a + e.sign * q.2) =
              coord i (g e (DBead.mk γ p, filledIn γ (h x) η a e V q.2)) -
                coord i (g e (DBead.mk γ p, filledIn γ (h x) η a e V q.1)) :=
  MoT.SkB.lemma19_2_bead γ hγ P h ξ hC

end MoT.Sfc
