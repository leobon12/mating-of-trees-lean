import MoT.SkBDef
import MoT.AncLen

/-!
# Border pieces of Sections 18, 19 and 20: contacts, walls, arms, one bead, the tree

`S = markTimes η z ∪ range T` are the visits of countably many prescribed points and countably many fixed times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc

namespace MoT.SkB

variable {Ω : Type} [MeasurableSpace Ω]

/-! ## 19.N19.4, 19.N19.5: the increments inside one bead -/

/-- **19.N19.5.** For each side one Borel function `g` of a decorated bead and a local time, chosen before the coupling (it is the length of the arc `α i`
minus the bank length up to the extreme point). At every fixed `a`, almost surely: (a) for all beads at once and almost every pair of times inside
the bead the increment is a difference of two values of `g` (this is `lemma19_2_bead`); (b) for every timed list, every bead and almost every time in
it, the increment from `a` is the value of `g` minus the lengths of the banks of the beads before. Text: 25-halves 133–253. -/
theorem n19_5 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ g : Side → DBead γ 1 × ℝ → ℝ × ℝ, (∀ e, Measurable (g e)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ (a : ℝ) (e : Side), ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          (∀ V p, IsComp (onSphere (win (halfImage η a e))) V → IsBlock γ (h x) (outward η a e) V p →
            ∀ᵐ q : ℝ × ℝ, 0 < q.1 → 0 < q.2 → pt (η.η (a + e.sign * q.1)) ∈ V → pt (η.η (a + e.sign * q.2)) ∈ V →
              ∀ i, increment γ (h x) η i (a + e.sign * q.1) (a + e.sign * q.2) =
                coord i (g e (DBead.mk γ p, filledIn γ (h x) η a e V q.2)) -
                  coord i (g e (DBead.mk γ p, filledIn γ (h x) η a e V q.1))) ∧
          ∀ r V F b, HalfLift γ (h x) η a e r V F b → ∀ n l p, r n = some (l, p) → ∀ᵐ u, u ∈ beadTimes η a e (V n) →
            ∀ i, Anc.prefixLen γ (forget r) (bankOf e i) n < ⊤ ∧ increment γ (h x) η i a (a + e.sign * u) =
              coord i (g e (DBead.mk γ p, u - sInf (beadTimes η a e (V n)))) -
                (Anc.prefixLen γ (forget r) (bankOf e i) n).toReal := by
  sorry

end MoT.SkB
