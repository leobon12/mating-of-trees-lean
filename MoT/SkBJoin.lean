import MoT.S19BS

/-!
# What the border pieces give

* the numbered statements which they contain: 17.1, 18.1, 19.1, 19.2, 19.2 for one bead, 19.3, and 21.1;
* the two principles of typical times, 17.N17.6 and 17.N17.7, as used by the rows of Sections 18 to 27.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical unitInterval
open IGBlueprint MoT.Sfc

namespace MoT.SkB

variable {Ω : Type} [MeasurableSpace Ω]

/-! ## The other numbered statements -/

/-- **Lemma 19.2.** -/
theorem lemma19_2 : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (a : ℝ) (e : Side) (u : ℝ) (hu : 0 ≤ u),
    ∃ g : Chain (DBead γ 1) → ℝ × ℝ, Measurable g ∧
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ r, IsHalf γ (h x) η a e r → ∀ i, coord i (g (beads γ r)) = increment γ (h x) η i a (a + e.sign * u) := MoT.Pf.S19_N5.lemma19_2

/-- **Lemma 19.2 for one bead**, with a function `g` chosen before the coupling. -/
theorem lemma19_2_bead : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ),
    ∃ g : Side → DBead γ 1 × ℝ → ℝ × ℝ, (∀ e, Measurable (g e)) ∧
      ∀ (a : ℝ) (e : Side), ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ V p, IsComp (onSphere (win (halfImage η a e))) V → IsBlock γ (h x) (outward η a e) V p →
          ∀ᵐ q : ℝ × ℝ, 0 < q.1 → 0 < q.2 → pt (η.η (a + e.sign * q.1)) ∈ V → pt (η.η (a + e.sign * q.2)) ∈ V →
            ∀ i, increment γ (h x) η i (a + e.sign * q.1) (a + e.sign * q.2) =
              coord i (g e (DBead.mk γ p, filledIn γ (h x) η a e V q.2)) -
                coord i (g e (DBead.mk γ p, filledIn γ (h x) η a e V q.1)) := by
  intro Ω _ γ hγ P h ξ hC
  obtain ⟨g, hg, H⟩ := MoT.S19BS.n19_5 γ hγ
  exact ⟨g, hg, fun a e => (H P h ξ hC a e).mono fun x hx => hx.1⟩

end MoT.SkB
