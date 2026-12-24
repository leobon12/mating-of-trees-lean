import MoT.SfcCone
import MoT.Pf.S18_N5y
import MoT.Pf.S18_N5s

/-!
# 18.N18.5: contacts of two walks and repeats of one walk have quantum length zero

`docs/reading/sections-17-20.md`, N18.5; `paper/proof.tex`, "Measures tested against the other passage" and the proof of
the lemma on the marks. The three clauses are word for word the fields `simple`, `other` and `same` of `GoodWalks`
(`MoT.SfcCone`), at the visits of the prescribed points `z` and at Lebesgue almost every finite tuple of further times, as
in `lemma18_1`. Deterministic times are not claimed here: they are added by 18.N18.7.

The first clause is 18.N18.4 (`n18_5_of_contacts`), the other two are `contactNull`; what is still open lies below these.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc

namespace MoT

/-- **N18.5.** Almost surely, for almost every tuple of times, at all these times and at the visits of the prescribed points:
repeated visits of a walk have no length, neither have its visits to a walk of the other colour, nor its visits before the
merger to another walk of the same colour. -/
theorem n18_5 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (n : ℕ) :
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ,
      let c := quantumCurve γ (h x) (ξ x)
      let S := markTimes c z ∪ range s
      (∀ t ∈ S, ∀ i, let A := walk (γ ^ 2) c t i
        wallLen γ (h x) A {a ∈ unitInterval | A.run a ∈ A.multiple} = 0) ∧
      (∀ u ∈ S, ∀ t ∈ S, ∀ i, let A := walk (γ ^ 2) c u i; let B := walk (γ ^ 2) c t i.opp
        wallLen γ (h x) A {a ∈ Ioo 0 1 | A.run a ∈ B.trace} = 0) ∧
      (∀ u ∈ S, ∀ t ∈ S, u ≠ t → ∀ i, let A := walk (γ ^ 2) c u i; let B := walk (γ ^ 2) c t i
        wallLen γ (h x) A {a ∈ Ioo 0 (A.merger B).1 | A.run a ∈ B.trace} = 0) :=
  MoT.Pf.S18_N5.n18_5_of_contacts γ hγ P h ξ hC z n
    (MoT.Pf.S18_N5s.contactNull γ hγ (MoT.Pf.S18_N5.gateNullChart hγ) P h ξ hC z n)

end MoT
