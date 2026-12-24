import MoT.Anc12Weld
import MoT.Anc11Def

/-! # Anchor 12.2 (text Lemma 12.2, `l:compare`, `paper/parts/16-inverse.tex`) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- All data of a configuration, as an element of a measurable space. -/
def Weld.data (x : Weld) : (HField × Curve) × Measure ℝ × Measure ℂ := ((x.h, x.c), x.ray, x.seam)

/-- **Text 12.2 (comparison of two weldings).** `R` is the rule of Lemma 3.3 which recovers a field from its
area.
1. The two ordered chains of a configuration exist: there are lists of the components on both sides, and
   `Weld.sides` are the chains of any such lists.
2. Two configurations with the same two ordered chains of marked fields (hence the same areas and ordinary
   banks) are the same up to a unique positive dilation, if the *first* chord is locally removable in the open
   half-plane. The dilation carries field, chord and all arc measures.
3. "The normalized configuration is determined measurably on any law with these properties": there is a
   measurable map `f` with `f (chains) = configuration` almost surely. "The same comparison applies to a
   candidate with the same inputs": on any other probability space, a normalized configuration whose chains
   have the same law is also `f (chains)` almost surely, with no removability assumed for it.

Repairs (`docs/reading/sections-11-13.md`): G13, the hypotheses which the text collects before the lemma are the fields of
`Weldable`; only the first chord is removable. Removability is needed for homeomorphisms only
(`LocRemHomeo`, the definition of the text). In 3, that the two chains are a random variable is a hypothesis
(it is a statement about the word `sector`, `SrfOpen.lean`). In part 3 the rule `R` is Borel, as the rule of 3.3 is (`anc_3_3`); for an arbitrary function
`R` part 3 is false. -/
theorem anc_12_2 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (R : Measure ℂ → HField) :
    (∀ x : Weld, Weldable γ R x → (∃ d, IsCut γ x.raw d) ∧
      ∀ d, IsCut γ x.raw d → x.sides γ = (plainBeads γ (d .left).out, plainBeads γ (d .right).out)) ∧
    (∀ x y : Weld, Weldable γ R x → Weldable γ R y → LocRemHomeo H x.c.finiteTrace →
      x.sides γ = y.sides γ → ∃! a : ℝ, 0 < a ∧ y = x.dilate γ a) ∧
    (Measurable R → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Weld),
      AEMeasurable (fun ω => (X ω).data) P → AEMeasurable (fun ω => (X ω).sides γ) P →
      (∀ᵐ ω ∂P, Weldable γ R (X ω) ∧ (X ω).normalized ∧ LocRemHomeo H (X ω).c.finiteTrace) →
      ∃ f : Chain (Bead γ) × Chain (Bead γ) → (HField × Curve) × Measure ℝ × Measure ℂ,
        Measurable f ∧ (∀ᵐ ω ∂P, f ((X ω).sides γ) = (X ω).data) ∧
        ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (Y : Ω' → Weld),
          AEMeasurable (fun ω => (Y ω).data) P' →
          HasLawOn P' (fun ω => (Y ω).sides γ) (P.map fun ω => (X ω).sides γ) →
          (∀ᵐ ω ∂P', Weldable γ R (Y ω) ∧ (Y ω).normalized) →
          ∀ᵐ ω ∂P', f ((Y ω).sides γ) = (Y ω).data) := by
  sorry

end MoT.Anc
