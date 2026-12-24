import MoT.Anc6EDef

/-!
# Anchor 6.3: the actual marks (text Theorem 6.3, `t:births`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

open Anc6

/-- **Theorem 6.3 (The actual marks)** (`paper/parts/09-marks.tex`, lines 3 to 70). Let `0 < w < k/2` and let
an exploration satisfy (i), (ii) (`Exploration`). Then on an extension `q : Ω' → Ω` there is a sample `r`
of the Poisson process of intensity `ds n_w` (`thinRaw γ w`), independent of everything observed at the
start `S 0`, such that

1. the complete actual components, in their order, are an initial segment of `r`, through a label
   `Λ ∈ [0,∞]` which may depend on the sample;
2. the components completed by each block end `S j` are an initial segment through a finite label;
3. there is a clock `ℓ`, on the original space, continuous and nondecreasing in exploration time, zero up
   to `S 0`, constant on closed gaps, equal there to the label of the component; it is recovered from the
   counts by area, by each bank length and by the lifetime of `eq:clockBES`;
4. if the total explored area is infinite then the components are the whole sample; and if this happens
   almost surely then the ordered chain of the components has the law of the thin wedge.

Readings and repairs (`docs/reading/sections-03-06.md`): G12, "initial segment, with a choice at the atom" is `Initial`.
G13, the last sentence holds for the random `Λ`. "Any fixed standard Borel record already observed at the
start" is here the whole σ-algebra at `S 0`; the proof of the text gives this. All further measures, ends and
the radial process are functions of the complete field, so they are contained in `mark_eq`. The one
filtration `𝒢` stands for the observations with the geometric information; it is not completed and not
right continuous. That completed components are observed follows from `left` and `shift`, so it is no
separate hypothesis. -/
theorem anc_6_3 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2)
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip}
    {pos : ℝ≥0 → Ω → ℝ} (E : Exploration γ w P 𝒢 D S H pos) :
    ∃ ℓ : Ω → ℝ≥0 → ℝ≥0, (∀ t, AEMeasurable (fun ω => ℓ ω t) P) ∧
      (∀ᵐ ω ∂P, Continuous (ℓ ω) ∧ Monotone (ℓ ω) ∧ ℓ ω (S 0 ω) = 0 ∧
        (∀ g : Gap D S ω, ∀ t ∈ Icc g.1.1 g.1.2, ℓ ω t = ℓ ω g.1.2) ∧
        ∀ m, CountClock D S ω γ w H m (ℓ ω)) ∧
      (∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (q : Ω' → Ω) (r : Ω' → RawChain HField)
        (Λ : Ω' → ℝ≥0∞) (e : ∀ ω', Gap D S (q ω') → ℕ),
        MeasurePreserving q P' P ∧ HasLawOn P' r (thinRaw γ w) ∧
        Indep ((E.stop 0).measurableSpace.comap q) (MeasurableSpace.comap r inferInstance) P' ∧
        ∀ᵐ ω' ∂P', SitsIn Gap.before (Gap.bead γ H) (r ω') (e ω') ∧
          Initial (r ω') (Λ ω') (range (e ω')) ∧
          (∀ j, ∃ Λj : ℝ≥0, Initial (r ω') Λj (e ω' '' {g | g.1.2 ≤ S j (q ω')})) ∧
          (∀ g : Gap D S (q ω'), (ℓ (q ω') g.1.2 : ℝ) = lab (r ω') (e ω' g)) ∧
          (∑' g : Gap D S (q ω'), g.area γ H = ⊤ → range (e ω') = {n | (r ω' n).isSome})) ∧
      ((∀ᵐ ω ∂P, ∑' g : Gap D S ω, g.area γ H = ⊤) →
        ∃ C : Ω → Chain (Bead γ), HasLawOn P C (wedge γ w) ∧
          ∀ᵐ ω ∂P, IsChainOf (Gap.before (D := D) (S := S) (ω := ω)) (Gap.bead γ H) (C ω)) := by
  sorry

end MoT.Anc
