import MoT.LevCone
import MoT.LevTree

/-!
# Obligations about the words of task LEV which are not numbered statements of the text (task LEV)

Existence of the objects, and the bridge between the two descriptions of a stable process.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- A Poisson process with a given σ-finite intensity exists (as a random measure). -/
theorem exists_poisson {S : Type*} [MeasurableSpace S] (M : Measure S) [SigmaFinite M] :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P : Measure Ω') (N : Ω' → Measure S), IsProbabilityMeasure P ∧ Measurable N ∧
      IsPoisson N M P := by
  sorry

/-- The spectrally positive strictly stable process exists for `1 < p < 2`. -/
theorem exists_posStable {p c : ℝ} (hp : 1 < p ∧ p < 2) (hc : 0 < c) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P : Measure Ω') (X : ℝ≥0 → Ω' → ℝ), IsProbabilityMeasure P ∧ IsPosStable p c X P := by
  sorry

/-- The paper's words (scaling, jumps of one sign, not zero) and the text's (Laplace exponent) are the same for `1 < p < 2`. -/
theorem isAsymStable_iff {p : ℝ} (hp : 1 < p ∧ p < 2) {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] :
    IsAsymStable p X P ↔ ∃ c : ℝ, 0 < c ∧ IsPosStable p c X P := by
  sorry

/-- The path law of a Lévy process is determined by its one-dimensional laws. -/
theorem IsLevy.identDistrib {Ω' E : Type*} [MeasurableSpace Ω'] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → E} {X' : ℝ≥0 → Ω' → E} (h : IsLevy X P) (h' : IsLevy X' P') (hl : ∀ t, IdentDistrib (X t) (X' t) P P') :
    IdentDistrib (path X) (path X') P P' := by
  sorry

/-- The jumps of the stable process as a Poisson process of times and sizes, intensity `dt c c_p z^{-1-p} dz`. -/
theorem jumps_isPoisson {p c : ℝ} (hp : 1 < p ∧ p < 2) (hc : 0 < c) {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsPosStable p c X P) :
    IsPoisson (fun ω => markMeasure {t | jump (path X ω) t ≠ 0} (jump (path X ω)))
      (leb.prod ((volume.restrict (Ioi (0 : ℝ))).withDensity fun z => ENNReal.ofReal (c * cStable p * z ^ (-1 - p)))) P := by
  sorry

end MoT.Lev
