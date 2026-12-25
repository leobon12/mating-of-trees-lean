import MoT.Num.N23_Root

/-! Proof of the statement of `Challenge.lean` from the library (`n23_5_root` of `MoT/Num/N23_Root.lean`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23

theorem _root_.MoTAudit.item_23_5_whole_field (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (g : Ω → PlaneField) (A : Ω → Curve) (φ : Ω → ℂ → ℝ),
      HasLawOn P g planeGFF → HasLawOn P A (adjLaw (γ ^ 2) 0 0) → IndepFun g A P → (∀ x, Continuous (φ x)) →
      ∀ᵐ x ∂P, ∀ m : Measure ℝ, IsContentMeasure (dim γ) (A x) m →
        ∃ (M : Measure ℂ) (ν : Measure ℝ),
          QuantumZipper.IsVagueLimitOn IGBlueprint.H
            (chaosSeq γ (g x + regular ⊤ (φ x)) (m.map (point (A x)))) M ∧
          Sfc.IsCommonLength γ (g x + regular ⊤ (φ x)) (A x) ν ∧
          M = (c : ℝ≥0∞) • (ν.restrict (Ioo 0 1)).map (point (A x)) :=
  n23_5_root γ hγ

end MoT.N23
