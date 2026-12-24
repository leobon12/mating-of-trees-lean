import MoT.S34J1I

/-!
# 34.J1 (the clock and the open disks after a cut) and 35.S3b (the times of visit)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S34J1

/-- **34.J1.** -/
theorem cut_clock : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} (hγ : Zip.Range γ) (H : Zip.Setting γ P h c),
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0, let x := (h ω, c ω)
      let x' := Zip.cutNat γ x u
      let g := (Zip.capOf x.2).unzip (Zip.qnt γ x u)
      ((∀ t, Zip.natClock γ x (Zip.qnt γ x u + t) = u + Zip.natClock γ x' t) ∧ ∀ v, Zip.cutNat γ x' v = Zip.cutNat γ x (u + v)) ∧
      (∀ U', IsComp (IGBlueprint.H \ range (Zip.capOf x'.2).η) U' → IsComp (IGBlueprint.H \ range (Zip.capOf x.2).η) (g '' U') ∧
        Zip.closeNat γ x (g '' U') = u + Zip.closeNat γ x' U') ∧
      ∀ U, IsComp (IGBlueprint.H \ range (Zip.capOf x.2).η) U → u < Zip.closeNat γ x U →
        ∃ U', IsComp (IGBlueprint.H \ range (Zip.capOf x'.2).η) U' ∧ g '' U' = U := @cut_clock'

end MoT.S34J1
