import MoT.Pf.S18_N4
import MoT.Pf.S18_N7m
import MoT.Sec18N4

/-!
# Joins of Section 18: the common length of the walks

* `JNH.n18_4`: 18.N18.4. Open below: `Pf.S18_N4.walks_at_marks` only (18.2, the walks from the first visits of fixed points).
* `n18_4_prod`, `jointWalkLength`: the form on the product of the sample and the time.
-/

set_option autoImplicit false

open MeasureTheory

namespace MoT.JNH

open scoped ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
/-- **18.N18.4.** -/
theorem n18_4 : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Set.Ioo 0 2) (P : Measure Ω) (h : Ω → IGBlueprint.PlaneField)
    (ξ : Ω → IGBlueprint.Contour) (hC : MoT.Sfc.Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ),
    let η := fun x => MoT.Sfc.quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, (∀ t ∈ MoT.Sfc.markTimes (η x) z ∪ Set.range T, ∀ i, MoT.Sfc.WalkLength γ (h x) (η x) t i) ∧
      ∀ᵐ t : ℝ, ∀ i, MoT.Sfc.WalkLength γ (h x) (η x) t i := @Pf.S18_N4.n18_4

open scoped ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
/-- **18.N18.4 on the product of the sample and the time.** -/
theorem n18_4_prod : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Set.Ioo 0 2) (P : Measure Ω) (h : Ω → IGBlueprint.PlaneField)
    (ξ : Ω → IGBlueprint.Contour) (hC : MoT.Sfc.Coupled γ P h ξ),
    let η := fun x => MoT.Sfc.quantumCurve γ (h x) (ξ x)
    ∀ᵐ p ∂P.prod (volume : Measure ℝ), ∀ i, MoT.Sfc.WalkLength γ (h p.1) (η p.1) p.2 i := by
  intro Ω _ γ hγ P h ξ hC
  exact (Pf.S18_N4.n18_4_prod γ hγ P h ξ hC).mono fun p hp i => (hp i).1

open scoped Set Filter ProbabilityTheory Real ENNReal NNReal Topology in
/-- The walk at time `t` reaches `∞` and has a common length, for almost every pair of sample and time. -/
theorem jointWalkLength : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Set.Ioo 0 2) (P : Measure Ω) (h : Ω → IGBlueprint.PlaneField) (ξ : Ω → IGBlueprint.Contour)
    (hC : MoT.Sfc.Coupled γ P h ξ) (i : IGBlueprint.Side),
    ∀ᵐ p ∂P.prod (volume : Measure ℝ),
      MoT.Pf.S18_N7m.HasWalkLength γ (h p.1) (MoT.Sfc.quantumCurve γ (h p.1) (ξ p.1)) p.2 i := by
  intro Ω _ γ hγ P h ξ hC i
  exact (Pf.S18_N4.n18_4_prod γ hγ P h ξ hC).mono fun p hp => ⟨(hp i).1.1.2.1, _, (hp i).1.2.1.1⟩

end MoT.JNH
