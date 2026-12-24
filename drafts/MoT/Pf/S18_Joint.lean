import MoT.Pf.S18_N4
import MoT.Pf.S18_N7m

/-!
# 18.1: the walks have a common length, jointly in the sample and the time

`jointWalkLength`: for almost every pair of sample and time the walk of either colour at that time reaches `∞` and has a
common quantum length. It is read off the product form of 18.N18.4 (`n18_4_prod`), which comes from the re-rooting.
With the statement at each fixed time this is the premise `WalkCommonLength` of 18.N18.7m.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set IGBlueprint MoT MoT.Sfc

namespace MoT.Pf.S18_Joint

open MoT.Pf.S18_N4 MoT.Pf.S18_N7m

variable {Ω : Type} [MeasurableSpace Ω]

theorem hasWalkLength_of {γ : ℝ} {h : PlaneField} {c : Contour} {t : ℝ} {i : Side} (hw : WalkLength γ h c t i) :
    HasWalkLength γ h c t i :=
  ⟨hw.1.2.1, _, hw.2.1.1⟩

/-- The walk at time `t` has a common length for almost every pair of sample and time. -/
theorem jointWalkLength (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (i : Side) :
    ∀ᵐ p ∂P.prod (volume : Measure ℝ),
      HasWalkLength γ (h p.1) (quantumCurve γ (h p.1) (ξ p.1)) p.2 i :=
  (n18_4_prod γ hγ P h ξ hC).mono fun _ hp => hasWalkLength_of (hp i).1

/-- The premise of 18.N18.7m. -/
theorem walkCommonLength (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) : WalkCommonLength γ P h ξ :=
  ⟨fun t i => ((atTime_all γ hγ P h ξ hC).1 t).mono fun _ hx => hasWalkLength_of (hx i).1,
    jointWalkLength γ hγ P h ξ hC⟩

end MoT.Pf.S18_Joint
