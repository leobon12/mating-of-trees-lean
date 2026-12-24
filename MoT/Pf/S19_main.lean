import MoT.Pf.S19_mainADef

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory IGBlueprint
open scoped Real ENNReal NNReal Topology

namespace MoT.Pf.S19_main

open MoT MoT.Sfc MoT.Anc MoT.S19

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### The halves at the time zero -/

theorem halvesZero (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    type_of% (MoT.Pf.S19_mainA.halvesZero γ hγ P h ξ hC) :=
  MoT.Pf.S19_mainA.halvesZero γ hγ P h ξ hC

end MoT.Pf.S19_main
