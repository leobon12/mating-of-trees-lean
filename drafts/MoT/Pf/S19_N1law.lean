import MoT.Pf.S19_N1z
import MoT.Pf.S19_maino

/-! # 19.N19.1, the law of the two halves

The statement `n19_1_law` without the premise `PairBeads`: the premise `ConeBeads` of `Pf.S19_N1.n19_1_law_of` is the
common statement `Pf.S19_main.coneBeads` (open here; Sections 18 and 19 of the other tree prove it as `JNH.coneBeads`). -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory IGBlueprint
open scoped Real ENNReal NNReal Topology

namespace MoT.Pf.S19_N1law

open MoT MoT.Sfc MoT.Anc MoT.S19

theorem n19_1_law {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    let q := fun x => rootWalls γ (h x) (quantumCurve γ (h x) (ξ x))
    HasLawOn P (fun x => (halfChain γ .left (q x), halfChain γ .right (q x)))
      ((wedge γ (2 - γ ^ 2 / 2)).prod (wedge γ (2 - γ ^ 2 / 2))) :=
  MoT.Pf.S19_N1.n19_1_law_of γ P h ξ hC (MoT.Pf.S19_N1q.rootGood γ hγ P h ξ hC)
    (MoT.Pf.S19_main.coneBeads γ hγ P h ξ hC) (MoT.Pf.S19_N1.thm154 γ hγ)

end MoT.Pf.S19_N1law
