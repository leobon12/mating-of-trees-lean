/-
Theorem 23.3 in the words of `MoT/SfcInverse.lean`: `thm23_3_of` with 23.T9 put in.
-/
import MoT.Pf.S23_main
import MoT.Pf.S23_T9

open MeasureTheory ProbabilityTheory Set
open IGBlueprint

namespace MoT.Pf.S23_3

open MoT.Sfc

/-- **Theorem 23.3.** -/
theorem thm23_3 : type_of% @MoT.Sfc.thm23_3 := fun γ hγ P h ξ hC =>
  MoT.Pf.S23_main.thm23_3_of (fun γ hγ => MoT.Pf.S23_T9.t23_9 γ hγ) (fun γ hγ => MoT.Pf.S23_T9.t23_9_cap γ hγ)
    γ hγ P h ξ hC

end MoT.Pf.S23_3
