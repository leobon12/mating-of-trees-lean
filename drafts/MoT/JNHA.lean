import MoT.Pf.S18_N4
import MoT.Pf.S18_N7t
import MoT.Pf.S19_maino

/-!
# Joins of Section 18: the common length of the walks

* `n18_4`: 18.N18.4. Open below: `Pf.S18_N4.walks_at_marks` only (18.2, the walks from the first visits of fixed points).
* `n18_4_prod`, `jointWalkLength`: the form on the product of the sample and the time. Nothing open below: `walks_at_marks` is not used.
-/

set_option autoImplicit false

open MeasureTheory

namespace MoT.JNH

/-- **18.N18.4.** -/
theorem n18_4 : type_of% @Sfc.n18_4 := @Pf.S18_N4.n18_4

/-- **18.N18.4 on the product of the sample and the time.** -/
theorem n18_4_prod : type_of% @Pf.S18_N7t.n18_4_prod := by
  intro Ω _ γ hγ P h ξ hC
  exact (Pf.S18_N4.n18_4_prod γ hγ P h ξ hC).mono fun p hp i => (hp i).1

/-- The walk at time `t` reaches `∞` and has a common length, for almost every pair of sample and time. -/
theorem jointWalkLength : type_of% @Pf.S19_main.jointWalkLength := by
  intro Ω _ γ hγ P h ξ hC i
  exact (Pf.S18_N4.n18_4_prod γ hγ P h ξ hC).mono fun p hp => ⟨(hp i).1.1.2.1, _, (hp i).1.2.1.1⟩

end MoT.JNH
