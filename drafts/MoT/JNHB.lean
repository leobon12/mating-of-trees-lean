import MoT.Pf.S19_N19_3
import MoT.Pf.S17_N17_3
import MoT.Sec19N3

/-!
# Join of 19.N19.3

The hypotheses of `Pf.S19_N19_3.n19_3_blocks` are filled by 19.N19.2 (`fillings`), 17.N17.3 (`quantum_clock`, `n17_3_area`) and Theorem 17.1.
-/

set_option autoImplicit false

namespace MoT.JNH

/-- **19.N19.3, the blocks of the two halves at a time.** -/
theorem n19_3_blocks : type_of% @S19.n19_3_blocks := by
  intro Ω _ γ hγ P h ξ hC t
  exact Pf.S19_N19_3.n19_3_blocks γ hγ P h ξ hC t (Pf.S19_N19_2.fillings γ hγ) (Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC)
    (Pf.S17_N17_3.n17_3_area γ hγ P h ξ hC) (Sfc.thm17_1 γ hγ P h ξ hC t)

end MoT.JNH
