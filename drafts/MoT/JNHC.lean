import MoT.Pf.S20_N1
import MoT.Pf.S20_N5
import MoT.Pf.S20_N6
import MoT.Pf.S17_N17_3
import MoT.Sec20N4
import MoT.Sec20N5

/-!
# Joins of Section 20: the coded tree and Theorem 20.1

`n20_5` from the quantum clock, Lemma 18.1, Theorem 19.3, 20.N20.1 and 20.N20.4; `thm20_1` from `n20_5`, Lemma 18.1 and the quantum clock.
-/

set_option autoImplicit false

namespace MoT.JNH

open MoT.Sfc

/-- **20.N20.5.** -/
theorem n20_5 : type_of% @Sfc.n20_5 := by
  intro Ω _ γ hγ P h ξ hC z hz
  obtain ⟨σ, r, hσ, -, H⟩ := thm19_3 γ hγ
  exact Pf.S20_N5.n20_5_of γ P h ξ z hz (Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC) (lemma18_1 γ hγ P h ξ hC z (fun _ => 0) 0).1
    ⟨σ, r, hσ, (H P h ξ hC).1⟩ (H P h ξ hC).2.1 (Pf.S20_N1.n20_1 γ hγ P h ξ hC z (fun _ => 0) 0) (n20_4 γ hγ P h ξ hC z hz)

/-- **Theorem 20.1.** -/
theorem thm20_1 : type_of% @Sfc.thm20_1 :=
  Pf.S20_N6.thm20_1_of (fun γ hγ P h ξ hC z hz => Sfc.n20_5 γ hγ P h ξ hC z hz) @lemma18_1 @Pf.S17_N17_3.quantum_clock

end MoT.JNH
