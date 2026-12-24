import MoT.SkB
import MoT.S19BRAG

/-!
# S19BRA: 19.N19.3, the half with its clock, from the blocks

The statements `SkB.n19_3_lift` and `SkB.n19_3_read`, from the other form `S19.n19_3_blocks` of the node, the law of the half `Sfc.prop19_1` and
17.N17.6. Parts: A, B the time change of a bead; C the law; D the clock in the charts; E, F one bead; G the list.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory IGBlueprint

namespace MoT.S19BRA

open MoT.Sfc MoT.SkB

/-- **19.N19.3, second part: every block has a timed lift.** -/
theorem n19_3_lift : type_of% @SkB.n19_3_lift := by
  intro Ω _ γ hγ P h ξ hC a e
  filter_upwards [ae_shp hγ hC a e, ae_good hγ hC a e] with x h1 h2
  exact ⟨h1.1, fun V p hV hp => exists_beadLift h2.1.proper h2.1.surj h2.1.facts.balls h2.1.facts hV (h2.1.single V hV) hp⟩

/-- **19.N19.3, third part: the reading of the half.** -/
theorem n19_3_read : type_of% @SkB.n19_3_read := by
  intro Ω _ γ hγ P h ξ hC a e
  filter_upwards [ae_shp hγ hC a e, ae_good hγ hC a e] with x h1 h2 r V F b hL
  exact halfRead h2.1 h2.2 hL (h1.2 r hL.isHalf)

end MoT.S19BRA
