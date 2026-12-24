import MoT.Pf.S24_N14
import MoT.Sec24N8

/-!
# 24.N14: the positivity facts for rooted fields, from 24.N8

The hypothesis `H_good` is part (c) of 24.N8 for the rooted field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical BoundedContinuousFunction

namespace MoT.Pf.S24_N14

/-- `H_good` from 24.N8, (c). -/
theorem H_good_of (h8 : type_of% @MoT.Sec24N8.n8_rootedField) : H_good :=
  fun γ hγ a ha v hv u => h8 γ hγ a ha v hv u

end MoT.Pf.S24_N14
