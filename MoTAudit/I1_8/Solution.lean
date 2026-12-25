import MoT.ItemsA

/-! Proof of the statement of `Challenge.lean` from the library. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical
open MoT

theorem MoTAudit.item_1_8 (r : Setoid Top.S2) (hclosed : IsClosed {p : Top.S2 × Top.S2 | r p.1 p.2}) (hconn : ∀ a, IsConnected {b | r a b})
    (hproper : ∀ a, {b | r a b} ≠ univ) : Top.IsTopSphere (Quotient r) ↔ ∀ a, IsConnected {b | r a b}ᶜ :=
  MoT.Items.item_1_8 r hclosed hconn hproper
