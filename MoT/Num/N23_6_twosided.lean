import MoT.Num.N23_6_back
import MoT.Num.N23_6_con

/-! # 23.6, the rays: the two-sided contacts from the covering

The forward contacts carry no content (`Rays.ae_contactsForwardNull`), and with the covering by chords this gives the
two-sided contacts (`n23_6_contacts_of_fwd`). The conclusion is the premise `hcon` of `ray_ident`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

open MoT.N23 MoT.N23.Rays

/-- **The two-sided contacts of the frontier rays**, from the covering alone. -/
theorem n23_6_contacts_of_cover (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (hchart : type_of% @content_change_of_chart)
    (hcov : ∀ S : Set Curve, (∀ᵐ C ∂adjLaw (γ ^ 2) 0 0, C ∈ S) →
      ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, Covered S (Sfc.walk (γ ^ 2) c t i)) :
    ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ContactsNull (dim γ) (Sfc.walk (γ ^ 2) c t i) :=
  n23_6_contacts_of_fwd γ hγ m hm hchart hcov fun t => ae_contactsForwardNull γ hγ t

end MoT.N23.Piece
