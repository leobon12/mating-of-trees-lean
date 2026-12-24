import MoT.SfcCurve

/-!
# Lemma 25.1, the flats in the plane: words

Text `38-flats.tex`, Lemma 25.1 (`l:criticalchord`): "These intervals are exactly the interiors of the nondegenerate maximal intervals of constancy
of `U_t` = component at zero of `ℂ \ F_t`, `F_t = η([t,∞))`, `t > 0`. Here the intervals are viewed in the original area time."
-/

set_option autoImplicit false
noncomputable section

open Set IGBlueprint

namespace MoT.S25LK

/-- **`J` is a nondegenerate maximal interval of constancy of `f` on the set of times `S`**: an interval in `S` with at least two points, on
which `f` has one value only, and which is in no larger interval of this kind. Nothing is said on whether `J` contains its ends. -/
structure IsFlat {α : Type*} (f : ℝ → α) (S J : Set ℝ) : Prop where
  sub : J ⊆ S
  interval : J.OrdConnected
  nondeg : J.Nontrivial
  const : ∀ s ∈ J, ∀ t ∈ J, f s = f t
  maximal : ∀ J' ⊆ S, J'.OrdConnected → (∀ s ∈ J', ∀ t ∈ J', f s = f t) → J ⊆ J' → J' = J

/-- **`U_t` of the text**, seen from the time `a`: the component of `ℂ \ η([a + t, ∞))` which contains the point `η(a)`. For the curve of the
text and `a = 0` this is the component at zero of `ℂ \ η([t, ∞))`. -/
def rootComp (c : Contour) (a t : ℝ) : Set ℂ := connectedComponentIn (Sfc.future c (a + t))ᶜ (c.η a)

end MoT.S25LK
