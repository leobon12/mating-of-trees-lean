import MoT.SfcSides
import MoT.Pf.S19_N19_8foa
import MoT.Pf.S19_N19_8foc

/-!
# 19.N19.8 (F): a fixed boundary point is visited once

`n19_8_once` is used by `S19_N19_8f`.

For `K > 4` the space-filling chord `plainFill K` in `(ℍ; 0, ∞)` visits a fixed real point `x ≠ 0` exactly once, almost
surely. This is a statement on the law alone. It does not say that all boundary points are visited once: for `4 < K < 8`
some points of the line are visited twice.

At `8 ≤ K` the chord is the path of the field and node 15.3 applies (`S19_N19_8foa`). Below `8`, a point visited twice lies
on the branch to another boundary point (`S19_N19_8fob`), which a fixed point avoids, except for countably many
exceptions that dilations rule out (`S19_N19_8foc`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory IGBlueprint

namespace MoT.Pf.S19_N19_8fo

/-- **The space-filling chord visits a fixed boundary point once.** -/
theorem n19_8_once (K : ℝ) (hK : 4 < K) (x : ℝ) (hx : x ≠ 0) :
    ∀ᵐ g ∂Word.bare.field K, ∃! t, t ∈ (plainFill K g).times (realPt x) := by
  have h : ∀ᵐ g ∂Word.bare.field K, (plainFill K g).visits (realPt x) = 1 := by
    rcases lt_or_ge K 8 with h8 | h8
    exacts [once_narrow K hK h8 x hx, once_wide K h8 x hx]
  refine h.mono fun g hg => ?_
  obtain ⟨t, ht⟩ := Set.encard_eq_one.1 hg
  exact ⟨t, by rw [ht]; rfl, fun s hs => by rw [ht] at hs; exact hs⟩

end MoT.Pf.S19_N19_8fo
