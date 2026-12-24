import MoT.Sk26tDef

/-!
# 26.Tr13: a word

`Fits`: the timed disk `q` of the gap `(a,b)` of the path `z` with the jumping colour `j` fits the excursion: links are equalities, the boundary has the length of the
jump, and suffix minima are at the boundary points of their level.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S26TR13

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sk26t

structure Fits (γ : ℝ) (z : ℝ≥0 → ℝ × ℝ) (j : Side) (a b : ℝ≥0) (q : TDisk) : Prop where
  links : ∀ (i : Side) (s t : ℝ≥0), a < s → s ≤ t → t < b → coord i (z s) = coord i (z t) →
    (∀ w ∈ Icc s t, coord i (z s) ≤ coord i (z w)) → q.2 (s - a) = q.2 (t - a)
  len : For.rootLen γ q.1 univ = ENNReal.ofReal (coord j (z b) - coord j (z a))
  pos : ∀ u v, IsStop (gapExc z a b) j u v → q.2 u = sidePt γ q.1 j (coord j (z b) - coord j (z a)) v

end MoT.S26TR13
