import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S17CutData
import Mathlib

/-!
# 16.C2 on a given space: the name of the law of the pair of rays
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory IGBlueprint

namespace MoT.S16ON

/-- The law of the pair of rays of 16.C2: `canonicalPair ⟨k, W·lam k, W·lam k/2⟩ 0`, `k = γ²`. An abbreviation, so the long form may be written as well. -/
abbrev rayPair (γ W : ℝ) : Measure (Curve × Curve) := canonicalPair ⟨γ ^ 2, W * lam (γ ^ 2), W * lam (γ ^ 2) / 2⟩ 0

/-- The law of the chords in the pieces: `SLE_k(W/2-2; W/2-2)`. -/
abbrev midLaw (γ W : ℝ) : Measure Curve := adjLaw (γ ^ 2) (W / 2 - 2) (W / 2 - 2)

end MoT.S16ON
