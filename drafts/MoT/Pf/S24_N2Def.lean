import MoT.LevRecord

/-!
# Words for 24.N2: the occupation measures of the simultaneous running minima
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal

namespace MoT.Sec24N2

/-- The times at which both heights of `z` above its running minima are below `δ`. -/
def nearMin (z : ℝ≥0 → ℝ × ℝ) (δ : ℝ) : Set ℝ≥0 := {s | ∀ r ≤ s, (z s).1 - (z r).1 < δ ∧ (z s).2 - (z r).2 < δ}

/-- `C^δ[0,t] = δ^{-p} Leb{s ≤ t : both heights are below δ}`. -/
def occ (p : ℝ) (z : ℝ≥0 → ℝ × ℝ) (δ : ℝ) (t : ℝ≥0) : ℝ := δ ^ (-p) * leb.real (nearMin z δ ∩ Iic t)

end MoT.Sec24N2
