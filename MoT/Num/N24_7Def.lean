import MoT.Sk25Def

/-!
# 24.7: the words of the statement

`paper/proof.tex`, lines 12015 to 12045 (label `l:buffer`): paths in the closed upper half-plane; the bank is the real line, and forward is to the right.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num

/-- `p v` is on the bank and an open excursion ends there. -/
def ExcursionEnd (p : ℝ → ℂ) (v : ℝ) : Prop := (p v).im = 0 ∧ ∃ v' < v, ∀ t ∈ Ioo v' v, 0 < (p t).im

/-- **The open side between the last flank and the forward bank** after the history `p [0, v] ∪ B`: the points of the open half-plane off the history whose component has
the forward bank next to `p v` in its closure. -/
def forwardSide (p : ℝ → ℂ) (B : Set ℂ) (v : ℝ) : Set ℂ :=
  {z ∈ H \ (p '' Icc 0 v ∪ B) | ∃ ε > 0, ∀ x ∈ Ioo (p v).re ((p v).re + ε), (x : ℂ) ∈ closure (connectedComponentIn (H \ (p '' Icc 0 v ∪ B)) z)}

/-- A point with rational coordinates. -/
def RatPoint (q : ℂ) : Prop := ∃ a b : ℚ, q = ⟨a, b⟩

/-- **`S` is a rational polygonal crosscut** from `P` to `Q`: a simple broken line with rational vertices, whose two last segments point to rational points and are stopped
at `P` and at `Q`. That `P` and `Q` are first hits is said by `IsCap`: the rest of `S` is off the boundary. -/
def RatCrosscut (S : Set ℂ) (P Q : ℂ) : Prop :=
  ∃ (n : ℕ) (q : ℕ → ℂ), 2 ≤ n ∧ q 0 = P ∧ q n = Q ∧ (∀ i ∈ Ioo 0 n, RatPoint (q i)) ∧
    (∃ r, RatPoint r ∧ P ∈ openSegment ℝ (q 1) r) ∧ (∃ r, RatPoint r ∧ Q ∈ openSegment ℝ (q (n - 1)) r) ∧
    S = ⋃ i ∈ Iio n, segment ℝ (q i) (q (i + 1)) ∧ ∃ c : Curve, c.Simple ∧ c.trace = pt '' S

/-- **The sector at `p v` between the last flank and the forward bank**, read in the disk of radius `r` about `p v`: the points of the half-disk off the history whose
component there has the forward bank next to `p v` in its closure. For small `r` this is a condition at the contact only. -/
def forwardSector (p : ℝ → ℂ) (v r : ℝ) : Set ℂ :=
  {z ∈ (H ∩ Metric.ball (p v) r) \ p '' Icc 0 v | ∃ ε > 0, ∀ x ∈ Ioo (p v).re ((p v).re + ε),
    (x : ℂ) ∈ closure (connectedComponentIn ((H ∩ Metric.ball (p v) r) \ p '' Icc 0 v) z)}

/-- The coordinate in which the crosscuts are rational broken lines: the half-plane itself, or a round disk before straightening. -/
def TestCoord (ψ : ℂ → ℂ) : Prop := ψ = id ∨ ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = fun z => c * ((z - Complex.I) / (z + Complex.I))

/-- **`C` is a cap at the access `p v`** with crosscut `S`: a Jordan domain whose boundary is `S`, the part `p [w, v]` of the last flank and the forward interval
`[p v, ζ]` of the bank; `S` is a rational polygonal crosscut in the coordinate `ψ`. -/
structure IsCap (ψ : ℂ → ℂ) (p : ℝ → ℂ) (v w ζ : ℝ) (S C : Set ℂ) : Prop where
  flank : w < v ∧ ∀ t ∈ Ico w v, 0 < (p t).im
  ahead : (p v).re < ζ
  jordan : JordanDisk (pt '' C)
  cross : RatCrosscut (ψ '' S) (ψ (p w)) (ψ ζ)
  inside : S \ {p w, (ζ : ℂ)} ⊆ H \ p '' Icc w v
  boundary : frontier C = S ∪ p '' Icc w v ∪ (fun x : ℝ => (x : ℂ)) '' Icc (p v).re ζ

end MoT.Num
