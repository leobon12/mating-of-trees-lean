import IGBlueprint.S48Reverse
import IGBlueprint.S51Boundary
import IGBlueprint.S60Lap
import MoT.Sk26Exp

/-!
# Section 26, transfer: words of the second half (owner: Sk26t)

Text `39-transfer.tex` 255 to 574. The words
for the timed disk, the jump gaps and the sample are in `Sk26Def` (`IsTimedDisk`, `IsJumpGap`, `Sample`). New here:

* `corr γ`: the correlation `-cos(π γ²/4)`;
* `gapSize`: the size `l` of the jump at a label, for both colours;
* `Decodes`: `Ψ` reads the timed disk of each gap from its mark `(e, ζ)`;
* `selGap`, `tagCurve`: the selected gap of a point of the coupling, the curve of the tagged bead in the time of `e_n`;
* `IsStop`: `u` is a strictly interior time with `e^j(u) = h = min_{[u,ζ]} e^j`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk26t

open MoT.Sfc MoT.Lev MoT.Sk26
open MoT.S02C9 (Mk)

/-- The correlation of the two lengths, `ρ = -cos(π γ²/4)`; it lies in `(0,1)` for `2 < γ² < 4`, and `expo (corr γ) = 4/γ²`. -/
abbrev corr (γ : ℝ) : ℝ := -Real.cos (π * γ ^ 2 / 4)

/-- The size `l` of the jump at the label `v`: the jump is `(l,0)` or `(0,l)`, so `l` is the sum of its coordinates. -/
def gapSize (ℓ : ℝ≥0 → ℝ≥0) (z : ℝ≥0 → ℝ × ℝ) (v : ℝ≥0) : ℝ := (sampledJump ℓ z v).1 + (sampledJump ℓ z v).2

/-- `u` is strictly inside the lifetime of the mark `e`, and `e^j(u) = h = min_{[u,ζ]} e^j`: a suffix minimum at the level `h`. -/
def IsStop (e : Mk) (j : Side) (u : ℝ≥0) (h : ℝ) : Prop :=
  0 < u ∧ u < e.2 ∧ coord j (e.1 u) = h ∧ ∀ w ∈ Icc u e.2, h ≤ coord j (e.1 w)

variable {Ω : Type} [MeasurableSpace Ω]

/-- **A decoder**: a Borel map which gives, almost surely for all gaps of either colour, the timed disk of the gap as a function of its mark
`(e, ζ)`. It exists by 26.Tr7 (`S26TR7.n26_Tr7`). -/
structure Decodes (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (Ψ : Mk → TDisk) : Prop where
  meas : Measurable Ψ
  reads : ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    let z := futPath γ (h x) η
    ∀ a b, IsGap (ancFree z) a b → IsTimedDisk γ (h x) η a b (Ψ (gapExc z a b))

/-! ## The coupling: the selected component and the tagged beads -/

/-- A path on `[0,∞)` read on the whole line. -/
def onLine (e : ℝ≥0 → ℝ × ℝ) (u : ℝ) : ℝ × ℝ := e u.toNNReal

/-- `q` is the timed disk of the selected gap of the point `w` of the coupling. -/
def IsSelDisk (γ : ℝ) (h : Ω → PlaneField) (η : Ω → Contour) (ℓ : ℝ≥0 → Ω → ℝ≥0) (w : Joint Ω) (q : TDisk) : Prop :=
  IsTimedDisk γ (h w.1.1) (η w.1.1) (invL (path ℓ w.1.1) w.1.2) (invR (path ℓ w.1.1) w.1.2) q

/-- The curve of the tagged bead with the timed disk `q'`, in the time of `e_n`: constant before `σ_n` and after `τ_n`. -/
def tagCurve (m : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (R : ℝ≥0) (q : Exper Ω) (q' : TDisk) : ℝ → ℂ := q'.late (expStart m Z R q)

end MoT.Sk26t
