import MoT.SfcCone

/-!
# Words of 21.F1: cells of a finite partition of time and regular points of the cuts

Text: paper, proof of the theorem on the time fibres, "Incidence for a finite partition"; `docs/reading/sections-21-22.md`,
node F1. The cuts are finitely many typical times, those of `lemma18_1`: visits of prescribed points, deterministic
quantum times, and Lebesgue almost every finite tuple of further times.

Words of node `21.def.cell`: `cellTimes`, `cell`, `allCuts`, `IsRegularPoint`. A point is regular if it lies on a cut, is
not the point of a cut time, and all passages through it of the walks from the cut times are one vertex of one colour,
after the merger of any two of these walks. `CellFacts.two` says more than "exactly two cells meet along an arc": in a
small disk the union of the cuts is a straight line in a suitable chart, the two closed sides are the traces of two
cells, and no other cell meets the disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Sfc

/-- The times of the cell `j` of the cut times `t 0 < ⋯ < t (m - 1)`: the intervals `(-∞, t 0]`, `[t 0, t 1]`, …,
`[t (m - 1), ∞)`. For `m = 0` the one cell has all times. -/
def cellTimes {m : ℕ} (t : Fin m → ℝ) (j : Fin (m + 1)) : Set ℝ :=
  {s | ∀ i : Fin m, (i.castSucc < j → t i ≤ s) ∧ (j ≤ i.castSucc → s ≤ t i)}

/-- The cell `j`: the set filled during its times. -/
def cell (c : Contour) {m : ℕ} (t : Fin m → ℝ) (j : Fin (m + 1)) : Set ℂ := c.η '' cellTimes t j

/-- The union of the cuts at the cut times. -/
def allCuts (c : Contour) {m : ℕ} (t : Fin m → ℝ) : Set ℂ := ⋃ i, cut c (t i)

/-- A regular point of the cuts. -/
structure IsRegularPoint (k : ℝ) (c : Contour) {m : ℕ} (t : Fin m → ℝ) (p : ℂ) : Prop where
  on_cut : p ∈ allCuts c t
  ne_cut_point : ∀ j, p ≠ c.η (t j)
  one_vertex : ∃ i : Side,
    (∀ j, pt p ∉ (walk k c (t j) i.opp).trace) ∧
    (∀ j, ((walk k c (t j) i).times (pt p)).Subsingleton) ∧
    ∀ j l, j ≠ l → ∀ a ∈ (walk k c (t j) i).times (pt p), ∀ b ∈ (walk k c (t l) i).times (pt p),
      (a, b) ∈ (walk k c (t j) i).tailPairs (walk k c (t l) i) ∧
        ((walk k c (t j) i).merger (walk k c (t l) i)).1 < a

/-- The conclusions of 21.F1 for one curve and one finite set of cut times. -/
structure CellFacts (k : ℝ) (c : Contour) {m : ℕ} (t : Fin m → ℝ) : Prop where
  /-- (a) -/
  closed : ∀ j, IsClosed (cell c t j)
  regular : ∀ j, cell c t j = closure (interior (cell c t j))
  cover : ⋃ j, cell c t j = univ
  disjoint : Pairwise fun j l => Disjoint (interior (cell c t j)) (interior (cell c t l))
  /-- (b) a point off all cuts is inside one cell and in no other -/
  off : ∀ p ∉ allCuts c t, ∃ j, p ∈ interior (cell c t j) ∧ ∀ l, p ∈ cell c t l → l = j
  /-- (c) a point of a cut is in a cell before and in a cell after it -/
  on : ∀ i : Fin m, ∀ p ∈ cut c (t i),
    (∃ j, j ≤ i.castSucc ∧ p ∈ cell c t j) ∧ ∃ j, i.castSucc < j ∧ p ∈ cell c t j
  /-- (d) exactly two cells at a regular point, on the two sides of one arc -/
  two : ∀ p, IsRegularPoint k c t p → ∀ W ∈ 𝓝 p, ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧
    ∃ φ : U ≃ₜ ℂ, ∃ j l : Fin (m + 1), j ≠ l ∧
      φ '' (Subtype.val ⁻¹' allCuts c t) = {z : ℂ | z.im = 0} ∧
      Subtype.val ⁻¹' cell c t j = φ ⁻¹' {z : ℂ | 0 ≤ z.im} ∧
      Subtype.val ⁻¹' cell c t l = φ ⁻¹' {z : ℂ | z.im ≤ 0} ∧
      ∀ n, n ≠ j → n ≠ l → Disjoint (cell c t n) U

end MoT.Sfc
