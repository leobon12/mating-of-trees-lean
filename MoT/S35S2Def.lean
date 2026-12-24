import MoT.LevGoodDef

/-!
# Piece 35.S2, words: one side on one sample, without surfaces

`x` is the path of the forest of the chord, `y` the process of the disconnections, `(lo i, hi i)` for `i ∈ J` the glued intervals of the exterior
beads, `d i` their real banks. `Reads x y J lo hi d` lists what the proof of (slidetime) uses.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S2

open MoT.Lev

/-- The part of the undershoot of the fall `r` which is above the time `t`: `(inf_{[t,r)} y - y_r)⁺`; `Zip.realLen` on `ℝ≥0`. -/
def gapLen (y : ℝ≥0 → ℝ) (r t : ℝ≥0) : ℝ := max (sInf (y '' Ico t r) - y r) 0

/-- `y` reads the forest `x` by disconnection, with the exterior beads `J`. -/
structure Reads (x y : ℝ≥0 → ℝ) (J : Set ℕ) (lo hi d : ℕ → ℝ) : Prop where
  good : IsGoodPath x
  cadlag : IsCadlag y
  lo_nonneg : ∀ i ∈ J, 0 ≤ lo i
  lo_lt : ∀ i ∈ J, lo i < hi i
  d_pos : ∀ i ∈ J, 0 < d i
  disj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i
  /-- the intervals are dense -/
  dense : ∀ a b : ℝ, 0 ≤ a → a < b → ∃ i ∈ J, a < hi i ∧ lo i < b
  circle_jump : ∀ v ∈ jumps x, jump y (circleTime x v 0) = -jump x v
  bead_jump : ∀ i ∈ J, jump y (lineTime x (hi i)) = -(d i + (hi i - lo i))
  only : ∀ u, jump y u < 0 → (∃ v ∈ jumps x, u = circleTime x v 0) ∨ ∃ i ∈ J, u = lineTime x (hi i)
  circle_inj : ∀ v ∈ jumps x, ∀ w ∈ jumps x, circleTime x v 0 = circleTime x w 0 → v = w
  bead_inj : ∀ i ∈ J, ∀ j ∈ J, lineTime x (hi i) = lineTime x (hi j) → i = j
  apart : ∀ v ∈ jumps x, ∀ i ∈ J, circleTime x v 0 ≠ lineTime x (hi i)
  bead_min : ∀ i ∈ J, ∀ w < lineTime x (hi i), y (lineTime x (hi i)) + d i ≤ y w
  removed : ∀ u, HasSum ({i | i ∈ J ∧ lineTime x (hi i) ≤ u}.indicator d) (-infOn y 0 u)
  circle_pass : ∀ v ∈ jumps x, ∀ᵐ z ∂volume.restrict (Ioo 0 (jump x v)),
    circleTime x v (jump x v - z) = sSup {w | w < circleTime x v 0 ∧ y w < y (circleTime x v 0) + z}
  bead_pass : ∀ i ∈ J, ∀ᵐ z ∂volume.restrict (Ioo (d i) (d i + (hi i - lo i))),
    lineTime x (lo i + (z - d i)) = sSup {w | w < lineTime x (hi i) ∧ y w < y (lineTime x (hi i)) + z}
  /-- formula (sumd) -/
  sumd : ∀ s T : ℝ≥0, s ≤ T → HasSum (fun r : {r : ℝ≥0 // s < r ∧ r ≤ T ∧ jump y r < 0} => gapLen y r s) (y s - infOn y s T)
  /-- before each fall the path goes below its last value -/
  osc : ∀ r, jump y r < 0 → ∀ t < r, ∃ w, t < w ∧ w < r ∧ y w < Function.leftLim y r

/-- The part of the circle `v` which is still to be swept is `height`; this is the part which has been swept: `l - H`, zero if the circle is not
in progress. -/
def swept (x : ℝ≥0 → ℝ) (v t : ℝ≥0) : ℝ := if 0 < height x v t then jump x v - height x v t else 0

/-- The part of the glued bank of the bead `i` which has been passed at the time `t`, zero after the disconnection. -/
def passed (x : ℝ≥0 → ℝ) (lo hi : ℕ → ℝ) (i : ℕ) (t : ℝ≥0) : ℝ := if t < lineTime x (hi i) then max (lineCoord x t - lo i) 0 else 0

end MoT.S35S2
