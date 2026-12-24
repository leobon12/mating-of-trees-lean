import MoT.S27F6G

/-!
# Piece 27.O1b, the words: the order and the clock of the disks of a record, the forest which they give

A record on the bare line has two forests; its disks are named by side and contour time. `Bf s` is the order in which a forest of side `s` with the same
surface meets the disks; it is read from the position on the line and from the places on the boundaries of the disks, counterclockwise from the root.
`tau` is the time by the clock (forestclock) in this order.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27OB

open MoT.Lev MoT.For

/-- The name of a disk: side and contour time. -/
abbrev Dsk : Type := Side × ℝ≥0

/-- The names of the disks of two paths. -/
def Jm (x : Side → ℝ≥0 → ℝ) : Set Dsk := {q | q.2 ∈ jumps (x q.1)}

/-- The size of a disk. -/
def siz (x : Side → ℝ≥0 → ℝ) (q : Dsk) : ℝ := jump (x q.1) q.2

/-- The position of a disk on the line. -/
def bas (x : Side → ℝ≥0 → ℝ) (q : Dsk) : ℝ := lineCoord (x q.1) q.2

/-- The place of `q` on the boundary of the disk `a`: length from the root, counterclockwise. -/
def plc (x : Side → ℝ≥0 → ℝ) (a q : Dsk) : ℝ := a.1.select (siz x a - height (x a.1) a.2 q.2) (height (x a.1) a.2 q.2)

/-- `q` sits on the disk `a` or behind it, not at its root. -/
def Nr (x : Side → ℝ≥0 → ℝ) (a q : Dsk) : Prop := q.1 = a.1 ∧ height (x a.1) a.2 q.2 ∈ Ioo 0 (siz x a)

/-- A forest of side `s` meets `q` before `q'`. -/
def Bf (s : Side) (x : Side → ℝ≥0 → ℝ) (q q' : Dsk) : Prop :=
  bas x q < bas x q' ∨ ¬ bas x q' < bas x q ∧
    (Nr x q q' ∨ ∃ a ∈ Jm x, Nr x a q ∧ Nr x a q' ∧ s.select (plc x a q < plc x a q') (plc x a q' < plc x a q))

/-- The normalized number of the disks up to `q` with size above `2^{-n}`. -/
def cnt (p : ℝ) (s : Side) (x : Side → ℝ≥0 → ℝ) (q : Dsk) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (p / cStable p * ((1 / 2 : ℝ) ^ n) ^ p) * ∑' q' : Jm x, if (Bf s x q' q ∨ (q' : Dsk) = q) ∧ (1 / 2 : ℝ) ^ n < siz x q' then 1 else 0

/-- The time of a disk by the clock. -/
def tau (p : ℝ) (s : Side) (x : Side → ℝ≥0 → ℝ) (q : Dsk) : ℝ≥0 := (limsup (cnt p s x q) atTop).toNNReal

/-- The list of the times and sizes of the disks. -/
def tsl (p : ℝ) (s : Side) (x : Side → ℝ≥0 → ℝ) : Measure (ℝ≥0 × ℝ) := Measure.sum fun q : Jm x => Measure.dirac (tau p s x q, siz x q)

variable {γ : ℝ}

/-- The two paths. -/
def pa (F : (s : Side) → Forest γ s) (s : Side) : ℝ≥0 → ℝ := (F s).path

/-- The disk with time `u`. -/
def rdD (p : ℝ) (s : Side) (F : (s : Side) → Forest γ s) (u : ℝ≥0) : RDisk γ :=
  if H : ∃ d, ∃ q ∈ Jm (pa F), tau p s (pa F) q = u ∧ (F q.1).disk q.2 = d then H.choose else default

/-- The two forests; a missing one is the line alone. -/
def fo (A : Forests γ) (s : Side) : Forest γ s := (A s).getD default

/-- **Well-formed records**: the forests which are present have a good path and disks whose boundary length has no atoms, full support, and the size of
the jump as mass; the labels of the beads of the background are distinct. Every record of the text is one, almost surely. -/
def WF (R : Rec γ) : Prop := (∀ s G, R.2 s = some G → S27F6.Reg G) ∧
  ∀ r : RawChain HField, plainBeads γ r = R.1 → ∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j

end MoT.S27OB
