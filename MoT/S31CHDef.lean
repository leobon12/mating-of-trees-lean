import MoT.Sk27Def
import MoT.S22C1B

/-!
# 31.B1c, words of the proof: a bead in absolute time

`outBead p`: the block with its outward critical chord, an entry of `Sk27.halfChain`. `AbsBead`: a bead of a future half with its inward chart and
its timed curve, in the time of the curve and not in the time from the cut; it does not name the cut. `block`, `emb`, `mark`: the choices of 31.B1c,
functions of the traversal interval `[A, B]`. `HalfAt`: a list of the future half at `a` with the timed curves of its beads.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31CH

open MoT.For MoT.Sfc

/-- The block with the critical chord, directed outwards, instead of the filling: an entry of `Sk27.halfChain`. -/
def outBead (p : Dec hWin 1) : Dec hWin 1 := (p.1, fun _ => ((Sk25.inChord p).map exchange).rev)

/-- **A bead in absolute time.** `D` is a component of the open future half at some time before `A`, `[A, B]` its closed traversal interval, `p` its
field and filling in the outward chart `F ∘ exchange`, `β` the curve in the inward chart `F`, constant before `A` and after `B`. -/
structure AbsBead (γ : ℝ) (h : PlaneField) (c : Contour) (A B : ℝ) (D : Region) (p : Dec hWin 1) (F : SphereMap) (β : ℝ → Sph) : Prop where
  lt : A < B
  comp : ∃ a < A, IsComp (Sk25.openHalf c a) D
  chart : Extended F half D
  field : p.1 = chg γ hWin (localCoord (F ∘ exchange)) h
  times : closure {t | pt (c.η t) ∈ D} = Icc A B
  cont : Continuous β
  before : ∀ t ≤ A, β t = pole
  after : ∀ t, B ≤ t → β t = pt 0
  inside : ∀ t, β t ∈ closure half
  lift : ∀ t ∈ Icc A B, F (β t) = pt (c.η t)
  fill : Sk25.readIn p = Curve.ofFun fun s => β (B - s * (B - A))
  chord : (Sk25.readIn p).projectsTo half pole (Sk25.inChord p)

/-- `(p, F)` is the block and the inward chart of a bead with the traversal interval `[A, B]`. -/
def IsAbs (γ : ℝ) (h : PlaneField) (c : Contour) (A B : ℝ) (x : Dec hWin 1 × SphereMap) : Prop := ∃ D β, AbsBead γ h c A B D x.1 x.2 β

/-- The chosen block of the bead with the traversal interval `[A, B]`, with its outward critical chord. -/
def block (γ : ℝ) (h : PlaneField) (c : Contour) (A B : ℝ) : Dec hWin 1 := outBead (Classical.epsilon (IsAbs γ h c A B)).1

/-- The chosen outward chart of this bead, on the open half-plane. -/
def emb (γ : ℝ) (h : PlaneField) (c : Contour) (A B : ℝ) : ℂ → ℂ := localCoord ((Classical.epsilon (IsAbs γ h c A B)).2 ∘ exchange)

/-- The marked disk filled in the time interval `[A, B]`. -/
def mark (γ : ℝ) (h : PlaneField) (c : Contour) (A B : ℝ) : RDisk γ := (Classical.epsilon (Sk26.IsTimedDisk γ h c A B)).disk γ

/-- One sample of the future half at `a` with the list `r`, the components `V`, their inward charts `F` and timed curves `β`, `[o, e]` the times. -/
structure HalfAt (γ : ℝ) (h : PlaneField) (c : Contour) (Z : ℝ → ℝ × ℝ) (a : ℝ) (r : RawChain (Dec hWin 1)) (V : ℕ → Region) (F : ℕ → SphereMap)
    (o e : ℕ → ℝ≥0) (β : ℕ → ℝ → Sph) : Prop where
  core : S22C1.Half γ h c Z a .right r V (fun n => F n ∘ exchange) (fun n => exchange ∘ β n)
  path : ∀ n l p, r n = some (l, p) → Sk25.BeadPath γ h c a (V n) p (F n) (o n) (e n) (β n)
  chord : ∀ n l p, r n = some (l, p) → (Sk25.readIn p).projectsTo half pole (Sk25.inChord p)

theorem halfChain_some {r : RawChain (Dec hWin 1)} {n : ℕ} {l : ℝ} {p : Dec hWin 1} (hn : r n = some (l, p)) :
    Sk27.halfChain r n = some (l, outBead p) := by
  simp [Sk27.halfChain, outwards, Sk25.chorded, RawChain.map, hn, outBead]

theorem halfChain_none {r : RawChain (Dec hWin 1)} {n : ℕ} (hn : r n = none) : Sk27.halfChain r n = none := by
  simp [Sk27.halfChain, outwards, Sk25.chorded, RawChain.map, hn]

end MoT.S31CH
