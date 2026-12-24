import MoT.ZipCode
import MoT.ZipSkel

/-!
# Section 33, words of the

* `Separated`: the piece (a circle, or the line) on which two times have different coordinates (33.M1);
* `Flip`, `rearrStart`, `rearrRec`: the rearrangement `T_{ε,N}` of a marked path stopped at `τ_a`;
* `bankA`, `bankD`, `openPos`, `openAt`: an exterior bead as a rooted disk with its opening mark (33.P1);
* `GoodBead`, `GoodExt`: the properties of an exterior chain which the reading of one side needs; the chain of the exterior wedge has them
  (33.P1b), and the chain after a cut (31.B2) has them too;
* `encList`, `sideList`, `sideProc`: the list of one side by *first encounter*, by *disconnection* in contour time, and its process `Y`;
* `SideShape`: what is true of `Y` on one sample (33.P3c).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk33

open MoT.Zip

/-! ## 33.M1 -/

/-- The line separates the times `r < t`: the later one has the larger line coordinate, and no circle contains both. -/
def SepLine (x : ℝ≥0 → ℝ) (r t : ℝ≥0) : Prop :=
  Lev.lineCoord x r < Lev.lineCoord x t ∧ ∀ a ∈ Lev.jumps x, Lev.height x a r = 0 ∨ Lev.height x a t = 0

/-- The circle of the jump `a < r` separates `r < t`: both are above its root, the later one is strictly lower; the line coordinates are
equal, and so are the heights on every other circle which contains both. -/
def SepCircle (x : ℝ≥0 → ℝ) (a r t : ℝ≥0) : Prop :=
  a ∈ Lev.jumps x ∧ a < r ∧ 0 < Lev.height x a t ∧ Lev.height x a t < Lev.height x a r ∧ Lev.height x a r < Lev.jump x a ∧
    Lev.lineCoord x r = Lev.lineCoord x t ∧
    ∀ b ∈ Lev.jumps x, b ≠ a → 0 < Lev.height x b r → 0 < Lev.height x b t → Lev.height x b r = Lev.height x b t

/-- Exactly one piece separates `r < t`: the line, or exactly one circle (not both: `not_line_and_circle`). -/
def Separated (x : ℝ≥0 → ℝ) (r t : ℝ≥0) : Prop := SepLine x r t ∨ ∃! a, SepCircle x a r t

/-! ## 33.M2 -/

/-- **The rearrangement changes the order of `s < t`**: they lie in different ones of the `N` pieces of the line `[0,a]`, or of a circle of
size above `ε` which contains both and begins before `s`. The jump at `s` itself stays at the beginning of its own circle. -/
def Flip (x : ℝ≥0 → ℝ) (a ε : ℝ) (N : ℕ) (s t : ℝ≥0) : Prop :=
  ⌊N * Lev.lineCoord x s / a⌋ < ⌊N * Lev.lineCoord x t / a⌋ ∨
    ∃ c ∈ Lev.jumps x, c < s ∧ ε < Lev.jump x c ∧ 0 < Lev.height x c t ∧
      ⌊N * Lev.height x c t / Lev.jump x c⌋ < ⌊N * Lev.height x c s / Lev.jump x c⌋

/-- The time of the jump `r` after the rearrangement `T_{ε,N}` of the path stopped at `S = τ_a`: the amount of time which is then before
it. Earlier times stay before `r` unless flipped, times after the descent of `r` come before it if flipped, the descent stays behind. -/
def rearrStart (x : ℝ≥0 → ℝ) (a ε : ℝ) (N : ℕ) (r : ℝ≥0) : ℝ≥0 :=
  (Lev.leb {t | (t < r ∧ ¬ Flip x a ε N t r) ∨ (Lev.circleTime x r 0 < t ∧ t < Lev.lineTime x a ∧ Flip x a ε N r t)}).toNNReal

/-- The record of the path after the rearrangement: duration, times, sizes, marks. Same form as `Zip.fwdRec X D 0 a`. -/
def rearrRec {𝓓 : Type*} [MeasurableSpace 𝓓] (x : ℝ≥0 → ℝ) (D : ℝ≥0 → 𝓓) (a ε : ℝ) (N : ℕ) : ℝ≥0 × Measure (ℝ≥0 × ℝ × 𝓓) :=
  (segDur x 0 a, Measure.sum fun r : segJumps x 0 a => Measure.dirac (rearrStart x a ε N r, Lev.jump x r, D r))

/-! ## 33.P1: an exterior bead as a rooted disk -/

/-- `a`: the length of the bank of a bead of the exterior of side `e` which is glued to the forest (the bank `e.opp`). -/
def bankA (γ : ℝ) (e : Side) (g : HField) : ℝ := (bankTotal γ g e.opp).toReal

/-- `d`: the length of its original real bank (the bank `e`). -/
def bankD (γ : ℝ) (e : Side) (g : HField) : ℝ := (bankTotal γ g e).toReal

/-- The boundary point of the rooted disk `g` with coordinate `z` (length from the root `∞` in the direction of the sweep of side `e`), as a
real number. The coordinate itself is `Zip.zCoord`. -/
def openPos (γ : ℝ) (e : Side) (g : HField) (z : ℝ) : ℝ :=
  -e.sign * sInf {s : ℝ | ENNReal.ofReal z ≤ For.rootLen γ g {y | along e y ≤ s}}

/-- The rooted disk `g` in the chart in which the point with coordinate `z` is `0`: a doubly marked disk with opening mark at `z` and
closing mark at the root. -/
def openAt (γ : ℝ) (e : Side) (g : HField) (z : ℝ) : HField := chg γ hWin (For.affChart 1 (openPos γ e g z)) g

/-- The length of a bead is good in all charts `(ℍ; ∞)` at once: it exists on the whole line, has no mass at the opening mark `0`, both banks
have positive finite length, there are no atoms and no gaps, and it follows every affine chart. -/
structure GoodBead (γ : ℝ) (g : HField) : Prop where
  whole : For.rootLen γ g = qLen γ g
  banks : ∀ s, 0 < bankTotal γ g s ∧ bankTotal γ g s < ⊤
  diffuse : diffuseSupport univ (For.rootLen γ g)
  chart : ∀ a b : ℝ, 0 < a → For.rootLen γ (chg γ hWin (For.affChart a b) g) = (For.rootLen γ g).map fun x => (x - b) / a

/-- **A good exterior chain** for the side `e`. Each bead is good, the labels are different, the perimeters are locally summable, and the
glued intervals `(A₋, A)` fill the line `(0,∞)` up to a null set. -/
structure GoodExt (γ : ℝ) (e : Side) (r : RawChain HField) : Prop where
  bead : ∀ i, (r i).isSome → GoodBead γ (fieldAt r i)
  labels : ∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j
  summable : ∀ i, (r i).isSome → (∑' j, if (r j).isSome ∧ lab r j ≤ lab r i then ENNReal.ofReal (perim γ (fieldAt r j)) else 0) < ⊤
  null : volume (Ioi (0 : ℝ) \ ⋃ i ∈ {i | (r i).isSome}, Ioo (gluedEnd γ e r i - bankA γ e (fieldAt r i)) (gluedEnd γ e r i)) = 0

/-! ## The two lists of one side -/

variable {γ : ℝ} {e : Side}

/-- The marked jumps of a forest at their first encounter. -/
def encList (F : For.Forest γ e) : Measure (ℝ≥0 × ℝ × For.RDisk γ) :=
  Lev.markMeasure (Lev.jumps F.path) fun r => (Lev.jump F.path r, F.disk r)

/-- **The list of one side by disconnection, in contour time.** `ch` is the exterior chain of side `e`, `F` the forest which is glued to it.
The disk of the jump `v` is disconnected at `τ_v(0)`, the bead `i` at `τ_{A_i}` (Lemma 29.1). `Zip.cutList` is the same list read from field
and chord in quantum natural time (`cutList_eq`, in the join). -/
def sideList (γ : ℝ) (e : Side) (ch : RawChain HField) (F : For.Forest γ e) : Measure (ℝ≥0 × ℝ × For.RDisk γ) :=
  (Measure.sum fun v : Lev.jumps F.path =>
      Measure.dirac (Lev.circleTime F.path v 0, Lev.jump F.path v, F.disk v)) +
    Measure.sum fun i : {i // (ch i).isSome} =>
      Measure.dirac (Lev.lineTime F.path (gluedEnd γ e ch i), perim γ (fieldAt ch i), For.RDisk.mk γ (fieldAt ch i))

/-- The process `Y` of a list: it jumps *down* by the sizes. `Zip.netPath γ x e` is `downPath` of `Zip.cutList γ x e`. -/
def downPath (γ : ℝ) (N : Measure (ℝ≥0 × ℝ × For.RDisk γ)) (u : ℝ≥0) : ℝ := -compPath (pIdx γ) N u

/-- The process `Y` of one side. -/
def sideProc (γ : ℝ) (e : Side) (ch : RawChain HField) (F : For.Forest γ e) : ℝ≥0 → ℝ := downPath γ (sideList γ e ch F)

/-- **One side on one sample** (all times at once). `u_i = τ_{A_i}` is the time of the bead `i`. -/
structure SideShape (γ : ℝ) (e : Side) (ch : RawChain HField) (F : For.Forest γ e) : Prop where
  zero : sideProc γ e ch F 0 = 0
  cadlag : IsCadlag (sideProc γ e ch F)
  /-- the list is the entire list of the jumps of `Y`, each once -/
  circle_jump : ∀ v ∈ Lev.jumps F.path, Lev.jump (sideProc γ e ch F) (Lev.circleTime F.path v 0) = -Lev.jump F.path v
  bead_jump : ∀ i, (ch i).isSome →
    Lev.jump (sideProc γ e ch F) (Lev.lineTime F.path (gluedEnd γ e ch i)) = -perim γ (fieldAt ch i) ∧ 0 < perim γ (fieldAt ch i)
  only : ∀ u, Lev.jump (sideProc γ e ch F) u ≠ 0 → (∃ v ∈ Lev.jumps F.path, u = Lev.circleTime F.path v 0) ∨
    ∃ i, (ch i).isSome ∧ u = Lev.lineTime F.path (gluedEnd γ e ch i)
  circle_inj : ∀ v ∈ Lev.jumps F.path, ∀ w ∈ Lev.jumps F.path, Lev.circleTime F.path v 0 = Lev.circleTime F.path w 0 → v = w
  bead_inj : ∀ i j, (ch i).isSome → (ch j).isSome →
    Lev.lineTime F.path (gluedEnd γ e ch i) = Lev.lineTime F.path (gluedEnd γ e ch j) → i = j
  disjoint : ∀ v ∈ Lev.jumps F.path, ∀ i, (ch i).isSome → Lev.circleTime F.path v 0 ≠ Lev.lineTime F.path (gluedEnd γ e ch i)
  /-- the exterior beads are exactly the jumps to a new minimum -/
  bead_min : ∀ i, (ch i).isSome → ∀ w < Lev.lineTime F.path (gluedEnd γ e ch i),
    sideProc γ e ch F (Lev.lineTime F.path (gluedEnd γ e ch i)) < sideProc γ e ch F w
  circle_min : ∀ v ∈ Lev.jumps F.path, ∃ w < Lev.circleTime F.path v 0,
    sideProc γ e ch F w ≤ sideProc γ e ch F (Lev.circleTime F.path v 0)
  /-- `-inf Y` is the sum of the real banks `d` of the beads which are completed -/
  removed : ∀ u, HasSum (fun i : {i // (ch i).isSome ∧ Lev.lineTime F.path (gluedEnd γ e ch i) ≤ u} => bankD γ e (fieldAt ch i))
    (-Lev.infOn (sideProc γ e ch F) 0 u)
  /-- the point `z` of the disk `v` (at the height `l - z` of the circle) is met at the last time before the disconnection at which `Y` is
  below its final value plus `z` -/
  circle_pass : ∀ v ∈ Lev.jumps F.path, ∀ᵐ z ∂volume.restrict (Ioo 0 (Lev.jump F.path v)),
    Lev.circleTime F.path v (Lev.jump F.path v - z) =
      sSup {w | w < Lev.circleTime F.path v 0 ∧ sideProc γ e ch F w < sideProc γ e ch F (Lev.circleTime F.path v 0) + z}
  /-- the same for the glued bank `d < z < l` of a bead -/
  bead_pass : ∀ i, (ch i).isSome → ∀ᵐ z ∂volume.restrict (Ioo (bankD γ e (fieldAt ch i)) (perim γ (fieldAt ch i))),
    Lev.lineTime F.path (gluedEnd γ e ch i - perim γ (fieldAt ch i) + z) =
      sSup {w | w < Lev.lineTime F.path (gluedEnd γ e ch i) ∧
        sideProc γ e ch F w < sideProc γ e ch F (Lev.lineTime F.path (gluedEnd γ e ch i)) + z}

/-- The law `μ` of a chain of beads is carried by good exterior chains, whatever embeddings and labels are chosen. -/
def GoodLaw (γ : ℝ) (e : Side) (μ : Measure (Chain (Bead γ))) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ᵐ C ∂μ, ∀ r, plainBeads γ r = C → GoodExt γ e r

end MoT.Sk33
