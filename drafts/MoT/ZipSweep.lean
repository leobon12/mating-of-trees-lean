import MoT.ZipSkel

/-!
# Numbers 29.1, 29.2 (perimeters), 31.1, 33.1, 33.2 of the text

`ω ↦ (h ω, c ω)` is the wedge of weight `3k/2 - 2` with an independent `SLE_K` (`Setting`). Every body is `sorry`.
At each statement: **[all times]** almost surely for all disks, accesses and times at once; **[fixed time]** for each fixed time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Zip

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-! ## Section 29 -/

/-- The point `z` of the plane is interior and is visited just once, at the capacity time `t`. -/
def OnceAt (a : Stage) (t : ℝ≥0) : Prop := a.η t ∈ H ∧ ∀ s, a.η s = a.η t → s = t

/-- **Lemma 29.1, circle disks**, for one side of one sample. `v` runs through the jumps of the forest path `X`.
The disk of `v` is a circle disk of this side with the same field and root, it is disconnected at the contour time `τ_v(0)`, and for
length almost every access, at height `h'`, the point is interior and is visited once, at `τ_v(h')`; here `h' = l - z`. -/
def CircleSweep (γ : ℝ) (x : HField × Curve) (e : Side) : Prop :=
  let X := (forestOf γ x e).path
  (∀ v ∈ Lev.jumps X, ∃ U b, IsBubble (capOf x.2) e U b ∧ b.op = ⊥ ∧ closeNat γ x U = Lev.circleTime X v 0 ∧
    For.RDisk.mk γ (bubbleField γ x.1 b) = (forestOf γ x e).disk v ∧ perim γ (bubbleField γ x.1 b) = Lev.jump X v ∧
    ∀ᵐ y ∂For.rootLen γ (bubbleField γ x.1 b), OnceAt (capOf x.2) (b.T y) ∧
      natClock γ x (b.T y) = Lev.circleTime X v (Lev.jump X v - zCoord γ e (bubbleField γ x.1 b) y)) ∧
  ∀ U b, IsBubble (capOf x.2) e U b → b.op = ⊥ → ∃! v, v ∈ Lev.jumps X ∧ closeNat γ x U = Lev.circleTime X v 0

/-- **Lemma 29.1, exterior beads.** `A₋` is the sum of the glued lengths of the beads before, `A = A₋ + a`. The bead is disconnected at
`τ_A`. For almost every access of the glued bank, at the glued length `y' = A₋ + (z - d)`, the visit is unique, interior, at `τ_{y'}`. -/
def ExteriorSweep (γ : ℝ) (x : HField × Curve) (e : Side) : Prop :=
  let X := (forestOf γ x e).path
  ∀ U b, IsBubble (capOf x.2) e U b → b.op ≠ ⊥ → 0 < openLen γ e x.1 b ∧ 0 < gluedLen γ e x.1 b ∧
    ∃ A : ℝ, HasSum (fun q : {V : Set ℂ // (∃ b', IsBubble (capOf x.2) e V b' ∧ b'.op ≠ ⊥) ∧ closeNat γ x V < closeNat γ x U} =>
        gluedLen γ e x.1 q.2.1.choose) A ∧
      closeNat γ x U = Lev.lineTime X (A + gluedLen γ e x.1 b) ∧
      ∀ᵐ y ∂For.rootLen γ (bubbleField γ x.1 b), b.op < (along e y : ℝ) → OnceAt (capOf x.2) (b.T y) ∧
        natClock γ x (b.T y) = Lev.lineTime X (A + (zCoord γ e (bubbleField γ x.1 b) y - openLen γ e x.1 b))

/-- **Lemma 29.1 [all times].** (1) `CircleSweep`; (2) `ExteriorSweep`; (3) the direction of the sweep, the unvisited open bank and the
last end are clauses of `IsBubble`; so it remains to say that every component of the complement is a disk of exactly one side. -/
theorem lemma29_1 (hγ : Range γ) (H : Setting γ P h c) :
    ∀ᵐ ω ∂P, (∀ e, CircleSweep γ (h ω, c ω) e ∧ ExteriorSweep γ (h ω, c ω) e) ∧
      ∀ U, IsComp (IGBlueprint.H \ range (capOf (c ω)).η) U → ∃! e, ∃ b, IsBubble (capOf (c ω)) e U b := by
  sorry

/-- **Lemma 29.2, "the same limit is obtained with perimeters" [all times].** The normalized count converges for all capacity times,
locally uniformly, and the limit is a homeomorphism of `[0,∞)` with inverse `u ↦ t(u)`. That it is the common contour time of the two
forests is in Lemma 29.1 (`natClock = τ` there). Not stated: the count by areas (docs/reading/sections-29-35.md 2.3) and "full mass to interior visits". -/
theorem lemma29_2_perimeter (hγ : Range γ) (H : Setting γ P h c) :
    ∀ᵐ ω ∂P,
      TendstoLocallyUniformly (fun ε t => clockApp γ (h ω, c ω) t ε) (fun t => (natClock γ (h ω, c ω) t : ℝ)) (𝓝[>] 0) ∧
      Continuous (natClock γ (h ω, c ω)) ∧ StrictMono (natClock γ (h ω, c ω)) ∧ natClock γ (h ω, c ω) 0 = 0 ∧
      Tendsto (natClock γ (h ω, c ω)) atTop atTop ∧
      (∀ u, natClock γ (h ω, c ω) (qnt γ (h ω, c ω) u) = u) ∧ ∀ t, qnt γ (h ω, c ω) (natClock γ (h ω, c ω) t) = t := by
  sorry

/-! ## Section 31 -/

/-- **Theorem 31.1 (DMS 1.18, upper surface) [fixed time].** For every fixed `u ≥ 0` the surface with its path has, after the actual cut
at quantum natural time `u`, the same law as before, as a path-decorated quantum surface. Not claimed at random `u`.
The last sentence of the theorem, on the full sides, is `thm31_1_sides` in `ZipItems.lean`: it is derived there from 28.1. -/
theorem thm31_1 (hγ : Range γ) (H : Setting γ P h c) (u : ℝ≥0) :
    IdentDistrib (fun ω => deco γ (cutNat γ (h ω, c ω) u)) (fun ω => deco γ (h ω, c ω)) P P := by
  sorry

/-! ## Section 33 -/

/-- **Lemma 33.1**, for a stable process `X` with upward jumps and marks `D` which given `X` are independent of laws `K_l` (for the disks
`K_l = rootedAt γ l`), and fixed `x ≥ 0`, `a > 0`.
1. The backward record of `[x, x+a]` has the law of the forward record of `[0,a]`; the disks keep field, orientation and root, only the
   placement changes (it is in the type of `For.Forest`).
2. The forward and the backward record determine one another.
3. **[almost surely, all jumps]** With `X'` the process of the backward record and `r' = τ_{x+a} - τ_r(0)`: the jump at `r'` has the same
   size, almost every height `h'` becomes `l - h'` and its time is subtracted from `τ_{x+a}`; so are the times of almost all line points.
4. Reading twice gives back the times of first encounter. -/
theorem lemma33_1 {𝓓 : Type} [MeasurableSpace 𝓓] [StandardBorelSpace 𝓓] (K : Kernel ℝ 𝓓) [IsMarkovKernel K] {p : ℝ}
    (hp : 1 < p ∧ p < 2) [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : Lev.IsPosStable p 1 X P) (D : ℝ≥0 → Ω → 𝓓)
    (hD : Lev.CondIndepMarks P (MeasurableSpace.comap (Lev.path X) MeasurableSpace.pi) (fun ω => Lev.jumps (Lev.path X ω)) D
      (fun r ω => K (Lev.jump (Lev.path X ω) r))) {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    let fwd := fun (y : ℝ) ω => fwdRec (Lev.path X ω) (Lev.path D ω) y a
    let back := fun ω => backRec (Lev.path X ω) (Lev.path D ω) x a
    IdentDistrib back (fwd 0) P P ∧ Recovers P back (fwd x) ∧ Recovers P (fwd x) back ∧
    ∀ᵐ ω ∂P, let X₀ := Lev.path X ω
      let X' := compPath p (back ω).2
      let S := Lev.lineTime X₀ (x + a)
      (∀ r ∈ segJumps X₀ x a, Lev.jump X' (S - Lev.circleTime X₀ r 0) = Lev.jump X₀ r ∧
        (∀ᵐ h' ∂volume.restrict (Ioo 0 (Lev.jump X₀ r)),
          Lev.circleTime X' (S - Lev.circleTime X₀ r 0) (Lev.jump X₀ r - h') = S - Lev.circleTime X₀ r h') ∧
        Lev.circleTime X' (S - Lev.circleTime X₀ r 0) 0 = S - r) ∧
      ∀ᵐ y ∂volume.restrict (Ioo 0 a), Lev.lineTime X' (a - y) = S - Lev.lineTime X₀ (x + y) := by
  sorry

/-- **Proposition 33.2.** `Y^e = netPath γ (h, c) e` is the process of the list of all disks of side `e`, by disconnection.
1. `-Y^e` is the stable process with `E e^{-λX_t} = e^{tλ^p}`. 2. **[all times]** The list is the *entire* marked jump list of `Y^e`.
3. Given `Y^e` the marks are independent disks of the prescribed perimeters with one uniform root. 4. The lists of the two sides are
independent. 5. **[all times]** The exterior beads are exactly the jumps to a new minimum. 6. **[all times]** The original bank length
consumed through time `u` is `-inf_{[0,u]} Y^e`. 7. The two lists determine the surface with its path. -/
theorem prop33_2 (hγ : Range γ) (H : Setting γ P h c) :
    let Y := fun (e : Side) (u : ℝ≥0) ω => netPath γ (h ω, c ω) e u
    (∀ e, Lev.IsPosStable (pIdx γ) 1 (fun u ω => -Y e u ω) P) ∧
    (∀ᵐ ω ∂P, ∀ e, cutList γ (h ω, c ω) e =
      Lev.markMeasure {u | Lev.jump (Lev.path (Y e) ω) u < 0} (fun u => (-Lev.jump (Lev.path (Y e) ω) u, markAt γ (h ω, c ω) e u))) ∧
    (∀ e, Lev.CondIndepMarks P (MeasurableSpace.comap (Lev.path (Y e)) MeasurableSpace.pi)
      (fun ω => {u | Lev.jump (Lev.path (Y e) ω) u < 0}) (fun u ω => markAt γ (h ω, c ω) e u)
      (fun u ω => For.rootedAt γ (-Lev.jump (Lev.path (Y e) ω) u))) ∧
    IndepFun (fun ω => cutList γ (h ω, c ω) .left) (fun ω => cutList γ (h ω, c ω) .right) P ∧
    (∀ᵐ ω ∂P, ∀ e U b, IsBubble (capOf (c ω)) e U b →
      (b.op ≠ ⊥ ↔ ∀ v < closeNat γ (h ω, c ω) U, Y e (closeNat γ (h ω, c ω) U) ω < Y e v ω)) ∧
    (∀ᵐ ω ∂P, ∀ e u, bankLen γ (h ω) e (Ioc 0 (outer (capOf (c ω)) e (qnt γ (h ω, c ω) u))) =
      ENNReal.ofReal (-Lev.infOn (Lev.path (Y e) ω) 0 u)) ∧
    Recovers P (fun ω => (cutList γ (h ω, c ω) .left, cutList γ (h ω, c ω) .right)) (fun ω => deco γ (h ω, c ω)) := by
  sorry

end MoT.Zip
