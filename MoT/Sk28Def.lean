import MoT.ZipSweepDef

/-!
# Sections 28 and 29, words of the

Section 28: `critOut`, `undress`, `mid`, `coneMiddle`.
Section 29: times of the two forests which are visited once (`OneVisit`, `OnLine`), the contour time as a change of capacity time
(`ContourTime`, `cTime`, `cClock`), and Lemma 29.1 with respect to any clock (`CircleSweepBy`, `ExteriorSweepBy`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk28

open MoT.For MoT.Zip

/-! ## Section 28 -/

/-- The wedge of weight `w = 2 - k/2` with, in each bead, an independent critical chord from the *opening* to the *closing* point: the law
of the middle in 28.1 and 28.2. For `4 < K < 8` it is `critWedge` with all curves reversed (`Sk28Join`, `critOut_eq`). -/
def critOut (γ : ℝ) : Measure (RawChain (Dec hWin 1)) := rawDecorated γ (midW γ) (oneCurve (critical (dual (γ ^ 2))))

instance (γ : ℝ) : IsProbabilityMeasure (critOut γ) := by unfold critOut; infer_instance

/-- The middle of a chain cut by a chordal counterflow line, with its traversals. -/
def mid (γ : ℝ) (r : RawChain (Dec hWin 1)) : RawChain (Dec hWin 1) := middle γ half midWalls r

/-- The occupied region of a cone with its traversals. -/
def coneMiddle (γ : ℝ) (q : Dec ⊤ 1) : RawChain (Dec hWin 1) := middle γ planeRegion coneMid (RawChain.single q)

/-- Forget the curves of a bead. -/
def undress (γ : ℝ) {n : ℕ} : DBead γ n → Bead γ :=
  Quot.lift (fun p => Bead.of γ p.1) (by
    rintro p q ⟨a, ha, rfl⟩
    refine Quot.sound ⟨a, ha, ?_⟩
    refine Prod.ext rfl ?_
    funext i; exact i.elim0)

/-- Reverse the curve of a bead; the ends of the bead stay. -/
def turn (γ : ℝ) : DBead γ 1 → DBead γ 1 :=
  Quot.lift (fun p => DBead.mk γ (p.1, fun j => (p.2 j).rev)) (by
    rintro p q ⟨a, ha, rfl⟩
    refine Quot.sound ⟨a, ha, ?_⟩
    refine Prod.ext rfl ?_
    funext i
    have ha' : ((a : ℂ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast ha.ne')
    exact Lib.N77_3Fin.Sup.map_rev (continuous_mulSph ha').continuousOn)

/-- Change of the objects of an ordered chain. -/
def chainMap {X Y : Type} (f : X → Y) : Chain X → Chain Y :=
  Quotient.map (RawChain.map f) (by
    rintro r s ⟨e, h1, h2⟩
    have hr : ∀ (t : RawChain X) n, (t.map f n).isSome = (t n).isSome := fun t n => by simp [RawChain.map]
    let e' : {n // (r.map f n).isSome} ≃ {n // (s.map f n).isSome} :=
      (Equiv.subtypeEquivRight fun n => by rw [hr r n]).trans (e.trans (Equiv.subtypeEquivRight fun n => by rw [hr s n]))
    have g : ∀ (t : RawChain X) n (h : (t.map f n).isSome) (h' : (t n).isSome), (t.map f n).get h = (((t n).get h').1, f ((t n).get h').2) := by
      intro t n h h'
      simp [RawChain.map, Option.get_map]
    refine ⟨e', fun n => ?_, fun n m => ?_⟩
    · have hn : (r n).isSome := hr r n ▸ n.2
      rw [g r n n.2 hn, g s (e' n) (e' n).2 (e ⟨n, hn⟩).2]
      exact congrArg f (h1 ⟨n, hn⟩)
    · have hn : (r n).isSome := hr r n ▸ n.2
      have hm : (r m).isSome := hr r m ▸ m.2
      rw [g r n n.2 hn, g r m m.2 hm, g s (e' n) (e' n).2 (e ⟨n, hn⟩).2, g s (e' m) (e' m).2 (e ⟨m, hm⟩).2]
      exact h2 ⟨n, hn⟩ ⟨m, hm⟩)

/-! ## Section 29: times of the two forests -/

variable {γ : ℝ}

/-- Two forested lines as a family over the sides. -/
def pairOf (q : Forest γ .left × Forest γ .right) : (s : Side) → Forest γ s
  | .left => q.1
  | .right => q.2

/-- The contour of one of the two forests is at the same point at the times `v` and `w`. -/
def SameVisit (F : (s : Side) → Forest γ s) (v w : ℝ≥0) : Prop := ∃ s, contourPt γ bare (F s) v = contourPt γ bare (F s) w

/-- The common contour of the two glued forests is at its point of time `v` at no other time: by 27.3 two times give the same point exactly
if finitely many steps `SameVisit` join them (`Welding.fibres`). -/
def OneVisit (F : (s : Side) → Forest γ s) (v : ℝ≥0) : Prop := ∀ w, Relation.EqvGen (SameVisit F) v w → w = v

/-- The contour of the forest of side `s` is on its line at the time `v`. -/
def OnLine (F : (s : Side) → Forest γ s) (s : Side) (v : ℝ≥0) : Prop :=
  ∃ y : ℝ, 0 ≤ y ∧ contourPt γ bare (F s) v = linePos γ bare (F s) y

/-! ## Section 29: contour time and capacity time -/

/-- **`t` is the capacity time as a function of the contour time** of the two forests: an increasing homeomorphism of `[0,∞)`, and the chord
at capacity time `t v` is at the common contour point of time `v`. The contour points live in the middle `mid γ (one x)`: `d` lists its
beads with their charts, `φ` is the gluing of 27.3, and the point in the bead `n` is read in the chart, unless it is one of its two marks
(there the contour may already be in another bead; continuity gives these times). -/
structure ContourTime (γ : ℝ) (x : HField × Curve) (t : ℝ≥0 → ℝ≥0) : Prop where
  cont : Continuous t
  mono : StrictMono t
  zero : t 0 = 0
  top : Tendsto t atTop atTop
  run : ∃ (d : CutData) (φ : Side → Pos → Pos), d.Of γ half midWalls (one x) ∧ forget (mid γ (one x)) = d.out ∧
    Welding γ (mid γ (one x)) (forestOf γ x) φ ∧
    ∀ n l g b, mid γ (one x) n = some (l, g, b) →
      (IsChord half (pt 0) pole (b 0) ∧ (b 0).map (d.piece n).F = x.2.inBlock (d.piece n).U) ∧
      ∀ v, let y := (φ .left (contourPt γ bare (forestOf γ x .left) v)).2.1 n
        y ≠ pt 0 → y ≠ pole → pt ((capOf x.2).η (t v)) = (d.piece n).F y

/-- `t(u)`: the capacity time at contour time `u` (unique almost surely, `S29N1.contour_time`). -/
def cTime (γ : ℝ) (x : HField × Curve) : ℝ≥0 → ℝ≥0 := Classical.epsilon (ContourTime γ x)

/-- The contour time as a function of capacity time. By `S29N4.count` this is the quantum natural time `natClock`. -/
def cClock (γ : ℝ) (x : HField × Curve) : ℝ≥0 → ℝ≥0 := Function.invFun (cTime γ x)

/-! ## Section 29: Lemma 29.1 with respect to a clock `N` (capacity time ↦ contour time)

With `N = natClock γ x` these are `Zip.CircleSweep`, `Zip.ExteriorSweep`, literally (`circleSweepBy_natClock`). -/

def CircleSweepBy (γ : ℝ) (N : ℝ≥0 → ℝ≥0) (x : HField × Curve) (e : Side) : Prop :=
  let X := (forestOf γ x e).path
  (∀ v ∈ Lev.jumps X, ∃ U b, IsBubble (capOf x.2) e U b ∧ b.op = ⊥ ∧ N (closeCap (capOf x.2) U) = Lev.circleTime X v 0 ∧
    RDisk.mk γ (bubbleField γ x.1 b) = (forestOf γ x e).disk v ∧ perim γ (bubbleField γ x.1 b) = Lev.jump X v ∧
    ∀ᵐ y ∂rootLen γ (bubbleField γ x.1 b), OnceAt (capOf x.2) (b.T y) ∧
      N (b.T y) = Lev.circleTime X v (Lev.jump X v - zCoord γ e (bubbleField γ x.1 b) y)) ∧
  ∀ U b, IsBubble (capOf x.2) e U b → b.op = ⊥ → ∃! v, v ∈ Lev.jumps X ∧ N (closeCap (capOf x.2) U) = Lev.circleTime X v 0

def ExteriorSweepBy (γ : ℝ) (N : ℝ≥0 → ℝ≥0) (x : HField × Curve) (e : Side) : Prop :=
  let X := (forestOf γ x e).path
  ∀ U b, IsBubble (capOf x.2) e U b → b.op ≠ ⊥ → 0 < openLen γ e x.1 b ∧ 0 < gluedLen γ e x.1 b ∧
    ∃ A : ℝ, HasSum (fun q : {V : Set ℂ // (∃ b', IsBubble (capOf x.2) e V b' ∧ b'.op ≠ ⊥) ∧
        N (closeCap (capOf x.2) V) < N (closeCap (capOf x.2) U)} => gluedLen γ e x.1 q.2.1.choose) A ∧
      N (closeCap (capOf x.2) U) = Lev.lineTime X (A + gluedLen γ e x.1 b) ∧
      ∀ᵐ y ∂rootLen γ (bubbleField γ x.1 b), b.op < (along e y : ℝ) → OnceAt (capOf x.2) (b.T y) ∧
        N (b.T y) = Lev.lineTime X (A + (zCoord γ e (bubbleField γ x.1 b) y - openLen γ e x.1 b))

theorem circleSweepBy_natClock (γ : ℝ) (x : HField × Curve) (e : Side) : CircleSweepBy γ (natClock γ x) x e ↔ CircleSweep γ x e := Iff.rfl
theorem exteriorSweepBy_natClock (γ : ℝ) (x : HField × Curve) (e : Side) : ExteriorSweepBy γ (natClock γ x) x e ↔ ExteriorSweep γ x e :=
  Iff.rfl

end MoT.Sk28
