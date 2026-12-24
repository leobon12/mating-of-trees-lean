import MoT.Sec25Comp
import MoT.SfcCone
import MoT.LevCone
import MoT.ForCut
import MoT.SkBDef

/-!
# Section 25, words

Text `38-flats.tex`; report docs/reading/sections-25-26.md, part 4. `2 < k < 4`, `k = γ²`, `K = 16/k ∈ (4,8)`. The word *component* (`faces`), its block and
the table of the sides are in `Sec25Comp`; here are the words for the beads of the actual future half at a time `a`.

* The outward clock of the half is `u ≥ 0`, the time `a + u` of the curve, as in `c22_1`.
* **Inward chart** of a bead: `(ℍ; closing = 0, opening = pole)`, as `pairedFill`. `Sfc.IsBlock` has the outward chart; `turnEnds` changes one
  into the other.
* A bead has its chart up to a dilation only. Every word below is carried along by dilations, so that "for all charts" is meant literally.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk25

open MoT.Sfc MoT.Lev MoT.For MoT.Sec25Comp

/-- `K = 16/γ²`. -/
abbrev bigK (γ : ℝ) : ℝ := dual (γ ^ 2)

/-- The law of the auxiliary (signed) field of `pairedFill`. It is not the quantum field. -/
abbrev noise (γ : ℝ) : Measure HField := (criticalPair (bigK γ)).field (bigK γ)

instance (γ : ℝ) : IsProbabilityMeasure (noise γ) := Lib.N15_8Fin.isProb_field _ _

theorem narrow_bigK {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) : narrow (bigK γ) := by
  have h0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  have h1 : 2 < γ ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [hγ.1, Real.sqrt_nonneg 2]
  have h2 : γ ^ 2 < 4 := by nlinarith [hγ.2]
  constructor
  · show 4 < 16 / γ ^ 2
    rw [lt_div_iff₀ (by positivity)]; linarith
  · show 16 / γ ^ 2 < 8
    rw [div_lt_iff₀ (by positivity)]; linarith

/-! ## Inwards and outwards -/

/-- Read a curve of the half-plane backwards and exchange the ends `0`, `∞` of the chart. An involution on curves. -/
def turnEnds (c : Curve) : Curve := c.rev.map exchange

/-- The filling of a bead, read inwards in the inward chart: `A_D` of the report. -/
def readIn (p : Dec hWin 1) : Curve := turnEnds (p.2 0)

/-- **The critical chord of an inward filling `A`**: "project to its inward closing access by erasing intervals of constant chordal capacity".
The projection is unique (the clock is fixed by the domains, the curve by the values off the flats). -/
def chordOf (A : Curve) : Curve := Classical.epsilon fun b => A.projectsTo half pole b

/-- The bead with its critical chord instead of its filling; the chord still runs inwards, from `∞` to `0` of the outward chart. -/
def chorded (r : RawChain (Dec hWin 1)) : RawChain (Dec hWin 1) := r.map fun p => (p.1, fun _ => (chordOf (readIn p)).map exchange)

/-! ## The beads of the actual future half -/

/-- The open future half at the time `a`; its components are the beads. The word is `SkB.openHalf`. -/
abbrev openHalf (c : Contour) (a : ℝ) : Region := SkB.openHalf c a .right

/-- `Z(a + ·) - Z(a)`. The ancestor-free set `F` of the text is `ancFree (incrZ Z a)`. -/
def incrZ (Z : ℝ → ℝ × ℝ) (a : ℝ) (u : ℝ≥0) : ℝ × ℝ := Z (a + u) - Z a

/-- **The curve in the closed bead `D`, in quantum time, in the inward chart.** This is `SkB.BeadLift` (outward chart `F ∘ exchange`, outward curve
`exchange ∘ β`) with the ends of the chart exchanged. `F` is the inward chart with its boundary values; `β` lifts `u ↦ η(a + u)`, `o ≤ u ≤ e`, to the
closed half-plane of the chart, and is constant before `o` and after `e`; `[o,e]` is the closed traversal interval of the bead. -/
structure BeadPath (γ : ℝ) (h : PlaneField) (c : Contour) (a : ℝ) (D : Region) (p : Dec hWin 1) (F : SphereMap) (o e : ℝ≥0)
    (β : ℝ → Sph) : Prop where
  bead : SkB.BeadLift γ h c a .right D p (F ∘ exchange) (exchange ∘ β)
  times : SkB.beadTimes c a .right D = Icc (o : ℝ) e
  lt : o < e
  chart : ChordChart F D (pt (c.η (a + e))) (pt (c.η (a + o)))
  cont : Continuous β
  before : ∀ u ≤ (o : ℝ), β u = pole
  after : ∀ u, (e : ℝ) ≤ u → β u = pt 0
  inside : range β = closure half
  lift : ∀ u ∈ Icc (o : ℝ) e, F (β u) = pt (c.η (a + u))
  fill : readIn p = Curve.ofFun fun s => β (e - s * (e - o))

/-- The chord of the bead `p` in the inward chart. -/
abbrev inChord (p : Dec hWin 1) : Curve := chordOf (readIn p)

/-- **One component `V` of the chord `Γ` with its rooted filling.** `φ` is the chart of the closed component, the root at `∞`; the block of the
filling `A` in `V` is the rooted filling of side `s` of a field `u` in this chart. -/
structure IsSwallowed (K : ℝ) (Γ A : Curve) (V : Region) (s : Side) (φ : SphereMap) (u : HField) : Prop where
  face : V ∈ Γ.faces
  born : ∃ t, Γ.born V t ∧ Γ.run t = φ pole
  jordan : JordanDisk V
  chart : Extended φ half V
  inj : InjOn φ (closure half)
  block : A.singleBlock V
  filled : A.inBlock V = (rootFill K s u).map φ
  start : (A.inBlock V).start = φ pole
  finish : (A.inBlock V).finish = φ pole

/-- What is left at the outward time `u` of the closed bead with curve `β`, seen from the opening: the component of the complement of
`β([u,e])` at `pole`. It replaces `U_t` of the text (docs/reading/sections-25-26.md, G2). -/
def leftOver (β : ℝ → Sph) (u : ℝ) : Region := activeRegion half pole (β '' Ici u)

/-- The chord `Γ` up to the birth of `V` goes round `V` as the side `s` says: clockwise for `left`, counterclockwise for `right`. Without the
guard `SeesTwo` of `Turns`. -/
def GoesAs (s : Side) (Γ : Curve) (V : Region) (φ : SphereMap) : Prop :=
  ∃ t, Γ.born V t ∧ s.select (GoesCw (Γ.part 0 t) φ) (GoesCcw (Γ.part 0 t) φ)

/-! ## The half as a splice: the model -/

/-- The wedge of weight `2 - k/2` and, independent of it, one auxiliary field for each bead. -/
def modelLaw (γ : ℝ) : Measure (RawChain HField × (ℕ → HField)) := (rawWedge γ (midW γ)).prod (Measure.infinitePi fun _ : ℕ => noise γ)

instance (γ : ℝ) : IsProbabilityMeasure (modelLaw γ) := by unfold modelLaw; infer_instance

/-- The wedge with the filling `pairedFill` in each bead, put into the outward chart. -/
def modelHalf (γ : ℝ) (q : RawChain HField × (ℕ → HField)) : RawChain (Dec hWin 1) :=
  attach (q.1, fun n _ => turnEnds (pairedFill (bigK γ) (q.2 n)))

/-- The critical chords of the model. -/
def modelChords (γ : ℝ) (q : RawChain HField × (ℕ → HField)) : ℕ → Curve :=
  fun n => graphPath (bigK γ) (criticalPair (bigK γ)) (q.2 n)

/-- The component of the point `w` in the bead `n` of the model. -/
def modelComp (γ : ℝ) (q : RawChain HField × (ℕ → HField)) (n : ℕ) (w : ℂ) : Fusion :=
  fusedAt (bigK γ) (criticalPair (bigK γ)) (q.2 n) w

/-- **"Given the wedge and `Γ`, the insertions are independent rooted fillings; their kernels use only the root and a side, both determined by
the directed chord."** `c` are the chords, `L` the conditional law of the auxiliary fields, `z` a dense list of points, `s n i` the side of the
component of `z i` in the bead `n`. The insertion is `rootFill K side unsigned` in the chart `d.chart` (`IsSwallowed.filled`). -/
def KernelBySide (γ : ℝ) (z : SeedList) (c : ℕ → Curve) (L : Measure (RawChain HField × (ℕ → HField))) : Prop :=
  ∃ s : ℕ → ℕ → Side,
    (∀ᵐ q ∂L, ∀ n i, (modelComp γ q n (z i)).side = s n i ∧ (modelComp γ q n (z i)).cell = (c n).offCell (z i) ∧
      ∃ t, (c n).born ((c n).offCell (z i)) t ∧ (c n).part 0 t = (modelComp γ q n (z i)).past) ∧
    (∀ n i, HasLawOn L (fun q => (modelComp γ q n (z i)).unsigned) ((s n i).rootLaw (bigK γ))) ∧
    ∀ (m : ℕ) (l : Fin m → ℕ × ℕ), Function.Injective (fun j => ((l j).1, (c (l j).1).offCell (z (l j).2))) →
      iIndepFun (fun j q => (modelComp γ q (l j).1 (z (l j).2)).unsigned) L

end MoT.Sk25
