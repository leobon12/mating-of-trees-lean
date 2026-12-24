import MoT.S27OAFDef

/-!
# Lemmas 27.4 and 27.5 with line, roots, times and contour: the words (S27IS)

The text (Lemma 27.4, lines 14585 to 14596) says that the space, presented with its open disks, "determines its line with length coordinate, all circle
roots, the order and time labels of the disks, and the full outer contour". Here are the words to say this of EVERY homeomorphism which realizes the
equality of two such spaces: `Realizes`, `Goes`, `KeepsForest`, `KeepsBackground`; and what almost every sample is: `Typical`, `TypicalRec`.
For Lemma 27.5: `SameLined`, the equality of forested lines with line and roots, contour forgotten.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27IS

open MoT.For MoT.Lev

variable {γ : ℝ} {s s' : Side}

/-! ## Realizations of an equality of beaded surfaces -/

/-- The homeomorphism `Φ` and the bijection `e` of the names of the disks realize the equality `SameBeaded γ A B` of two beaded surfaces: `Φ` keeps the
initial point and maps the open disk `i` conformally onto the open disk `e i`, with `field = field ∘ ψ + Q log |ψ'|`. -/
structure Realizes (γ : ℝ) (A B : Beaded) (Φ : A.X ≃ₜ B.X) (e : A.ι ≃ B.ι) : Prop where
  mark : Φ A.mark = B.mark
  chart : ∀ i, ∃ ψ : ℂ → ℂ, ConfOnto ψ hWin hWin ∧ A.field i = chg γ hWin ψ (B.field (e i)) ∧ ∀ z ∈ points hWin, Φ (A.chart i z) = B.chart (e i) (ψ z)

/-- Two beaded surfaces are the same exactly if some pair `Φ, e` realizes it. -/
theorem sameBeaded_iff {A B : Beaded} : SameBeaded γ A B ↔ ∃ Φ e, Realizes γ A B Φ e :=
  ⟨fun ⟨Φ, e, h1, h2⟩ => ⟨Φ, e, h1, h2⟩, fun ⟨Φ, e, h⟩ => ⟨Φ, e, h.mark, h.chart⟩⟩

/-- The point `p` belongs to the first glued space, and `Φ` maps it to the point `p'` of the second. -/
def Goes {r r' : RawChain HField} {A A' : Forests γ} (Φ : pts γ r A ≃ₜ pts γ r' A') (p p' : Pos) : Prop :=
  ∃ h : p ∈ pts γ r A, (Φ ⟨p, h⟩ : Pos) = p'

/-- The names of the disks of the space "chain `r` with the forests `A`": the beads of `r`, and the disks of the forests by side and contour time. -/
abbrev Name (γ : ℝ) (r : RawChain HField) (A : Forests γ) : Type :=
  {i // (r i).isSome} ⊕ {q : Side × ℝ≥0 // q.2 ∈ (A q.1).elim ∅ fun G => jumps G.path}

/-- **`Φ` carries the forest `F` (of side `s`) to the forest `F'`, with everything the text lists**:
* `record`: the paths are the same, with the same jump times and rooted disks; so the time labels of the disks, hence their order, are the same;
* `line`: the point of the line at length `y` from its initial point goes to the point at length `y`, for every `y ≥ 0`;
* `name`, `disk`: the closed disk of time `v` goes to the closed disk of the same time `v`, by the identity in their (same) chart;
* `root`: the root of the circle of time `v` goes to the root of the circle of time `v`;
* `circle`: the point of this circle at counterclockwise length `u` from the root goes to the point at length `u`;
* `contour`: the point of the outer contour at time `t` goes to the point of the outer contour at time `t`. -/
structure KeepsForest {r r' : RawChain HField} {A A' : Forests γ} (Φ : pts γ r A ≃ₜ pts γ r' A') (e : Name γ r A ≃ Name γ r' A')
    (F F' : Forest γ s) : Prop where
  record : F = F'
  line : ∀ y : ℝ, 0 ≤ y → Goes Φ (linePos γ r F y) (linePos γ r' F' y)
  name : ∀ v ∈ jumps F.path, ∃ h h', e (.inr ⟨(s, v), h⟩) = .inr ⟨(s, v), h'⟩
  disk : ∀ v ∈ jumps F.path, ∀ z : ℂ, 0 ≤ z.im → Goes Φ (diskPt γ r F v (pt z)) (diskPt γ r' F' v (pt z))
  root : ∀ v ∈ jumps F.path, Goes Φ (diskPt γ r F v pole) (diskPt γ r' F' v pole)
  circle : ∀ v ∈ jumps F.path, ∀ u ∈ Icc 0 (jump F.path v),
    Goes Φ (diskPt γ r F v (bdryPt γ (F.disk v).rep u)) (diskPt γ r' F' v (bdryPt γ (F'.disk v).rep u))
  contour : ∀ t : ℝ≥0, Goes Φ (contourPt γ r F t) (contourPt γ r' F' t)

/-- The point of the bank `t` of the chain `r` at length `y` from the initial point. -/
def bankPt (γ : ℝ) (r : RawChain HField) (t : Side) (y : ℝ) : Pos := (0, bankVec γ r t y, fun _ _ => pole)

/-- **`Φ` carries the background chain `r` to the background chain `r'`**:
* `onto`: exactly the points of the closed chain of beads go to points of the closed chain of beads;
* `bead`: the closed bead `i` goes to a closed bead `i'` by a dilation `z ↦ a z` (the only freedom in the chart of a bead: opening `0`, closing `∞`), which
  carries the field to the field;
* `order`: the order of the beads is kept;
* `bank`: on both banks the point at length `y` from the initial point goes to the point at length `y`. -/
structure KeepsBackground {r r' : RawChain HField} {A A' : Forests γ} (Φ : pts γ r A ≃ₜ pts γ r' A') (e : Name γ r A ≃ Name γ r' A') : Prop where
  onto : ∀ x, x.1 ∈ pts γ r (noForest γ) ↔ (Φ x).1 ∈ pts γ r' (noForest γ)
  bead : ∀ i, ∃ i', e (.inl i) = .inl i' ∧ ∃ a : ℝ, 0 < a ∧ fieldAt r i = chg γ hWin (mulChart a) (fieldAt r' i') ∧
    ∀ z : ℂ, 0 ≤ z.im → Goes Φ (beadPt r i (pt z)) (beadPt r' i' (pt (a * z)))
  order : ∀ i j i' j', e (.inl i) = .inl i' → e (.inl j) = .inl j' → (lab r i < lab r j ↔ lab r' i' < lab r' j')
  bank : ∀ (t : Side) (y : ℝ), 0 ≤ y → Goes Φ (bankPt γ r t y) (bankPt γ r' t y)

/-! ## Almost every sample -/

/-- **Typical forests**, what almost every forested line is (`ae_typical`):
* `proper`: a good path with jumps in every interval of times, and a disk of the right boundary length for every jump;
* `stack`, formula (stackorder) of the text: if `r < t` are jumps, then the line coordinate has grown, or the disk of `t` sits on or behind the disk of
  `r`, or both sit on an earlier disk `a`, where `t` has the smaller remaining height;
* `clock`, formula (forestclock): the time `t` is the limit of the normalized numbers of the disks with perimeter above `δ` up to `t`; and the path is
  the compensated sum of its jumps. -/
structure Typical (F : Forest γ s) : Prop where
  proper : Proper F
  stack : S27OA.Stack F.path
  clock : S27OA.Clocked (4 / γ ^ 2) F.path

/-- **Typical forested wedges**: the background has a presentation by a proper chain of beads in which every disk of the forests is attached at an inner
point of the bank of one bead, and the forests (on one bank or on both) are typical. -/
structure TypicalRec (R : Rec γ) : Prop where
  chain : ∃ r, plainBeads γ r = R.1 ∧ ProperChain γ r
  forest : ∀ s G, R.2 s = some G → Typical G
  root : ∀ s G, R.2 s = some G → ∃ r, plainBeads γ r = R.1 ∧ ProperChain γ r ∧ ∀ v ∈ jumps G.path, ∃ i, (r i).isSome ∧
    bankPos γ r s.opp i 0 < ENNReal.ofReal (lineCoord G.path v) ∧ ∃ x, ENNReal.ofReal (lineCoord G.path v) < bankPos γ r s.opp i x

/-! ## Forested lines with line and roots -/

/-- **Equality of forested lines as beaded surfaces with the length line and the circle roots**, the contour forgotten; the two placements (sides) may
differ. Some `Φ, e` realizes the equality of the beaded surfaces, and moreover
* the point of the line at length `y` goes to the point of the line at length `y`, for every `y ≥ 0`;
* the root of every circle goes to the root of the circle of the corresponding disk. -/
def SameLined (F : Forest γ s) (F' : Forest γ s') : Prop :=
  ∃ (Φ : pts γ bare (only s F) ≃ₜ pts γ bare (only s' F')) (e : Name γ bare (only s F) ≃ Name γ bare (only s' F')),
    Realizes γ (glued γ bare (only s F)) (glued γ bare (only s' F')) Φ e ∧
    (∀ y : ℝ, 0 ≤ y → Goes Φ (linePos γ bare F y) (linePos γ bare F' y)) ∧
    ∀ v ∈ jumps F.path, ∃ v' ∈ jumps F'.path, (∃ h h', e (.inr ⟨(s, v), h⟩) = .inr ⟨(s', v'), h'⟩) ∧
      Goes Φ (diskPt γ bare F v pole) (diskPt γ bare F' v' pole)

/-- A forested line of either placement. -/
abbrev AnyForest (γ : ℝ) : Type := (s : Side) × Forest γ s

/-- Two proper forested lines, of any placement, with the same beaded surface, line and roots. The restriction to proper forests has the reason given at
`For.SameSurf`. -/
def SameLinedProper (γ : ℝ) (F F' : AnyForest γ) : Prop := Proper F.2 ∧ Proper F'.2 ∧ SameLined F.2 F'.2

/-- **Forested lines as beaded surfaces with their oriented length line and their circle roots**, contour, times and placement forgotten. As for
`For.FSurf` the σ-algebra consists of the invariant events of records. -/
def LinedSurf (γ : ℝ) : Type := Quot (SameLinedProper γ)

/-- The surface with line and roots of a forested line. -/
def lined (F : Forest γ s) : LinedSurf γ := Quot.mk _ ⟨s, F⟩

/-- The events: the sets of surfaces whose records form an event, for both placements. -/
instance (γ : ℝ) : MeasurableSpace (LinedSurf γ) :=
  ⨅ s : Side, MeasurableSpace.map (lined : Forest γ s → LinedSurf γ) inferInstance

end MoT.S27IS
