import MoT.ForCut

/-!
# The glued space of a forested wedge as a quotient: the words (text, before Definition 1.14, lines 14180 to 14200)

The text glues closed pieces: "identifying the entire line by its length coordinate with that bank of the wedge. This includes all residual bank points
of a thin wedge". Here: the closed background `backSpace`, the closed forest `forestSpace`, their topological sum `Pieces`, the identification `Glue` of
one point of a line with one point of a bank, the equivalence relation `gluing` which it generates, and the quotient `Pasted`.
Nothing here speaks of the glued space `glued` of `ForSurf`; that `Pasted` is this space is the theorem of `S14HS`.

**The point at infinity.** As in "gluings along proper closed embedded rays", the closing end `∞` of the background and the end of each line are not points
of the pieces: the pieces are not compact, the banks and lines are closed rays `[0, ∞)`. The end of a bead which is not the last one is a point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S14HS

open MoT.For

/-- The point at quantum length `y` from the opening on the bank `t` of the background `r`. For a thin wedge this may be a residual point, which lies on
no bead's open bank. Without beads the background is a bare line, and this is its point `y`, for both banks. -/
def bankPt (γ : ℝ) (r : RawChain HField) (t : Side) (y : ℝ) : Pos := ((onBank γ r t y).1, (onBank γ r t y).2, fun _ _ => pole)

/-- **The closed background** alone, without forests: all closed beads, in their order, the closing point of one bead before a further one being kept,
with the residual points, and with both banks. If there are no beads (weight zero) only the banks are left: "a line as both banks". -/
def backSpace (γ : ℝ) (r : RawChain HField) : Set Pos := pts γ r (noForest γ) ∪ {x | ∃ t : Side, ∃ y : ℝ, 0 ≤ y ∧ x = bankPt γ r t y}

/-- **The closed forest** of one side alone, before it is glued to anything: the looptree with its closed disks and its line. Empty if this side has no forest. -/
def forestSpace {γ : ℝ} {s : Side} (F : Option (Forest γ s)) : Set Pos := F.elim ∅ fun G => filled G

/-- **The topological sum of the closed pieces**: the closed background and the closed forests which are present. -/
abbrev Pieces (γ : ℝ) (r : RawChain HField) (F : Forests γ) : Type := ↥(backSpace γ r) ⊕ (Σ s : Side, ↥(forestSpace (F s)))

/-- **One identification**: the point `y ≥ 0` of the line of the forest `G` of side `s`, and the point at quantum length `y` of the bank to which this
forest is glued (`s.opp`: a forest which lies to the left of its contour is on the right bank). -/
inductive Glue (γ : ℝ) (r : RawChain HField) (F : Forests γ) : Pieces γ r F → Pieces γ r F → Prop
  | line (s : Side) (G : Forest γ s) (hG : F s = some G) (y : ℝ) (hy : 0 ≤ y) (p : ↥(forestSpace (F s))) (q : ↥(backSpace γ r))
      (hp : p.1 = linePos γ bare G y) (hq : q.1 = bankPt γ r s.opp y) : Glue γ r F (.inr ⟨s, p⟩) (.inl q)

/-- The equivalence relation `~` on the sum of the closed pieces which the identifications generate. -/
def gluing (γ : ℝ) (r : RawChain HField) (F : Forests γ) : Setoid (Pieces γ r F) := Relation.EqvGen.setoid (Glue γ r F)

/-- **The quotient of the text**: the closed pieces, glued along the lines and banks, with the quotient topology. -/
abbrev Pasted (γ : ℝ) (r : RawChain HField) (F : Forests γ) : Type := Quotient (gluing γ r F)

/-- The point of the quotient given by a point of a closed piece. -/
def paste (γ : ℝ) (r : RawChain HField) (F : Forests γ) (x : Pieces γ r F) : Pasted γ r F := Quotient.mk (gluing γ r F) x

/-- **The natural map** from the closed pieces to the coordinates of the glued space: a point of the background stays; a point of a forest keeps its
projections to the disks, and its projection to the line, a number `y`, is replaced by the place `y` of the bank. -/
def natural (γ : ℝ) (r : RawChain HField) (F : Forests γ) : Pieces γ r F → Pos
  | .inl q => q.1
  | .inr ⟨s, p⟩ => ((onBank γ r s.opp p.1.1).1, (onBank γ r s.opp p.1.1).2, p.1.2.2)

/-- **`φ` is the natural map from the topological sum of the closed pieces onto the glued space**, and it is a quotient map. -/
structure IsPasting (γ : ℝ) (r : RawChain HField) (F : Forests γ) (φ : Pieces γ r F → (glued γ r F).X) : Prop where
  /-- `φ` is the natural map … -/
  coords : ∀ x, (φ x).1 = natural γ r F x
  /-- … so a point of a closed bead goes to this point of the bead in the glued space, … -/
  bead : ∀ (q : ↥(backSpace γ r)) i w, q.1 = beadPt r i w → (φ (.inl q)).1 = beadPt r i w
  /-- … the contour point of time `t` of a forest to the contour point of time `t`, … -/
  contour : ∀ s G (p : ↥(forestSpace (F s))) t, F s = some G → p.1 = contourPt γ bare G t → (φ (.inr ⟨s, p⟩)).1 = contourPt γ r G t
  /-- … and the point `w` of the disk of the jump `v` to the point `w` of this disk. -/
  disk : ∀ s G (p : ↥(forestSpace (F s))) v w, F s = some G → p.1 = diskPt γ bare G v w → (φ (.inr ⟨s, p⟩)).1 = diskPt γ r G v w
  /-- `φ` is continuous … -/
  continuous : Continuous φ
  /-- … and onto. -/
  onto : Function.Surjective φ
  /-- Two points have the same image exactly when they are identified by `~`. -/
  fibres : ∀ x y, φ x = φ y ↔ (gluing γ r F) x y
  /-- `φ` is a quotient map: a set of the glued space is open exactly when its preimage in the sum of the pieces is open. -/
  quotient : IsQuotientMap φ
  /-- "the quotient map from the finite disjoint union is closed … -/
  closed : IsClosedMap φ
  /-- … with finite fibers" -/
  finite : ∀ x, (φ ⁻¹' {x}).Finite

/-- The closed bead `i` alone, in its chart: the closed half-plane, with its closing point `∞` if a further bead follows. -/
def closedBead (r : RawChain HField) (i : ℕ) : Set Sph :=
  {w | (∃ z : ℂ, 0 ≤ z.im ∧ w = pt z) ∨ (w = pole ∧ ∃ j, (r j).isSome ∧ lab r i < lab r j)}

/-- **The glued space `glued γ r F` is the quotient of the text**, lines 14180 to 14193. -/
structure GluedIsQuotient (γ : ℝ) (r : RawChain HField) (F : Forests γ) : Prop where
  /-- (i) There is the natural map `φ` from the sum of the closed pieces onto the glued space. It is a quotient map with the fibres of `~`, and the map
  `Φ` which it induces from the quotient to the glued space (with the topology of the coordinates) is a homeomorphism. -/
  homeo : ∃ φ, IsPasting γ r F φ ∧ ∃ Φ : Pasted γ r F ≃ₜ (glued γ r F).X, ∀ x, Φ (paste γ r F x) = φ x
  /-- (ii) "Consequently the quotient is Hausdorff … -/
  hausdorff : T2Space (Pasted γ r F)
  /-- (iii) … with the original closed pieces embedded": the closed background is embedded in the quotient, with closed image, … -/
  background : IsClosedEmbedding fun q => paste γ r F (.inl q)
  /-- … and so is each closed forest, … -/
  forest : ∀ s, IsClosedEmbedding fun p => paste γ r F (.inr ⟨s, p⟩)
  /-- … each closed bead … -/
  bead : ∀ i, (r i).isSome → ∃ β : ↥(closedBead r i) → Pasted γ r F, IsClosedEmbedding β ∧
    ∀ w : ↥(closedBead r i), ∃ q, q.1 = beadPt r i w ∧ β w = paste γ r F (.inl q)
  /-- … and each closed disk of a forest. -/
  disk : ∀ s G, F s = some G → ∀ v ∈ Lev.jumps G.path, ∃ β : ↥(closure (pt '' {z : ℂ | 0 < z.im})) → Pasted γ r F, IsClosedEmbedding β ∧
    ∀ w : ↥(closure (pt '' {z : ℂ | 0 < z.im})), ∃ p, p.1 = diskPt γ bare G v w ∧ β w = paste γ r F (.inr ⟨s, p⟩)
  /-- "gluings along proper closed embedded rays": each bank is a closed ray `[0, ∞)` in the quotient, embedded by quantum length, and the line of the
  forest which is glued to it is the same ray with the same length. As the ray is closed and embedded, its end `∞` is not a point of the quotient. -/
  ray : ∀ s : Side, ∃ β : ↥(Ici (0 : ℝ)) → Pasted γ r F, IsClosedEmbedding β ∧ ∀ y : ↥(Ici (0 : ℝ)), (∃ q, q.1 = bankPt γ r s.opp y ∧ β y = paste γ r F (.inl q)) ∧
    ∀ G, F s = some G → ∃ p, p.1 = linePos γ bare G y ∧ β y = paste γ r F (.inr ⟨s, p⟩)

end MoT.S14HS
