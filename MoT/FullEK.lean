import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.Lib.N9_3_OneLaunch
import IGBlueprint.S17Reversal
import IGBlueprint.S53Dual
import MoT.S28K1Def

/-!
# Items 1.16 and 1.17 for every embedding: the statements (FULLB, part 3)

`WedgeParts`, `ConeParts`: all clauses of the items for one random decorated wedge (one cone with its curve) on any probability space, with a map `B` which
gives back the surface. `CounterWedgeAny`, `CounterConeAny`: one Borel `B`, chosen before the space, serves all embeddings with an independent curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.For

/-- The two walls of one curve exist and are unique; every component of the complement of the curve is outside on the left, or outside on the right, or
inside exactly one piece between the walls; the exterior pieces are the outside components. -/
def WallsAll (c : Curve) : Prop :=
  (∀ s, ∃! w, IsWall c s w) ∧ (∀ s U, Outer c s U ↔ ∃ p, IsPiece half (extWalls s fun _ => c) p ∧ p.U = U) ∧
  ∀ U, IsComp (half \ c.trace) U →
    (Outer c .left U ∨ Outer c .right U ∨ ∃ p, IsPiece half (wall c) p ∧ U ⊆ p.U) ∧ ¬ (Outer c .left U ∧ Outer c .right U) ∧
    ∀ p, IsPiece half (wall c) p → U ⊆ p.U → (∀ s, ¬ Outer c s U) ∧ ∀ p', IsPiece half (wall c) p' → U ⊆ p'.U → p'.U = p.U

/-- **All clauses of 1.16** for a random wedge `m` with its curves, on any space, in any embedding. -/
structure WedgeParts (γ ρ₁ ρ₂ : ℝ) (B : FSurf γ × FSurf γ → Chain (DBead γ 1)) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (m : Ω → RawChain (Dec hWin 1)) : Prop where
  /-- walls and components, in every bead -/
  walls : ∀ᵐ ω ∂P, ∀ i l h c, m ω i = some (l, h, c) → WallsAll (c 0)
  /-- the middle and the exteriors exist as lists of pieces, and the exterior does not depend on the list -/
  lists : ∀ᵐ ω ∂P, (∃ r, IsMiddle γ half midWalls (m ω) r) ∧ ∀ s, (∃ d : CutData, d.Of γ half (extWalls s) (m ω)) ∧
    ∀ d : CutData, d.Of γ half (extWalls s) (m ω) → exterior γ s (m ω) = plainBeads γ d.out
  /-- three independent wedges -/
  law : HasLawOn P (fun ω => (exterior γ .left (m ω), between γ (m ω), exterior γ .right (m ω)))
    ((wedge₀ γ (sideW γ ρ₁)).prod ((wedge γ (midW γ)).prod (wedge₀ γ (sideW γ ρ₂))))
  /-- the curve in the middle is the gluing of its two forests -/
  welded : √2 < γ → ∀ᵐ ω ∂P, IsWelded γ (middle γ half midWalls (m ω)) (sideForests γ (m ω))
  /-- the forests are glued to the exteriors by length -/
  matched : √2 < γ → ∀ᵐ ω ∂P, ∀ (d : Side → CutData) (e : CutData), (∀ s, (d s).Of γ half (extWalls s) (m ω)) →
    e.Of γ half midWalls (m ω) → ∀ s, Matched γ (d s) s.opp e s
  /-- the full sides are independent forested wedges -/
  sides : √2 < γ → HasLawOn P
    (fun ω => ((exterior γ .left (m ω), sideForests γ (m ω) .left), (exterior γ .right (m ω), sideForests γ (m ω) .right)))
    (((wedge₀ γ (sideW γ ρ₁)).prod (forestLaw γ .left)).prod ((wedge₀ γ (sideW γ ρ₂)).prod (forestLaw γ .right)))
  /-- the full sides, as surfaces, give back the wedge with its curves -/
  back : √2 < γ → ∀ᵐ ω ∂P, B (fullSide γ (m ω) .left, fullSide γ (m ω) .right) = beads γ (m ω)

/-- **Item 1.16 for every embedding, the statement.** `X` is any random list of fields whose chain of surfaces is the wedge of weight `W₁ + w + W₂`, in
whatever charts; the curves `c` are independent of it, of law `SLE_K(ρ₁;ρ₂)`. One Borel map `B`, chosen before the space. -/
def CounterWedgeAny (γ ρ₁ ρ₂ : ℝ) : Prop :=
  ∃ B : FSurf γ × FSurf γ → Chain (DBead γ 1), Measurable B ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → RawChain HField) (c : Ω → ℕ → Fin 1 → Curve),
      HasLawOn P (fun ω => plainBeads γ (X ω)) (wedge γ (sideW γ ρ₁ + midW γ + sideW γ ρ₂)) →
      HasLawOn P (fun ω => (X ω, c ω))
        ((P.map X).prod (Measure.infinitePi fun _ : ℕ => oneCurve (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂))) →
      WedgeParts γ ρ₁ ρ₂ B P fun ω => attach (X ω, c ω)

/-- The same with the weaker hypothesis: the chain of decorated surfaces has the right law (fields and curves may be moved together in each bead). -/
def CounterWedgeChain (γ ρ₁ ρ₂ : ℝ) : Prop :=
  ∃ B : FSurf γ × FSurf γ → Chain (DBead γ 1), Measurable B ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (m : Ω → RawChain (Dec hWin 1)),
      HasLawOn P (fun ω => beads γ (m ω)) ((counterWedge γ ρ₁ ρ₂).map (beads γ)) → WedgeParts γ ρ₁ ρ₂ B P m

/-- **All clauses of 1.17** for a random cone `q` with its curve, on any space, in any embedding. -/
structure ConeParts (γ W : ℝ) (B : Chain (Bead γ) × FSurf γ × FSurf γ → DSphere γ 1) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (q : Ω → Dec ⊤ 1) : Prop where
  lists : ∀ᵐ ω ∂P, (∀ s, ∃! w, IsConeWall ((q ω).2 0) s w) ∧ (∃ m, IsMiddle γ planeRegion coneMid (RawChain.single (q ω)) m) ∧
    ∃ d : CutData, d.Of γ (planeRegion \ ((q ω).2 0).trace) coneRestWalls (RawChain.single (q ω))
  /-- the walls come from one lift, and the pieces are all components of their complement -/
  all : ∀ᵐ ω ∂P, (∃ ℓ v, S28K1.OneLift ((q ω).2 0) ℓ v) ∧
    ∀ U, IsComp (planeRegion \ ((coneWall ((q ω).2 0) .left).trace ∪ (coneWall ((q ω).2 0) .right).trace)) U →
      (∃ p, IsPiece planeRegion (coneWall ((q ω).2 0)) p ∧ p.U = U) ∨
        ∃ p, IsPiece (planeRegion \ ((q ω).2 0).trace) (fun t => coneWall ((q ω).2 0) t.opp) p ∧ p.U = U
  welded : ∀ᵐ ω ∂P, IsWelded γ (middle γ planeRegion coneMid (RawChain.single (q ω))) (coneForests γ (q ω))
  matched : ∀ᵐ ω ∂P, ∀ d e : CutData,
    d.Of γ (planeRegion \ ((q ω).2 0).trace) coneRestWalls (RawChain.single (q ω)) → e.Of γ planeRegion coneMid (RawChain.single (q ω)) →
      (midW γ < W → ∀ s, Matched γ d s e s.opp) ∧ (W = midW γ → Matched γ e .left e .right)
  law : HasLawOn P (fun ω => (coneRest γ (q ω), coneForests γ (q ω) .left, coneForests γ (q ω) .right))
    ((wedge₀ γ (W - midW γ)).prod ((forestLaw γ .left).prod (forestLaw γ .right)))
  back : ∀ᵐ ω ∂P, B (coneRest γ (q ω), lineSurf (coneForests γ (q ω) .left), lineSurf (coneForests γ (q ω) .right)) = DSphere.mk γ (q ω)

/-- **Item 1.17 for every embedding, the statement.** `h` is any random field whose surface is the cone of weight `W`; the curve is independent of the
field. One Borel map `B`, chosen before the space. -/
def CounterConeAny (γ W : ℝ) : Prop :=
  ∃ B : Chain (Bead γ) × FSurf γ × FSurf γ → DSphere γ 1, Measurable B ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → PlaneField) (c : Ω → Fin 1 → Curve),
      HasLawOn P (fun ω => DSphere.mk γ (h ω, (Fin.elim0 : Fin 0 → Curve))) (cone γ W) →
      HasLawOn P (fun ω => (h ω, c ω)) ((P.map h).prod (oneCurve (wpTrace (dual (γ ^ 2)) (4 * W / γ ^ 2 - 2) 0))) →
      ConeParts γ W B P fun ω => (h ω, c ω)

end MoT.Full
