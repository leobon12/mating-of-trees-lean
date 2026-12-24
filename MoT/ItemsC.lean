import MoT.FullEQ
import MoT.FullEU

/-!
# Duplantier, Miller, Sheffield, "Liouville quantum gravity as a mating of trees", Section 1: items 1.14 to 1.17

The words are explained in the table of `Items.lean`. Throughout `k = γ²`, `κ' = 16/γ²` (`dual (γ ^ 2)`), so
`crit (dual (γ ^ 2)) = κ'/2 - 4` and `avoid (dual (γ ^ 2)) = κ'/2 - 2`; `midW γ = 2 - γ²/2`, `sideW γ ρ = γ² - 2 + γ²ρ/4`. The range
`√2 < γ < 2` is `4 < κ' < 8`. The side `.left` of a curve is its left side when it is directed from `0` to `∞`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Items

open MoT.For

/-- **Definition 1.14 (forested wedges).** Let `√2 < γ < 2`. A forested line is a `κ'/4`-stable looptree attached to a ray, with an independent
quantum disk of the right boundary length in each loop, glued with a uniform rotation. A forested wedge of weight `W > 0` is a quantum wedge
of weight `W` with the line of an independent forested line glued to its left or to its right side; a doubly forested wedge has two
independent forested lines, one on each side.

*In Lean:* `forestLaw γ s` is the law of the record of a forested line which lies on the side `s` of its contour: the path `F.path` and, for
each jump `r`, the disk `F.disk r` with one marked boundary point.
1. The path is the stable process with `E e^{-λ X_t} = e^{t λ^{κ'/4}}` (`κ'/4 = 4/γ²`), which has upward jumps only. Given the path, the
   disks at the jumps are independent, each a quantum disk whose boundary length is the size of the jump.
2. The rotation is uniform: in a quantum disk of boundary length `l` the two marked points are independent and uniform with respect to
   boundary length. (Choose both marks `a`, `b` anew in this way: the law stays the same; `markChart a b` moves `0, ∞` to `a, b`.)
3. The definition: a forested wedge is the image of the independent pair (wedge, forest) under the gluing map `forested`; a doubly forested
   wedge is that of the independent triple under `doubly`. The forest of side `s` is glued to the opposite bank of the wedge: that of side
   `.left` to the right bank, that of side `.right` to the left bank. The only parameter is `W`.
4. The surface, in which contour and natural time are forgotten, almost surely determines its parts, by Borel maps: a forested line its
   record, a forested wedge the wedge and the forest, a doubly forested wedge the wedge and both forests.
5. The forested lines for the two sides have the same law as surfaces.

*Difference from the paper.* Clauses 4 and 5 are not in the paper. They show that the definition does not depend on the auxiliary data. -/
theorem item_1_14 (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) :
    (∀ s, Lev.IsPosStable (4 / γ ^ 2) 1 (fun t (F : Forest γ s) => F.path t) (forestLaw γ s) ∧
      Lev.CondIndepMarks (forestLaw γ s) (MeasurableSpace.comap Forest.path MeasurableSpace.pi) (fun F => Lev.jumps F.path)
        (fun r F => F.disk r) (fun r F => rootedAt γ (Lev.jump F.path r))) ∧
    (∀ l : ℝ, 0 < l → ∀ F : Bead γ → ℝ≥0∞, Measurable F → ∫⁻ h, F (Bead.of γ h) ∂diskAt γ 2 l =
      ∫⁻ h, (ENNReal.ofReal l)⁻¹ ^ 2 * ∫⁻ b, ∫⁻ a, F (Bead.of γ (chg γ hWin (S33P1.markChart a b) h)) ∂qLen γ h ∂qLen γ h ∂diskAt γ 2 l) ∧
    (∀ W, 0 < W → (∀ s, HasLawOn ((wedge γ W).prod (forestLaw γ s)) forested (forestedWedge γ W s)) ∧
      HasLawOn ((wedge γ W).prod ((forestLaw γ .left).prod (forestLaw γ .right))) doubly (doublyForestedWedge γ W)) ∧
    ((∀ s, Recovers (forestLaw γ s) lineSurf id) ∧
      ∀ W, 0 < W → (∀ s, Recovers ((wedge γ W).prod (forestLaw γ s)) forested id) ∧
        Recovers ((wedge γ W).prod ((forestLaw γ .left).prod (forestLaw γ .right))) doubly id) ∧
    HasLawOn (forestLaw γ .left) lineSurf ((forestLaw γ .right).map lineSurf) :=
  have ⟨a, b, m, m', c, d, e⟩ := Full.item1_14 γ hγ
  have w {W : ℝ} (hW : 0 < W) : wedge₀ γ W = wedge γ W := ite_eq_right hW.ne'
  ⟨a, b, fun W hW => ⟨fun s => ⟨(m s).aemeasurable, by unfold forestedWedge; rw [w hW]⟩, m'.aemeasurable, by unfold doublyForestedWedge; rw [w hW]⟩, ⟨c, d⟩, e⟩

/-- **Theorem 1.15.** Let `√2 < γ < 2`. Take a quantum wedge of weight `2 - γ²/2` and in each bead an independent `SLE_{κ'}(κ'/2-4; κ'/2-4)`
from `∞` to `0`. These curves divide the wedge into two independent forested lines, whose boundaries are identified with one another
according to natural time. The two forested lines almost surely determine the wedge and the curves.

*In Lean:* `m` is a random list of beads, each a field with a curve. The hypothesis is that the decorated surface has the law of the wedge
with these curves (`critWedge`); so the embedding is arbitrary. `outwards` reverses the curves, `forestsOf` are the two forests which the
reversed curves cut out. There is one Borel map `B`, chosen before the probability space, with:
1. Almost surely the wedge with its curves is the gluing of the two forests at equal natural times (`IsWelded`). It is homeomorphic to this
   quotient; the disks are the components of the complement of the curves, each once; the common contour is the curve.
2. The two forests are independent and have the laws of forested lines.
3. `B` gives back the wedge with its curves from the two forested lines, as surfaces.

*Difference from the paper.* The range is `4 < κ' < 8`; at `κ' = 8` the statement would be false. The two forested lines are given as an
ordered pair, left and right; the unordered pair does not determine the curve. -/
theorem item_1_15 (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) :
    ∃ B : FSurf γ × FSurf γ → Chain (DBead γ 1), Measurable B ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (m : Ω → RawChain (Dec hWin 1)),
        HasLawOn P (fun ω => beads γ (m ω)) ((critWedge γ).map (beads γ)) →
          (∀ᵐ ω ∂P, IsWelded γ (outwards (m ω)) (forestsOf γ (outwards (m ω)))) ∧
          HasLawOn P (fun ω => (forestsOf γ (outwards (m ω)) .left, forestsOf γ (outwards (m ω)) .right)) ((forestLaw γ .left).prod (forestLaw γ .right)) ∧
          ∀ᵐ ω ∂P, B (lineSurf (forestsOf γ (outwards (m ω)) .left), lineSurf (forestsOf γ (outwards (m ω)) .right)) = beads γ (m ω) :=
  Full.item1_15_every hγ

/-- **Theorem 1.16.** Let `0 < γ < 2` and `ρ₁, ρ₂ ≥ κ'/2 - 4`. Put `W_i = γ² - 2 + γ²ρ_i/4 ≥ 0` and `W = W₁ + W₂ + 2 - γ²/2`. Take a quantum
wedge of weight `W` and an independent `SLE_{κ'}(ρ₁; ρ₂)` from `0` to `∞`, in a thin wedge one in each bead. The surface `𝒲₁` to the left of
the curve, the surface `𝒲₃` between its left and right boundary, and the surface `𝒲₂` to its right are independent quantum wedges of weights
`W₁`, `2 - γ²/2`, `W₂`. If `γ > √2`, then `𝒲₁` with the components which the curve surrounds on its left, and `𝒲₂` with those which it
surrounds on its right, are independent forested wedges of weights `W₁`, `W₂`, and together they almost surely determine the wedge and the
curve.

*In Lean:* `X` is the wedge (any embedding), `c` are the curves; `m` is the wedge with its curves. There is one Borel map `B`, chosen before
the probability space, with:
1. In every bead, almost surely: the curve has exactly one left and one right outer boundary (`IsWall`); the exterior pieces of each side
   are the components outside the curve on this side; every component of the complement of the curve is outside on the left, or outside on
   the right, or inside exactly one piece between the two boundaries.
2. Almost surely the lists of the pieces of the three surfaces exist, and `exterior` does not depend on the choice of the list.
3. The product law of `(𝒲₁, 𝒲₃, 𝒲₂)`.
4. For `γ > √2`: (a) between its boundaries the curve is the gluing of its two forests at equal natural times; (b) the bank of each exterior
   is glued to the line of the forest of its side by quantum length; (c) (exterior, forest) of the left and of the right are independent,
   with the laws of wedge and independent forested line; so the full sides are forested wedges; (d) `B` gives back the wedge with its curves
   from the two full sides.

The last clause of the theorem says for which `ρ` the exterior is thin (beaded): `0 < W_i < γ²/2` exactly if `κ'/2 - 4 < ρ_i < κ'/2 - 2`.

*Difference from the paper.* The paper writes in parentheses that the condition on `ρ₂` makes `𝒲₃` beaded; it is `𝒲₂`. If `W_i = 0` nothing
is outside on this side: `wedge₀ γ 0` is the empty chain, and the forested wedge is the bare forested line. "Determine" refers to the
ordered pair (left, right). -/
theorem item_1_16 (γ ρ₁ ρ₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    (∃ B : FSurf γ × FSurf γ → Chain (DBead γ 1), Measurable B ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → RawChain HField) (c : Ω → ℕ → Fin 1 → Curve),
      HasLawOn P (fun ω => plainBeads γ (X ω)) (wedge γ (sideW γ ρ₁ + midW γ + sideW γ ρ₂)) →
      HasLawOn P (fun ω => (X ω, c ω)) ((P.map X).prod (Measure.infinitePi fun _ : ℕ => oneCurve (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂))) →
      let m := fun ω => attach (X ω, c ω)
      (∀ᵐ ω ∂P, ∀ i l h c, m ω i = some (l, h, c) → (∀ s, ∃! w, IsWall (c 0) s w) ∧
        (∀ s U, Outer (c 0) s U ↔ ∃ p, IsPiece half (extWalls s fun _ => c 0) p ∧ p.U = U) ∧
        ∀ U, IsComp (half \ (c 0).trace) U →
          (Outer (c 0) .left U ∨ Outer (c 0) .right U ∨ ∃ p, IsPiece half (wall (c 0)) p ∧ U ⊆ p.U) ∧ ¬ (Outer (c 0) .left U ∧ Outer (c 0) .right U) ∧
          ∀ p, IsPiece half (wall (c 0)) p → U ⊆ p.U → (∀ s, ¬ Outer (c 0) s U) ∧ ∀ p', IsPiece half (wall (c 0)) p' → U ⊆ p'.U → p'.U = p.U) ∧
      (∀ᵐ ω ∂P, (∃ r, IsMiddle γ half midWalls (m ω) r) ∧ ∀ s, (∃ d : CutData, d.Of γ half (extWalls s) (m ω)) ∧
        ∀ d : CutData, d.Of γ half (extWalls s) (m ω) → exterior γ s (m ω) = plainBeads γ d.out) ∧
      HasLawOn P (fun ω => (exterior γ .left (m ω), between γ (m ω), exterior γ .right (m ω)))
        ((wedge₀ γ (sideW γ ρ₁)).prod ((wedge γ (midW γ)).prod (wedge₀ γ (sideW γ ρ₂)))) ∧
      (√2 < γ →
        (∀ᵐ ω ∂P, IsWelded γ (middle γ half midWalls (m ω)) (sideForests γ (m ω))) ∧
        (∀ᵐ ω ∂P, ∀ (d : Side → CutData) (e : CutData), (∀ s, (d s).Of γ half (extWalls s) (m ω)) → e.Of γ half midWalls (m ω) →
          ∀ s, Matched γ (d s) s.opp e s) ∧
        HasLawOn P (fun ω => ((exterior γ .left (m ω), sideForests γ (m ω) .left), (exterior γ .right (m ω), sideForests γ (m ω) .right)))
          (((wedge₀ γ (sideW γ ρ₁)).prod (forestLaw γ .left)).prod ((wedge₀ γ (sideW γ ρ₂)).prod (forestLaw γ .right))) ∧
        ∀ᵐ ω ∂P, B (fullSide γ (m ω) .left, fullSide γ (m ω) .right) = beads γ (m ω))) ∧
    ∀ ρ, ρ ∈ Ioo (crit (dual (γ ^ 2))) (avoid (dual (γ ^ 2))) ↔ sideW γ ρ ∈ Ioo 0 (γ ^ 2 / 2) :=
  have ⟨B, hB, H⟩ := Full.item1_16_any γ ρ₁ ρ₂ hγ h₁ h₂
  ⟨⟨B, hB, fun P _ X c hX hc => have h := H P X c hX hc
    ⟨h.walls, h.lists, h.law, fun r => ⟨h.welded r, h.matched r, h.sides r, h.back r⟩⟩⟩, (Full.item1_16 γ ρ₁ ρ₂ hγ h₁ h₂).2.2.2.2.1⟩

/-- **Theorem 1.17.** Let `√2 < γ < 2` and `W ≥ 2 - γ²/2`. Take a quantum cone of weight `W` and an independent whole-plane `SLE_{κ'}(ρ)` from
`0`, `ρ = 4W/γ² - 2`. Lift the curve to the universal cover of `ℂ ∖ {0}`. The components which it surrounds on its left, and those which it
surrounds on its right, form two forested lines `𝒲₁`, `𝒲₂`. The remaining components form a quantum wedge `𝒲₃` of weight
`W - (2 - γ²/2) = γ² - 2 + γ²ρ/4`. The three are independent, and together they almost surely determine the cone and the curve.

*In Lean:* `h` is the cone (any embedding), `c` the curve, `q` the cone with its curve. There is one Borel map `B`, chosen before the
probability space, with:
1. Almost surely the lift has exactly one left and one right outer boundary, with images `coneWall` in the plane (`IsConeWall`); the lists
   of the pieces between the two boundaries and of the remaining pieces exist.
2. The two boundaries come from one lift, and every component of the complement of their images is a piece between them or one of the
   remaining pieces.
3. Between the boundaries the curve is the gluing of its two forests at equal natural times.
4. The pieces fit together by quantum length: if `W > 2 - γ²/2`, each bank of `𝒲₃` is glued to the line of the forest which faces it; if
   `W = 2 - γ²/2`, the lines of the two forests are glued to one another.
5. `𝒲₃` and the two forests are independent, with the laws of the wedge of weight `W - (2 - γ²/2)` and of forested lines.
6. `B` gives back the cone with its curve, up to `z ↦ a z`, `a ≠ 0`, from the three surfaces.

The last clause is the formula for the weight of `𝒲₃` in terms of `ρ`.

*Difference from the paper.* At the end point `W = 2 - γ²/2` nothing remains: `𝒲₃` is the empty chain. "Determine" refers to the ordered
triple. -/
theorem item_1_17 (γ W : ℝ) (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W) :
    (∃ B : Chain (Bead γ) × FSurf γ × FSurf γ → DSphere γ 1, Measurable B ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → PlaneField) (c : Ω → Fin 1 → Curve),
      HasLawOn P (fun ω => DSphere.mk γ (h ω, (Fin.elim0 : Fin 0 → Curve))) (cone γ W) →
      HasLawOn P (fun ω => (h ω, c ω)) ((P.map h).prod (oneCurve (wpTrace (dual (γ ^ 2)) (4 * W / γ ^ 2 - 2) 0))) →
      let q : Ω → Dec ⊤ 1 := fun ω => (h ω, c ω)
      (∀ᵐ ω ∂P, (∀ s, ∃! w, IsConeWall (c ω 0) s w) ∧ (∃ m, IsMiddle γ planeRegion coneMid (RawChain.single (q ω)) m) ∧
        ∃ d : CutData, d.Of γ (planeRegion \ (c ω 0).trace) coneRestWalls (RawChain.single (q ω))) ∧
      (∀ᵐ ω ∂P, (∃ ℓ v, S28K1.OneLift (c ω 0) ℓ v) ∧
        ∀ U, IsComp (planeRegion \ ((coneWall (c ω 0) .left).trace ∪ (coneWall (c ω 0) .right).trace)) U →
          (∃ p, IsPiece planeRegion (coneWall (c ω 0)) p ∧ p.U = U) ∨
            ∃ p, IsPiece (planeRegion \ (c ω 0).trace) (fun t => coneWall (c ω 0) t.opp) p ∧ p.U = U) ∧
      (∀ᵐ ω ∂P, IsWelded γ (middle γ planeRegion coneMid (RawChain.single (q ω))) (coneForests γ (q ω))) ∧
      (∀ᵐ ω ∂P, ∀ d e : CutData, d.Of γ (planeRegion \ (c ω 0).trace) coneRestWalls (RawChain.single (q ω)) →
        e.Of γ planeRegion coneMid (RawChain.single (q ω)) →
          (midW γ < W → ∀ s, Matched γ d s e s.opp) ∧ (W = midW γ → Matched γ e .left e .right)) ∧
      HasLawOn P (fun ω => (coneRest γ (q ω), coneForests γ (q ω) .left, coneForests γ (q ω) .right))
        ((wedge₀ γ (W - midW γ)).prod ((forestLaw γ .left).prod (forestLaw γ .right))) ∧
      ∀ᵐ ω ∂P, B (coneRest γ (q ω), lineSurf (coneForests γ (q ω) .left), lineSurf (coneForests γ (q ω) .right)) = DSphere.mk γ (q ω)) ∧
    W - midW γ = sideW γ (4 * W / γ ^ 2 - 2) :=
  have ⟨B, hB, H⟩ := Full.item1_17_any γ W hγ hW
  ⟨⟨B, hB, fun P _ h c hh hc => have a := H P h c hh hc
    ⟨a.lists, a.all, a.welded, a.matched, a.law, a.back⟩⟩, (Full.item1_17 γ W hγ hW).2.2.2.2.2.1⟩

end MoT.Items
