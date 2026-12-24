import MoT.ForItems
import MoT.S28C3

/-!
# Items 1.14 to 1.17 with all clauses of the paper

1.14 with the definition itself; 1.15 for every embedding, with one Borel map; 1.16 and 1.17 with the gluing of the forests to the walls and with the
statement that the pieces are all components.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.For

variable {γ : ℝ}

open MoT.Sk28

/-- **Item 1.14 with the definition itself.** The path of the line is the `K/4`-stable process with upward jumps; given the path the disks are independent
quantum disks with the jumps as perimeters; the marks of a disk are independent uniform points of its boundary length; the forested wedges are images
under measurable maps. Then: the surface determines its parts, and left and right placement have one law. -/
theorem item1_14 (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) :
    (∀ s, Lev.IsPosStable (4 / γ ^ 2) 1 (fun t (F : Forest γ s) => F.path t) (forestLaw γ s) ∧
      Lev.CondIndepMarks (forestLaw γ s) (MeasurableSpace.comap Forest.path MeasurableSpace.pi) (fun F => Lev.jumps F.path)
        (fun r F => F.disk r) (fun r F => rootedAt γ (Lev.jump F.path r))) ∧
    (∀ l : ℝ, 0 < l → ∀ F : Bead γ → ℝ≥0∞, Measurable F → ∫⁻ h, F (Bead.of γ h) ∂diskAt γ 2 l =
      ∫⁻ h, (ENNReal.ofReal l)⁻¹ ^ 2 * ∫⁻ b, ∫⁻ a, F (Bead.of γ (chg γ hWin (S33P1.markChart a b) h)) ∂qLen γ h ∂qLen γ h ∂diskAt γ 2 l) ∧
    (∀ s, Measurable (forested : Chain (Bead γ) × Forest γ s → FSurf γ)) ∧
    Measurable (doubly : Chain (Bead γ) × Forest γ .left × Forest γ .right → FSurf γ) ∧
    (∀ s, Recovers (forestLaw γ s) lineSurf id) ∧
    (∀ W, 0 < W → (∀ s, Recovers ((wedge γ W).prod (forestLaw γ s)) forested id) ∧
      Recovers ((wedge γ W).prod ((forestLaw γ .left).prod (forestLaw γ .right))) doubly id) ∧
    HasLawOn (forestLaw γ .left) lineSurf ((forestLaw γ .right).map lineSurf) :=
  ⟨fun _ => ⟨MoT.S27FO.path_isPosStable hγ, MoT.S27FO.disk_condIndep hγ⟩, fun l hl F hF => MoT.Sk24t.thm24_5 hγ hl F hF, fun _ => measurable_forested, measurable_doubly,
    For.item1_14 γ hγ⟩

/-- **Item 1.15 for every probability space and every embedding.** `m` is any random list of decorated beads whose chain of decorated surfaces has the
law of the wedge with its critical chords. The two forests are welded into it, they are independent forested lines, and one Borel map `B`, chosen before
the space, gives back the wedge with its chords from the two surfaces. -/
theorem item1_15_every (hγ : γ ∈ Ioo (√2) 2) :
    ∃ B : FSurf γ × FSurf γ → Chain (DBead γ 1), Measurable B ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (m : Ω → RawChain (Dec hWin 1)),
        HasLawOn P (fun ω => beads γ (m ω)) ((critWedge γ).map (beads γ)) →
          (∀ᵐ ω ∂P, IsWelded γ (outwards (m ω)) (forestsOf γ (outwards (m ω)))) ∧
          HasLawOn P (fun ω => (forestsOf γ (outwards (m ω)) .left, forestsOf γ (outwards (m ω)) .right)) ((forestLaw γ .left).prod (forestLaw γ .right)) ∧
          ∀ᵐ ω ∂P, B (lineSurf (forestsOf γ (outwards (m ω)) .left), lineSurf (forestsOf γ (outwards (m ω)) .right)) = beads γ (m ω) := by
  obtain ⟨A, B, hA, hB, hl, H⟩ := middle_forests hγ
  have ht := measurable_chainMap (measurable_turn γ)
  refine ⟨chainMap (turn γ) ∘ B, ht.comp hB, fun P _ m hm => ?_⟩
  have e : ((critWedge γ).map (beads γ)).map (chainMap (turn γ)) = (critOut γ).map (beads γ) := by
    rw [← (critOut_eq hγ).2, Measure.map_map ht (measurable_beads γ 1), Measure.map_map (ht.comp (measurable_beads γ 1)) measurable_outwards]
    congr 1; funext r
    show chainMap (turn γ) (beads γ (outwards r)) = beads γ r
    rw [chainMap_turn, outwards_outwards]
  have h1 : HasLawOn P (fun ω => beads γ (outwards (m ω))) ((critOut γ).map (beads γ)) := by
    have := Zip.HasLawOn.trans' hm ⟨ht.aemeasurable, e⟩
    simpa only [chainMap_turn] using this
  have h2 := H P (fun ω => outwards (m ω)) h1
  have h3 := Zip.HasLawOn.trans' h1 hl
  have h4 : (fun ω => A (beads γ (outwards (m ω)))) =ᵐ[P] fun ω => (forestsOf γ (outwards (m ω)) .left, forestsOf γ (outwards (m ω)) .right) :=
    h2.mono fun ω h => h.read.symm
  refine ⟨h2.mono fun ω h => h.welded, ⟨h3.1.congr h4, by rw [← Measure.map_congr h4]; exact h3.2⟩, h2.mono fun ω h => ?_⟩
  show chainMap (turn γ) (B _) = _
  rw [h.back, chainMap_turn, outwards_outwards]

/-- **Item 1.16, all components.** Every component of the complement of the curve is outside on the left, or outside on the right, or inside exactly one
piece between the walls; the exterior lists are the outside components. -/
theorem item1_16_all (γ ρ₁ ρ₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂,
      (∀ s U, Outer c s U ↔ ∃ p, IsPiece half (extWalls s fun _ => c) p ∧ p.U = U) ∧
      ∀ U, IsComp (half \ c.trace) U →
        (Outer c .left U ∨ Outer c .right U ∨ ∃ p, IsPiece half (wall c) p ∧ U ⊆ p.U) ∧ ¬ (Outer c .left U ∧ Outer c .right U) ∧
        ∀ p, IsPiece half (wall c) p → U ⊆ p.U → (∀ s, ¬ Outer c s U) ∧ ∀ p', IsPiece half (wall c) p' → U ⊆ p'.U → p'.U = p.U :=
  (MoT.S28C3.components γ ρ₁ ρ₂ hγ h₁ h₂).mono fun _ h => ⟨h.1, h.2.1⟩

/-- **Item 1.17, all components.** The walls come from one lift of the curve, and every component of their complement is a piece of the middle or of the
rest. -/
theorem item1_17_all {W : ℝ} (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W) : ∀ᵐ q ∂counterCone γ W,
    (∃ ℓ v, S28K1.OneLift (q.2 0) ℓ v) ∧
    ∀ U, IsComp (planeRegion \ ((coneWall (q.2 0) .left).trace ∪ (coneWall (q.2 0) .right).trace)) U →
      (∃ p, IsPiece planeRegion (coneWall (q.2 0)) p ∧ p.U = U) ∨
        ∃ p, IsPiece (planeRegion \ (q.2 0).trace) (fun t => coneWall (q.2 0) t.opp) p ∧ p.U = U :=
  (ae_cone_curve hγ hW (S28K1.banks_and_middle γ W hγ hW).1).mono fun _ h => ⟨h.cover, h.mid_or_rest⟩

/-- **Item 1.16 with all clauses of the paper.** The two walls exist; the pieces are all components; the lists of the pieces exist; the three parts are
independent wedges of the weights `W₁`, `W₃`, `W₂`; the beaded ranges. For `γ > √2`: the curve in the middle is the gluing of its two forests; the
banks of the exteriors are matched by length with the lines of the forests, so the full sides are forested wedges; they are independent; together they
determine the wedge with its curve. -/
theorem item1_16 (γ ρ₁ ρ₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    (∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂, ∀ s, ∃! w, IsWall c s w) ∧
    (∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂,
      (∀ s U, Outer c s U ↔ ∃ p, IsPiece half (extWalls s fun _ => c) p ∧ p.U = U) ∧
      ∀ U, IsComp (half \ c.trace) U →
        (Outer c .left U ∨ Outer c .right U ∨ ∃ p, IsPiece half (wall c) p ∧ U ⊆ p.U) ∧ ¬ (Outer c .left U ∧ Outer c .right U) ∧
        ∀ p, IsPiece half (wall c) p → U ⊆ p.U → (∀ s, ¬ Outer c s U) ∧ ∀ p', IsPiece half (wall c) p' → U ⊆ p'.U → p'.U = p.U) ∧
    (∀ᵐ r ∂counterWedge γ ρ₁ ρ₂, (∃ m, IsMiddle γ half midWalls r m) ∧ ∀ s, (∃ d : CutData, d.Of γ half (extWalls s) r) ∧
      ∀ d : CutData, d.Of γ half (extWalls s) r → exterior γ s r = plainBeads γ d.out) ∧
    HasLawOn (counterWedge γ ρ₁ ρ₂) (fun r => (exterior γ .left r, between γ r, exterior γ .right r))
      ((wedge₀ γ (sideW γ ρ₁)).prod ((wedge γ (midW γ)).prod (wedge₀ γ (sideW γ ρ₂)))) ∧
    (∀ ρ, ρ ∈ Ioo (crit (dual (γ ^ 2))) (avoid (dual (γ ^ 2))) ↔ sideW γ ρ ∈ Ioo 0 (γ ^ 2 / 2)) ∧
    (√2 < γ →
      (∀ᵐ r ∂counterWedge γ ρ₁ ρ₂, IsWelded γ (middle γ half midWalls r) (sideForests γ r)) ∧
      (∀ᵐ r ∂counterWedge γ ρ₁ ρ₂, ∀ (d : Side → CutData) (e : CutData), (∀ s, (d s).Of γ half (extWalls s) r) →
        e.Of γ half midWalls r → ∀ s, Matched γ (d s) s.opp e s) ∧
      HasLawOn (counterWedge γ ρ₁ ρ₂)
        (fun r => ((exterior γ .left r, sideForests γ r .left), (exterior γ .right r, sideForests γ r .right)))
        (((wedge₀ γ (sideW γ ρ₁)).prod (forestLaw γ .left)).prod ((wedge₀ γ (sideW γ ρ₂)).prod (forestLaw γ .right))) ∧
      Recovers (counterWedge γ ρ₁ ρ₂) (fun r => (fullSide γ r .left, fullSide γ r .right)) (beads γ)) :=
  ⟨MoT.GEN.ae_wall hγ h₁ h₂, item1_16_all γ ρ₁ ρ₂ hγ h₁ h₂, MoT.Sk28.join_ae_counter_cut hγ h₁ h₂, (For.item1_16 γ ρ₁ ρ₂ hγ h₁ h₂).1, (For.item1_16 γ ρ₁ ρ₂ hγ h₁ h₂).2.1,
    fun h => MoT.Sk28.join28_1_forest γ ρ₁ ρ₂ ⟨h, hγ.2⟩ h₁ h₂⟩

/-- **Item 1.17 with all clauses of the paper.** Walls and pieces exist; the pieces are all components; the curve in the middle is the gluing of its two
forests; the lengths match along the walls; the three surfaces are independent, of the stated laws and weight; they determine the cone with its curve. -/
theorem item1_17 (γ W : ℝ) (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W) :
    (∀ᵐ q ∂counterCone γ W, (∀ s, ∃! w, IsConeWall (q.2 0) s w) ∧ (∃ m, IsMiddle γ planeRegion coneMid (RawChain.single q) m) ∧
      ∃ d : CutData, d.Of γ (planeRegion \ (q.2 0).trace) coneRestWalls (RawChain.single q)) ∧
    (∀ᵐ q ∂counterCone γ W, (∃ ℓ v, S28K1.OneLift (q.2 0) ℓ v) ∧
      ∀ U, IsComp (planeRegion \ ((coneWall (q.2 0) .left).trace ∪ (coneWall (q.2 0) .right).trace)) U →
        (∃ p, IsPiece planeRegion (coneWall (q.2 0)) p ∧ p.U = U) ∨
          ∃ p, IsPiece (planeRegion \ (q.2 0).trace) (fun t => coneWall (q.2 0) t.opp) p ∧ p.U = U) ∧
    (∀ᵐ q ∂counterCone γ W, IsWelded γ (middle γ planeRegion coneMid (RawChain.single q)) (coneForests γ q)) ∧
    (∀ᵐ q ∂counterCone γ W, ∀ d e : CutData,
      d.Of γ (planeRegion \ (q.2 0).trace) coneRestWalls (RawChain.single q) → e.Of γ planeRegion coneMid (RawChain.single q) →
        (midW γ < W → ∀ s, Matched γ d s e s.opp) ∧ (W = midW γ → Matched γ e .left e .right)) ∧
    HasLawOn (counterCone γ W) (fun q => (coneRest γ q, coneForests γ q .left, coneForests γ q .right))
      ((wedge₀ γ (W - midW γ)).prod ((forestLaw γ .left).prod (forestLaw γ .right))) ∧
    W - midW γ = sideW γ (4 * W / γ ^ 2 - 2) ∧
    Recovers (counterCone γ W)
      (fun q => (coneRest γ q, lineSurf (coneForests γ q .left), lineSurf (coneForests γ q .right))) (DSphere.mk γ) :=
  ⟨MoT.Sk28.join_ae_cone_cut hγ hW, item1_17_all hγ hW, (MoT.Sk28.join28_2 γ W hγ hW).1, (MoT.Sk28.join28_2 γ W hγ hW).2.1, For.item1_17 γ W hγ hW⟩

end MoT.Full
