import MoT.S14LRH
import MoT.S14LRA
import MoT.S14LRF

/-!
# DMS Definition 1.14: left and right decorations are distinguishable almost surely, and related by reflection

Text, lines 14840 to 14848 of `proof.tex`: "In Definition 1.14 fix `γ` and designate the decorated bank or banks. This choice matters. With just one bank the
projection test above recovers the decorated arc on each background disk. Given the opening and closing, conformal orientation distinguishes the two arcs.
Thus left and right decorations are distinguishable almost surely, and related by reflection."

**The words.** `forestedWedge γ W s` is the law of the wedge of weight `W` with an independent forest of side `s` glued to one bank, as a probability measure on
the space `FSurf γ` of forested surfaces (side `.left`: the forest is glued to the right bank; side `.right`: to the left bank). Such a law is the image of the pair
(wedge, forest) under the gluing map `forested`. A point of `FSurf γ` is a class of records: well-formed records have the same class when the glued spaces are
the same (`SameBeaded`: a homeomorphism which keeps the marked point and is, in the charts of the beads and disks, a conformal map of the half-plane under which
the fields correspond by the rule for quantum surfaces). Conformal maps keep the orientation. The side is written in a record, but not in its class.

| clause | theorem |
|---|---|
| distinguishable: a Borel set of surfaces | `distinguishable` |
| distinguishable: the two laws are mutually singular | `mutuallySingular` |
| distinguishable: the space tells the side | `space_tells_side` |
| reflection: of records and of their laws | `reflection_of_records` |
| reflection: well defined on surfaces, and it exchanges the laws | `reflection` |
| reflection: one map for both sides | `reflection_exchanges` |
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S14LR

open MoT.For MoT.S13X

variable {γ W : ℝ}

/-- **DMS Definition 1.14: "left and right decorations are distinguishable almost surely".**

Let `√2 < γ < 2` and let the weight `W` be positive (thin or thick wedge). There is a Borel set `A` of forested surfaces such that a wedge with a forest of side
left lies in `A` with probability one, and a wedge with a forest of side right lies in `A` with probability zero. So the surface tells which bank carries the forest.

The weight must be positive: for `W = 0` there is no background, and the forested lines of the two sides have the same law as surfaces (clause 5 of `item_1_14`). -/
theorem distinguishable (hγ : γ ∈ Ioo (√2) 2) (hW : 0 < W) :
    ∃ A : Set (FSurf γ), MeasurableSet A ∧ forestedWedge γ W .left A = 1 ∧ forestedWedge γ W .right A = 0 := by
  obtain ⟨A, hA, h1, h2⟩ := exists_set hγ hW
  refine ⟨A, hA, (prob_compl_eq_zero_iff hA).1 ?_, ?_⟩
  · unfold forestedWedge
    rw [wedge₀_pos hW, Measure.map_apply measurable_forested hA.compl]
    exact ae_iff.1 h1
  · unfold forestedWedge
    rw [Measure.map_apply measurable_forested hA, show forested ⁻¹' A = (∅ : Set (Chain (Bead γ) × Forest γ .right)) from
      eq_empty_iff_forall_notMem.2 h2, measure_empty]

/-- **DMS Definition 1.14, distinguishable, second form**: the laws of the left and of the right forested wedge of weight `W > 0` are mutually singular. -/
theorem mutuallySingular (hγ : γ ∈ Ioo (√2) 2) (hW : 0 < W) : forestedWedge γ W .left ⟂ₘ forestedWedge γ W .right := by
  obtain ⟨A, hA, h1, h2⟩ := distinguishable hγ hW
  exact ⟨Aᶜ, hA.compl, (prob_compl_eq_zero_iff hA).2 h1, by rwa [compl_compl]⟩

/-- **DMS Definition 1.14, distinguishable, third form: the space tells the side** ("conformal orientation distinguishes the two arcs").

Almost surely, the space of a wedge of weight `W > 0` with a forest of side `s` is not the space of any chain of beads `c` with any forest `G` of the other side:
there is no homeomorphism of the glued spaces which keeps the marked point and is conformal, orientation included, in the charts. Only well-formed `(c, G)` are
considered, that is chains and forests with the regularity which almost all have. -/
theorem space_tells_side (hγ : γ ∈ Ioo (√2) 2) (hW : 0 < W) (s : Side) :
    ∀ᵐ q ∂(wedge γ W).prod (forestLaw γ s), ∀ (c : Chain (Bead γ)) (G : Forest γ s.opp), WellFormed (c, only s.opp G) →
      ¬ SameRec γ (q.1, only s q.2) (c, only s.opp G) := other_side hγ hW s

/-- **DMS Definition 1.14: "related by reflection", on records.**

The reflection `z ↦ -conj z` of a record (`mirrorRec`): each bead of the background and each disk of the forest is reflected, the path of the forest stays, and the
forest goes to the other bank. For `√2 < γ < 2`, every weight `W ≥ 0` and each side `s`:

1. the reflection takes the law of the independent pair (wedge, forest of side `s`) to the law of the independent pair (wedge, forest of the other side);
2. almost surely the surface of the reflected record is the mirror image of the surface of the record (`IsReflection`): the space glued from the record, with each
   chart `z ↦ x(z)` replaced by `z ↦ x(-conj z)` and each field reflected, is the space glued from the reflected record. -/
theorem reflection_of_records (hγ : γ ∈ Ioo (√2) 2) (hW : 0 ≤ W) (s : Side) :
    HasLawOn ((wedge₀ γ W).prod (forestLaw γ s)) (mirrorRec γ s) ((wedge₀ γ W).prod (forestLaw γ s.opp)) ∧
    ∀ᵐ q ∂(wedge₀ γ W).prod (forestLaw γ s), IsReflection γ (forested q) (forested (mirrorRec γ s q)) :=
  ⟨law_mirror hγ hW s, ae_reflection hγ hW s⟩

/-- **DMS Definition 1.14: "left and right decorations are … related by reflection".**

`IsReflection γ x y` says that `y` is the mirror image of the surface `x` under `z ↦ -conj z`. For `√2 < γ < 2`, every weight `W ≥ 0` and each side `s`:

1. the mirror image is well defined on surfaces: `x` has at most one, whatever record of `x` is used;
2. reflecting twice gives the surface back;
3. there is a Borel map `m` of surfaces which takes the law of the forested wedge of side `s` to that of the other side, and `m` is the reflection:
   almost surely `m x` is the mirror image of the forested wedge `x`. -/
theorem reflection (hγ : γ ∈ Ioo (√2) 2) (hW : 0 ≤ W) (s : Side) :
    (∀ x y y' : FSurf γ, IsReflection γ x y → IsReflection γ x y' → y = y') ∧
    (∀ x y : FSurf γ, IsReflection γ x y → IsReflection γ y x) ∧
    ∃ m : FSurf γ → FSurf γ, Measurable m ∧ HasLawOn (forestedWedge γ W s) m (forestedWedge γ W s.opp) ∧
      ∀ᵐ q ∂(wedge₀ γ W).prod (forestLaw γ s), IsReflection γ (forested q) (m (forested q)) := by
  obtain ⟨m, hm, h1, h2⟩ := exists_map hγ hW s
  exact ⟨fun _ _ _ => IsReflection.unique, fun _ _ => IsReflection.symm, m, hm, h1, by
    filter_upwards [h2, ae_reflection hγ hW s] with q k1 k2; rwa [k1]⟩

/-- **DMS Definition 1.14, reflection, one map for both sides.** For a positive weight there is one Borel map `m` of surfaces which exchanges the laws of the left and
of the right forested wedge, and which is almost surely, under both laws, the reflection `z ↦ -conj z`. -/
theorem reflection_exchanges (hγ : γ ∈ Ioo (√2) 2) (hW : 0 < W) : ∃ m : FSurf γ → FSurf γ, Measurable m ∧
    HasLawOn (forestedWedge γ W .left) m (forestedWedge γ W .right) ∧ HasLawOn (forestedWedge γ W .right) m (forestedWedge γ W .left) ∧
    ∀ s, ∀ᵐ q ∂(wedge γ W).prod (forestLaw γ s), IsReflection γ (forested q) (m (forested q)) := by
  obtain ⟨-, -, m₁, hm₁, h1, k1⟩ := reflection hγ hW.le .left
  obtain ⟨-, -, m₂, hm₂, h2, k2⟩ := reflection hγ hW.le .right
  obtain ⟨A, hA, a1, a2⟩ := exists_set hγ hW
  have hm : Measurable fun x => if x ∈ A then m₁ x else m₂ x := Measurable.ite hA hm₁ hm₂
  rw [wedge₀_pos hW] at k1 k2
  have e1 : (fun x => if x ∈ A then m₁ x else m₂ x) =ᵐ[forestedWedge γ W .left] m₁ := by
    unfold forestedWedge
    rw [wedge₀_pos hW]
    have h : ∀ᵐ x ∂((wedge γ W).prod (forestLaw γ .left)).map forested, x ∈ A := (ae_map_iff measurable_forested.aemeasurable hA).2 a1
    exact h.mono fun x hx => ite_eq_left hx
  have e2 : (fun x => if x ∈ A then m₁ x else m₂ x) =ᵐ[forestedWedge γ W .right] m₂ := by
    unfold forestedWedge
    rw [wedge₀_pos hW]
    have h : ∀ᵐ x ∂((wedge γ W).prod (forestLaw γ .right)).map forested, x ∈ Aᶜ :=
      (ae_map_iff measurable_forested.aemeasurable hA.compl).2 (.of_forall a2)
    exact h.mono fun x hx => ite_eq_right hx
  refine ⟨_, hm, ⟨hm.aemeasurable, (Measure.map_congr e1).trans h1.2⟩, ⟨hm.aemeasurable, (Measure.map_congr e2).trans h2.2⟩, fun s => ?_⟩
  cases s
  · filter_upwards [a1, k1] with q h3 h4; rw [ite_eq_left h3]; exact h4
  · filter_upwards [k2] with q h4; rw [ite_eq_right (a2 q)]; exact h4

end MoT.S14LR
