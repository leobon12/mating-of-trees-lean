import MoT.ForCut

/-!
# Numbers 27.3, 27.4, 27.5, 27.6, 28.1, 28.2 of the text, and DMS 1.14 to 1.17

"Determines" (`Recovers`) is stated for the surfaces, on which contour, time and order are forgotten .
Every number of the text has the body `sorry`; the four items of DMS follow from them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.For

/-! ## Section 27 -/

/-- **Proposition 27.3.** For `2 < k < 4` the critical chords cut the wedge of weight `2 - k/2` into two forested lines.
1. Almost surely there is exactly one pair of forested lines, in natural time, whose gluing at equal times is the closed wedge with its
   outward chord, topology included; the banks are the two lines by length, the disks are the components with their fields.
2. The two are independent and have the law of the forested line: `L` on the left, `R` on the right of the *outward* chord.
3. Wedge and directed chord, as a surface, determine both records (no inserted loops). -/
theorem prop27_3 (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) :
    (∀ᵐ r ∂critWedge γ, ∃! F, IsWelded γ (outwards r) F) ∧
    HasLawOn (critWedge γ) (fun r => (forestsOf γ (outwards r) .left, forestsOf γ (outwards r) .right))
      ((forestLaw γ .left).prod (forestLaw γ .right)) ∧
    Recovers (critWedge γ) (beads γ) (fun r => (forestsOf γ (outwards r) .left, forestsOf γ (outwards r) .right)) := by
  sorry

/-- **Lemma 27.4**, forested line: the surface determines the record, that is the line with its length, the roots, the order and the
times of the disks, the contour. -/
theorem lemma27_4 (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) (s : Side) : Recovers (forestLaw γ s) lineSurf id := by
  sorry

/-- **Lemma 27.4**, singly forested wedge of positive weight: the surface determines the background wedge and the forest. -/
theorem lemma27_4_wedge (γ W : ℝ) (hγ : γ ∈ Ioo (√2) 2) (hW : 0 < W) (s : Side) :
    Recovers ((wedge γ W).prod (forestLaw γ s)) forested id := by
  sorry

/-- **Lemma 27.4**, doubly forested wedge of positive weight. At weight zero this is false: "Identifying them along a bare ray and
forgetting the designation would allow an exchange of the forests". -/
theorem lemma27_4_double (γ W : ℝ) (hγ : γ ∈ Ioo (√2) 2) (hW : 0 < W) :
    Recovers ((wedge γ W).prod ((forestLaw γ .left).prod (forestLaw γ .right))) doubly id := by
  sorry

/-- **Lemma 27.5**, surface part (stable part: `Lev.lemma_27_5_stable`): the two placements of the disks give the same law of the
beaded surface. -/
theorem lemma27_5 (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) :
    AEMeasurable lineSurf (forestLaw γ .right) ∧
      HasLawOn (forestLaw γ .left) lineSurf ((forestLaw γ .right).map lineSurf) := by
  sorry

/-- **Theorem 27.6**, second part (the first is 27.3): the two designated surfaces determine wedge and directed chord. An unordered pair
would not do (text, "Two losses of information"). -/
theorem thm27_6 (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) :
    Recovers (critWedge γ)
      (fun r => (lineSurf (forestsOf γ (outwards r) .left), lineSurf (forestsOf γ (outwards r) .right))) (beads γ) := by
  sorry

/-! ## Section 28 -/

/-- **Theorem 28.1**, first part, for all `0 < k < 4` and `ρ_i ≥ K/2 - 4`: exterior on the left, region between the outer boundaries,
exterior on the right are independent wedges of weights `W_1, 2 - k/2, W_2`. Weight zero: no open component. -/
theorem thm28_1 (γ ρ₁ ρ₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    HasLawOn (counterWedge γ ρ₁ ρ₂) (fun r => (exterior γ .left r, between γ r, exterior γ .right r))
      ((wedge₀ γ (sideW γ ρ₁)).prod ((wedge γ (midW γ)).prod (wedge₀ γ (sideW γ ρ₂)))) := by
  sorry

/-- **Theorem 28.1**, second part, for `2 < k < 4`.
1. In the region between the walls the curve is the gluing of its two forests at equal times.
2. The bank of the exterior of side `s` and the line of the forest of side `s` (which is the bank `s` of the middle) are matched by
   length on the wall `s`.
3. So the full sides are forested wedges of weights `W_1, W_2`, and they are independent: the law of the records.
4. The two full sides, as surfaces, determine the entire decorated wedge. -/
theorem thm28_1_forest (γ ρ₁ ρ₂ : ℝ) (hγ : γ ∈ Ioo (√2) 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    (∀ᵐ r ∂counterWedge γ ρ₁ ρ₂, IsWelded γ (middle γ half midWalls r) (sideForests γ r)) ∧
    (∀ᵐ r ∂counterWedge γ ρ₁ ρ₂, ∀ (d : Side → CutData) (e : CutData), (∀ s, (d s).Of γ half (extWalls s) r) →
      e.Of γ half midWalls r → ∀ s, Matched γ (d s) s.opp e s) ∧
    HasLawOn (counterWedge γ ρ₁ ρ₂)
      (fun r => ((exterior γ .left r, sideForests γ r .left), (exterior γ .right r, sideForests γ r .right)))
      (((wedge₀ γ (sideW γ ρ₁)).prod (forestLaw γ .left)).prod ((wedge₀ γ (sideW γ ρ₂)).prod (forestLaw γ .right))) ∧
    Recovers (counterWedge γ ρ₁ ρ₂) (fun r => (fullSide γ r .left, fullSide γ r .right)) (beads γ) := by
  sorry

/-- **Theorem 28.2.** For `2 < k < 4` and `W ≥ 2 - k/2` cut the cone of weight `W` by an independent whole-plane `SLE_K(4W/k - 2)`.
1. In the occupied region of one lift the curve is the gluing of the two surrounded forests at equal times.
2. Lengths match along both walls; for `W = 2 - k/2` the two lines are matched to one another.
3. The surrounded components on the two sides and the remaining background are independent: two forested lines and the wedge of weight
   `W - (2 - k/2)`, nothing open at equality.
4. The three surfaces determine the cone with its curve, modulo rotation and dilation. -/
theorem thm28_2 (γ W : ℝ) (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W) :
    (∀ᵐ q ∂counterCone γ W, IsWelded γ (middle γ planeRegion coneMid (RawChain.single q)) (coneForests γ q)) ∧
    (∀ᵐ q ∂counterCone γ W, ∀ d e : CutData,
      d.Of γ (planeRegion \ (q.2 0).trace) coneRestWalls (RawChain.single q) → e.Of γ planeRegion coneMid (RawChain.single q) →
        (midW γ < W → ∀ s, Matched γ d s e s.opp) ∧ (W = midW γ → Matched γ e .left e .right)) ∧
    HasLawOn (counterCone γ W) (fun q => (coneRest γ q, coneForests γ q .left, coneForests γ q .right))
      ((wedge₀ γ (W - midW γ)).prod ((forestLaw γ .left).prod (forestLaw γ .right))) ∧
    Recovers (counterCone γ W)
      (fun q => (coneRest γ q, lineSurf (coneForests γ q .left), lineSurf (coneForests γ q .right))) (DSphere.mk γ) := by
  sorry

/-! ## The items of DMS -/

/-- **DMS 1.14.** The definitions are `forestLaw`, `forestedWedge`, `doublyForestedWedge`; the only parameter is the weight. What the
item needs to be a definition: the surface determines its parts, and left and right placement have one law. -/
theorem item1_14 (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) :
    (∀ s, Recovers (forestLaw γ s) lineSurf id) ∧
    (∀ W, 0 < W → (∀ s, Recovers ((wedge γ W).prod (forestLaw γ s)) forested id) ∧
      Recovers ((wedge γ W).prod ((forestLaw γ .left).prod (forestLaw γ .right))) doubly id) ∧
    HasLawOn (forestLaw γ .left) lineSurf ((forestLaw γ .right).map lineSurf) :=
  ⟨lemma27_4 γ hγ, fun W hW => ⟨lemma27_4_wedge γ W hγ hW, lemma27_4_double γ W hγ hW⟩, (lemma27_5 γ hγ).2⟩

/-- **DMS 1.15**, for `4 < K < 8` (source line 884; false at `K = 8`). -/
theorem item1_15 (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) :
    (∀ᵐ r ∂critWedge γ, IsWelded γ (outwards r) (forestsOf γ (outwards r))) ∧
    HasLawOn (critWedge γ) (fun r => (forestsOf γ (outwards r) .left, forestsOf γ (outwards r) .right))
      ((forestLaw γ .left).prod (forestLaw γ .right)) ∧
    Recovers (critWedge γ)
      (fun r => (lineSurf (forestsOf γ (outwards r) .left), lineSurf (forestsOf γ (outwards r) .right))) (beads γ) := by
  refine ⟨?_, (prop27_3 γ hγ).2.1, thm27_6 γ hγ⟩
  filter_upwards [(prop27_3 γ hγ).1] with r ⟨F, hF, hu⟩
  rw [forestsOf_eq hF hu]; exact hF

/-- `W_i ≥ 0`, and `0 < W_i < k/2` (a thin wedge) exactly for `K/2 - 4 < ρ_i < K/2 - 2`. -/
theorem sideW_range {γ ρ : ℝ} (hγ : 0 < γ) :
    (0 ≤ sideW γ ρ ↔ crit (dual (γ ^ 2)) ≤ ρ) ∧ (0 < sideW γ ρ ↔ crit (dual (γ ^ 2)) < ρ) ∧
      (sideW γ ρ < γ ^ 2 / 2 ↔ ρ < avoid (dual (γ ^ 2))) := by
  have h : 0 < γ ^ 2 := by positivity
  have h1 : sideW γ ρ = γ ^ 2 / 4 * (ρ - crit (dual (γ ^ 2))) := by
    unfold sideW crit dual; field_simp; ring
  have h2 : sideW γ ρ - γ ^ 2 / 2 = γ ^ 2 / 4 * (ρ - avoid (dual (γ ^ 2))) := by
    unfold sideW avoid dual; field_simp; ring
  have h4 : 0 < γ ^ 2 / 4 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, mul_nonneg_iff_of_pos_left h4, sub_nonneg]
  · rw [h1, mul_pos_iff_of_pos_left h4, sub_pos]
  · rw [← sub_neg, h2, ← sub_neg (b := avoid _)]
    exact ⟨fun h => by by_contra h'; exact absurd h (not_lt.2 (mul_nonneg h4.le (not_lt.1 h'))), mul_neg_of_pos_of_neg h4⟩

/-- **DMS 1.16**, corrected: the test in the parenthesis for `ρ₂` concerns `W_2`, not `W_3`. -/
theorem item1_16 (γ ρ₁ ρ₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    HasLawOn (counterWedge γ ρ₁ ρ₂) (fun r => (exterior γ .left r, between γ r, exterior γ .right r))
      ((wedge₀ γ (sideW γ ρ₁)).prod ((wedge γ (midW γ)).prod (wedge₀ γ (sideW γ ρ₂)))) ∧
    (∀ ρ, ρ ∈ Ioo (crit (dual (γ ^ 2))) (avoid (dual (γ ^ 2))) ↔ sideW γ ρ ∈ Ioo 0 (γ ^ 2 / 2)) ∧
    (√2 < γ →
      HasLawOn (counterWedge γ ρ₁ ρ₂)
        (fun r => ((exterior γ .left r, sideForests γ r .left), (exterior γ .right r, sideForests γ r .right)))
        (((wedge₀ γ (sideW γ ρ₁)).prod (forestLaw γ .left)).prod ((wedge₀ γ (sideW γ ρ₂)).prod (forestLaw γ .right))) ∧
      Recovers (counterWedge γ ρ₁ ρ₂) (fun r => (fullSide γ r .left, fullSide γ r .right)) (beads γ)) :=
  ⟨thm28_1 γ ρ₁ ρ₂ hγ h₁ h₂, fun _ => and_congr (sideW_range hγ.1).2.1.symm (sideW_range hγ.1).2.2.symm,
    fun h => (thm28_1_forest γ ρ₁ ρ₂ ⟨h, hγ.2⟩ h₁ h₂).2.2⟩

/-- **DMS 1.17**, with the end point `W = 2 - k/2`. -/
theorem item1_17 (γ W : ℝ) (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W) :
    HasLawOn (counterCone γ W) (fun q => (coneRest γ q, coneForests γ q .left, coneForests γ q .right))
      ((wedge₀ γ (W - midW γ)).prod ((forestLaw γ .left).prod (forestLaw γ .right))) ∧
    W - midW γ = sideW γ (4 * W / γ ^ 2 - 2) ∧
    Recovers (counterCone γ W)
      (fun q => (coneRest γ q, lineSurf (coneForests γ q .left), lineSurf (coneForests γ q .right))) (DSphere.mk γ) := by
  refine ⟨(thm28_2 γ W hγ hW).2.2.1, ?_, (thm28_2 γ W hγ hW).2.2.2⟩
  have : γ ≠ 0 := ((Real.sqrt_nonneg 2).trans_lt hγ.1).ne'
  unfold midW sideW; field_simp; ring

end MoT.For
