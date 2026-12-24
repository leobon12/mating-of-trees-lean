import MoT.Sk28JoinA
import MoT.ForItemsDef
import MoT.S28C5
import MoT.Sk28JoinDef

/-!
# Section 28, the join: Theorems 28.1 and 28.2, from 28.C4, 28.C5, 28.K2, 28.J1, 28.J2 and 27.3, 27.4, 27.6

Also three obligations of `ForOpen`: `GEN.ae_wall`, `Sk28.join_ae_counter_cut`, `Sk28.join_ae_cone_cut`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk28

open MoT.For

variable {γ : ℝ}

/-! ## Reading background and forest from a full side -/

/-- 27.4 for a forested wedge of weight `W ≥ 0`: at weight zero it is the statement on the line. -/
theorem read_side (hγ : γ ∈ Ioo (√2) 2) {W : ℝ} (hW : 0 ≤ W) (s : Side) :
    Recovers ((wedge₀ γ W).prod (forestLaw γ s)) (forested (γ := γ) (s := s)) id := by
  rcases hW.eq_or_lt with rfl | hW
  · obtain ⟨-, g, hg, h⟩ := MoT.Sk27.join27_4 γ hγ s
    refine ⟨measurable_forested.aemeasurable, fun x => (default, g x), measurable_const.prodMk hg, ?_⟩
    have h1 : ∀ᵐ q ∂(wedge₀ γ 0).prod (forestLaw γ s), q.1 = default := by
      have : ∀ᵐ q ∂wedge₀ γ 0, q = default := by
        rw [wedge₀_zero]; exact (ae_dirac_iff (measurableSet_default γ)).2 rfl
      exact Measure.quasiMeasurePreserving_fst.ae this
    have h2 : ∀ᵐ q ∂(wedge₀ γ 0).prod (forestLaw γ s), g (lineSurf q.2) = q.2 := Measure.quasiMeasurePreserving_snd.ae h
    filter_upwards [h1, h2] with q e1 e2
    refine Prod.ext e1.symm ?_
    show g (forested q) = q.2
    have : forested q = lineSurf q.2 := by unfold forested lineSurf; rw [e1]
    rw [this, e2]
  · have : wedge₀ γ W = wedge γ W := ite_eq_right hW.ne'
    rw [this]; exact MoT.Sk27.join27_4_wedge γ W hγ hW s

/-! ## 28.1, second half -/

/-- **28.1, second half**, the statement `For.thm28_1_forest`. -/
theorem join28_1_forest : ∀ (γ ρ₁ ρ₂ : ℝ) (hγ : γ ∈ Ioo (√2) 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂),
    (∀ᵐ r ∂counterWedge γ ρ₁ ρ₂, IsWelded γ (middle γ half midWalls r) (sideForests γ r)) ∧
    (∀ᵐ r ∂counterWedge γ ρ₁ ρ₂, ∀ (d : Side → CutData) (e : CutData), (∀ s, (d s).Of γ half (extWalls s) r) →
      e.Of γ half midWalls r → ∀ s, Matched γ (d s) s.opp e s) ∧
    HasLawOn (counterWedge γ ρ₁ ρ₂)
      (fun r => ((exterior γ .left r, sideForests γ r .left), (exterior γ .right r, sideForests γ r .right)))
      (((wedge₀ γ (sideW γ ρ₁)).prod (forestLaw γ .left)).prod ((wedge₀ γ (sideW γ ρ₂)).prod (forestLaw γ .right))) ∧
    Recovers (counterWedge γ ρ₁ ρ₂) (fun r => (fullSide γ r .left, fullSide γ r .right)) (beads γ) := by
  intro γ ρ₁ ρ₂ hγ h₁ h₂
  have h0 := gt_of_range hγ
  obtain ⟨c1, -, c3, -⟩ := MoT.S28C4.n28_C4 γ ρ₁ ρ₂ h0 h₁ h₂
  obtain ⟨-, E, hE, c5⟩ := MoT.S28C5.three_chains_determine γ ρ₁ ρ₂ h0 h₁ h₂
  obtain ⟨A, B, hA, hB, hAl, hm⟩ := middle_forests hγ
  have hmid : HasLawOn (counterWedge γ ρ₁ ρ₂) (fun r => beads γ (mid γ r)) ((critOut γ).map (beads γ)) :=
    Zip.HasLawOn.trans' c1 (g := fun x => x.2.1) ⟨(measurable_fst.comp measurable_snd).aemeasurable, by
      show Measure.map (Prod.fst ∘ Prod.snd) _ = _
      rw [← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod,
        measure_univ, one_smul]⟩
  have hcut := hm (counterWedge γ ρ₁ ρ₂) (mid γ) hmid
  -- the law of the records
  let G : Chain (Bead γ) × Chain (DBead γ 1) × Chain (Bead γ) →
      (Chain (Bead γ) × Forest γ .left) × Chain (Bead γ) × Forest γ .right := fun x => ((x.1, (A x.2.1).1), (x.2.2, (A x.2.1).2))
  have hG : Measurable G := by
    have h1 : Measurable fun x : Chain (Bead γ) × Chain (DBead γ 1) × Chain (Bead γ) => A x.2.1 :=
      hA.comp (measurable_fst.comp measurable_snd)
    exact (measurable_fst.prodMk (measurable_fst.comp h1)).prodMk ((measurable_snd.comp measurable_snd).prodMk (measurable_snd.comp h1))
  have hGl : ((wedge₀ γ (sideW γ ρ₁)).prod (((critOut γ).map (beads γ)).prod (wedge₀ γ (sideW γ ρ₂)))).map G =
      ((wedge₀ γ (sideW γ ρ₁)).prod (forestLaw γ .left)).prod ((wedge₀ γ (sideW γ ρ₂)).prod (forestLaw γ .right)) := by
    let S : Chain (Bead γ) × (Forest γ .left × Forest γ .right) × Chain (Bead γ) →
        (Chain (Bead γ) × Forest γ .left) × Chain (Bead γ) × Forest γ .right := fun x => ((x.1, x.2.1.1), (x.2.2, x.2.1.2))
    have hS : Measurable S := (measurable_fst.prodMk (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
      ((measurable_snd.comp measurable_snd).prodMk (measurable_snd.comp (measurable_fst.comp measurable_snd)))
    have e1 : G = S ∘ Prod.map id (Prod.map A id) := rfl
    rw [e1, ← Measure.map_map hS (measurable_id.prodMap (hA.prodMap measurable_id)),
      ← Measure.map_prod_map _ _ measurable_id (hA.prodMap measurable_id), ← Measure.map_prod_map _ _ hA measurable_id,
      Measure.map_id, Measure.map_id, hAl.2]
    exact map_rearrange _ _ _ _
  have hGe : (fun r => G (exterior γ .left r, beads γ (mid γ r), exterior γ .right r)) =ᵐ[counterWedge γ ρ₁ ρ₂]
      fun r => ((exterior γ .left r, sideForests γ r .left), (exterior γ .right r, sideForests γ r .right)) := by
    filter_upwards [hcut] with r hr
    have h1 : (sideForests γ r .left, sideForests γ r .right) = A (beads γ (mid γ r)) := hr.read
    show ((exterior γ .left r, (A (beads γ (mid γ r))).1), (exterior γ .right r, (A (beads γ (mid γ r))).2)) = _
    rw [← h1]
  have hrec : HasLawOn (counterWedge γ ρ₁ ρ₂)
      (fun r => ((exterior γ .left r, sideForests γ r .left), (exterior γ .right r, sideForests γ r .right)))
      (((wedge₀ γ (sideW γ ρ₁)).prod (forestLaw γ .left)).prod ((wedge₀ γ (sideW γ ρ₂)).prod (forestLaw γ .right))) := by
    have h3 := Zip.HasLawOn.trans' c1 ⟨hG.aemeasurable, hGl⟩
    exact ⟨h3.1.congr hGe, by rw [← Measure.map_congr hGe]; exact h3.2⟩
  refine ⟨hcut.mono fun r hr => hr.welded, c3, hrec, ?_⟩
  -- the inverse
  obtain ⟨-, R₁, hR₁, r1⟩ := read_side hγ ((sideW_range h0.1).1.2 h₁) .left
  obtain ⟨-, R₂, hR₂, r2⟩ := read_side hγ ((sideW_range h0.1).1.2 h₂) .right
  have hr := Zip.HasLawOn.ae hrec ((Measure.quasiMeasurePreserving_fst.ae r1).and (Measure.quasiMeasurePreserving_snd.ae r2))
  refine ⟨((measurable_forested.prodMap measurable_forested).comp_aemeasurable hrec.1), fun x => E ((R₁ x.1).1,
    B (lineSurf (R₁ x.1).2, lineSurf (R₂ x.2).2), (R₂ x.2).1), ?_, ?_⟩
  · have m1 : Measurable fun x : FSurf γ × FSurf γ => R₁ x.1 := hR₁.comp measurable_fst
    have m2 : Measurable fun x : FSurf γ × FSurf γ => R₂ x.2 := hR₂.comp measurable_snd
    exact hE.comp ((measurable_fst.comp m1).prodMk ((hB.comp ((measurable_lineSurf.comp (measurable_snd.comp m1)).prodMk
      (measurable_lineSurf.comp (measurable_snd.comp m2)))).prodMk (measurable_fst.comp m2)))
  · filter_upwards [hr, hcut, c5] with r ⟨e1, e2⟩ hc h5
    have e1' : R₁ (fullSide γ r .left) = (exterior γ .left r, sideForests γ r .left) := e1
    have e2' : R₂ (fullSide γ r .right) = (exterior γ .right r, sideForests γ r .right) := e2
    have e3 : B (lineSurf (sideForests γ r .left), lineSurf (sideForests γ r .right)) = beads γ (mid γ r) := hc.back
    simp only [e1', e2', e3]
    exact h5

/-! ## 28.2 -/

/-- **28.2**, the statement `For.thm28_2`. -/
theorem join28_2 : ∀ (γ W : ℝ) (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W),
    (∀ᵐ q ∂counterCone γ W, IsWelded γ (middle γ planeRegion coneMid (RawChain.single q)) (coneForests γ q)) ∧
    (∀ᵐ q ∂counterCone γ W, ∀ d e : CutData,
      d.Of γ (planeRegion \ (q.2 0).trace) coneRestWalls (RawChain.single q) → e.Of γ planeRegion coneMid (RawChain.single q) →
        (midW γ < W → ∀ s, Matched γ d s e s.opp) ∧ (W = midW γ → Matched γ e .left e .right)) ∧
    HasLawOn (counterCone γ W) (fun q => (coneRest γ q, coneForests γ q .left, coneForests γ q .right))
      ((wedge₀ γ (W - midW γ)).prod ((forestLaw γ .left).prod (forestLaw γ .right))) ∧
    Recovers (counterCone γ W)
      (fun q => (coneRest γ q, lineSurf (coneForests γ q .left), lineSurf (coneForests γ q .right))) (DSphere.mk γ) := by
  intro γ W hγ hW
  have := isProb_cone (gt_of_range hγ) hW
  obtain ⟨k1, -, k3, -, E, hE, k4⟩ := MoT.S28C5.cone_cut γ W hγ hW
  obtain ⟨A, B, hA, hB, hAl, hm⟩ := middle_forests hγ
  have hmid : HasLawOn (counterCone γ W) (fun q => beads γ (coneMiddle γ q)) ((critOut γ).map (beads γ)) :=
    Zip.HasLawOn.trans' k1 (g := Prod.snd) ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hcut := hm (counterCone γ W) (coneMiddle γ) hmid
  have hGe : (fun q => Prod.map (id : Chain (Bead γ) → _) A (coneRest γ q, beads γ (coneMiddle γ q))) =ᵐ[counterCone γ W]
      fun q => (coneRest γ q, coneForests γ q .left, coneForests γ q .right) := by
    filter_upwards [hcut] with q hq
    have h1 : (coneForests γ q .left, coneForests γ q .right) = A (beads γ (coneMiddle γ q)) := hq.read
    show (coneRest γ q, A (beads γ (coneMiddle γ q))) = _
    rw [← h1]
  have hrec : HasLawOn (counterCone γ W) (fun q => (coneRest γ q, coneForests γ q .left, coneForests γ q .right))
      ((wedge₀ γ (W - midW γ)).prod ((forestLaw γ .left).prod (forestLaw γ .right))) := by
    have h3 := Zip.HasLawOn.trans' k1 (g := Prod.map (id : Chain (Bead γ) → _) A) ⟨(measurable_id.prodMap hA).aemeasurable, by
      rw [← Measure.map_prod_map _ _ measurable_id hA, Measure.map_id, hAl.2]⟩
    exact ⟨h3.1.congr hGe, by rw [← Measure.map_congr hGe]; exact h3.2⟩
  refine ⟨hcut.mono fun q hq => hq.welded, k3, hrec, ?_, fun x => E (x.1, B x.2), hE.comp (measurable_fst.prodMk (hB.comp measurable_snd)), ?_⟩
  · exact (measurable_id.prodMap (measurable_lineSurf.prodMap measurable_lineSurf)).comp_aemeasurable hrec.1
  · filter_upwards [hcut, k4] with q hq h4
    have e : B (lineSurf (coneForests γ q .left), lineSurf (coneForests γ q .right)) = beads γ (coneMiddle γ q) := hq.back
    simp only [e]
    exact h4

end MoT.Sk28
