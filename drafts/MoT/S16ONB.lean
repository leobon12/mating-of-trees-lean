import MoT.S16C2C
import MoT.S16C4
import MoT.S16ONDef

/-!
# 16.C2 on a given space, part B: the named law, and the exchange of the two curves

* `pair_law`: all clauses of 16.C2 for `rayPair γ W`; the proof is that of `S16C2.pair_of_rays`, which hides the law under "exists".
* `conditional_swap`: the conditional law for the exchanged pair. * `geometry`: 16.C4 for a curve with the law of the ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc MoT.Sk16
open scoped NNReal ENNReal Real Classical

namespace MoT.S16ON

open IGBlueprint.Lib MoT.S16C2

theorem pair_law {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    IsProbabilityMeasure (rayPair γ W) ∧ (rayPair γ W).map Prod.fst = outLaw γ W ∧ (rayPair γ W).map Prod.snd = outLaw γ W ∧
      (∀ᵐ x ∂rayPair γ W, ∃ a b : Passage, orderedLifts a b x) ∧
      Conditional (rayPair γ W) Prod.fst Prod.snd (fun A ν => S28K1.ChordsIn (fun _ => A) (midLaw γ W) ν) ∧
      Conditional (rayPair γ W) Prod.snd Prod.fst (fun B ν => S28K1.ChordsIn (fun _ => B) (midLaw γ W) ν) := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hk4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hl : 0 < lam (γ ^ 2) := by unfold lam InteractingSLE.sleLambda; positivity
  have h : 0 < W * lam (γ ^ 2) := mul_pos hW hl
  let p : PairParameters := ⟨γ ^ 2, W * lam (γ ^ 2), W * lam (γ ^ 2) / 2⟩
  have hp : p.good :=
    ⟨⟨hk, hk4⟩, ⟨by show (0 : ℝ) < W * lam (γ ^ 2) / 2; positivity, by show W * lam (γ ^ 2) / 2 < W * lam (γ ^ 2); linarith⟩⟩
  have hL : p.left = W / 2 - 2 := by
    show (W * lam (γ ^ 2) - W * lam (γ ^ 2) / 2) / lam (γ ^ 2) - 2 = _
    field_simp; ring
  have hR : p.right = W / 2 - 2 := by
    show W * lam (γ ^ 2) / 2 / lam (γ ^ 2) - 2 = _
    field_simp
  have hρ : p.ρ = W - 2 := by
    show p.left + p.right + 2 = _
    rw [hL, hR]; ring
  have hs : p.swap = p := by
    show (⟨γ ^ 2, W * lam (γ ^ 2), W * lam (γ ^ 2) - W * lam (γ ^ 2) / 2⟩ : PairParameters) = ⟨γ ^ 2, W * lam (γ ^ 2), W * lam (γ ^ 2) / 2⟩
    congr 1; ring
  have hO := N77_1Fin.resample p hp 0
  obtain ⟨m1, m2⟩ := N74_0Fin.marginals p hp 0
  rw [hρ, neg_zero, zero_div] at m1 m2
  have conv : ∀ {F G : Curve × Curve → Curve}, Conditional (canonicalPair p 0) F G (N77_2Fin.pairComponents' p) →
      Conditional (canonicalPair p 0) F G (fun A ν => S28K1.ChordsIn (fun _ => A) (midLaw γ W) ν) := fun {F G} hc => by
    obtain ⟨K, hK, hKp⟩ := hc
    refine ⟨K, hK, ?_⟩
    filter_upwards [hKp, hK.2.2.2.1] with A h1 h2
    have h3 := chords_of_components (q := p) hk h1
    rwa [hL, hR] at h3
  have hO2 := hO.2.2.2
  rw [hs] at hO2
  exact ⟨hO.1, m1, m2, (N77_1Fin.lifts_ordered p _ hO).mono fun x hx => ⟨_, _, hx⟩, conv hO.2.2.1, conv hO2⟩

/-- The conditional law of the first curve given the second, read for the exchanged pair. -/
theorem conditional_swap {M : Measure (Curve × Curve)} {R : Curve → Measure Curve → Prop} (h : Conditional M Prod.snd Prod.fst R) :
    Conditional (M.map Prod.swap) Prod.fst Prod.snd R := by
  have hsw : Measurable (Prod.swap : Curve × Curve → Curve × Curve) := measurable_swap
  obtain ⟨K, ⟨a1, a2, a3, a4, a5⟩, hR⟩ := h
  have e1 : (M.map Prod.swap).map Prod.fst = M.map Prod.snd := Measure.map_map measurable_fst hsw
  refine ⟨K, ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, by rw [e1]; exact a3, by rw [e1]; exact a4, fun A B hA hB => ?_⟩,
    by rw [e1]; exact hR⟩
  have e2 := a5 A B hA hB
  have hS : MeasurableSet {ω : Curve × Curve | ω.1 ∈ A ∧ ω.2 ∈ B} := (measurable_fst hA).inter (measurable_snd hB)
  rw [Measure.map_apply hsw hS, Measure.restrict_map hsw (measurable_fst hA)]
  exact Eq.trans e2 (lintegral_map_equiv (fun ω : Curve × Curve => K ω.1 B) (MeasurableEquiv.prodComm (α := Curve) (β := Curve))).symm

/-- The sample with the two curves exchanged. -/
theorem law_swap {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ζ : Measure PlaneField} [SFinite ζ] {M : Measure (Curve × Curve)} [SFinite M]
    {h : Ω → PlaneField} {x : Ω → Curve × Curve} (hx : HasLawOn P (fun ω => (h ω, x ω)) (ζ.prod M)) :
    HasLawOn P (fun ω => (h ω, (x ω).swap)) (ζ.prod (M.map Prod.swap)) := by
  have m : Measurable (Prod.map id Prod.swap : PlaneField × (Curve × Curve) → _) := measurable_id.prodMap measurable_swap
  refine ⟨m.comp_aemeasurable hx.1, ?_⟩
  have e := Measure.map_prod_map ζ M measurable_id measurable_swap
  rw [Measure.map_id] at e
  rw [e, ← hx.2, AEMeasurable.map_map_of_aemeasurable m.aemeasurable hx.1]
  rfl

/-- **16.C4 for a curve of the sample**, with the law of the outward ray. -/
theorem geometry {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    ∀ᵐ y ∂(coneField γ W).prod (outLaw γ W), ∀ d, IsSlitCut γ (y.1, fun _ => y.2) d → SlitGeometry y.2 d := by
  have hs : IsProbabilityMeasure (outLaw γ W) := by
    rw [← (pair_law hγ hW).2.1]
    have := (pair_law hγ hW).1
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have m2 : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have e := Measure.map_prod_map (coneField γ W) (outLaw γ W) measurable_id m2
  rw [Measure.map_id] at e
  have h : ∀ᵐ q ∂((coneField γ W).prod (outLaw γ W)).map (Prod.map id fun (c : Curve) (_ : Fin 1) => c),
      ∀ d, IsSlitCut γ q d → SlitGeometry (q.2 0) d := by
    rw [← e]; exact S16C4.incidences hγ hW
  exact ae_of_ae_map (measurable_id.prodMap m2).aemeasurable h

end MoT.S16ON
