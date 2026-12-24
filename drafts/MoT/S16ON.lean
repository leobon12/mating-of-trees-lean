import MoT.S16ONB
import MoT.S16ONC
/-!
# 16.C2c on a given space, 16.C2 with its law named, and both together

Text: `paper/parts/22-zip.tex`, lines 89 to 123; wish of the other group for Proposition 19.1 (`coord/a33.md`). In `Sk16.n16_C2c` and `Sk16.n16_C2`
the theorem chooses the space; here it is given.
* `n16_C2c_on`: 16.C2c for a field and two curves which are already there, exactly as typed in `coord/a33.md`.
* `pair_of_rays_on`: 16.C2 for the named law `rayPair γ W`.
* `pieces_on`: the cuts of one given sample along either curve, with the chords of the other curve, and the order of the pieces.
A list `E` as in the hypothesis exists: `S16C2L.n16_C2l`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc MoT.Sk16
open scoped NNReal ENNReal Real Classical

namespace MoT.S16ON

/-- **16.C2c on a given space.** On `Ω` there are a field `h` and two curves `x`, with law (cone field) × `M`. If under `M` the second curve
crosses the pieces of the first by independent chords of law `μ`, and `E` lists the pieces measurably, then, with extra chance `Θ`, there are chords
`c`, independent of the fields in the slit list `d` of the first curve, which are the parts of the second curve in the charts. -/
theorem n16_C2c_on {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {μ : Measure Curve} [IsProbabilityMeasure μ]
    {M : Measure (Curve × Curve)} [IsProbabilityMeasure M] (h1 : M.map Prod.fst = outLaw γ W)
    (hc : Conditional M Prod.fst Prod.snd fun A ν => S28K1.ChordsIn (fun _ => A) μ ν)
    {E : Curve → ℕ → Option (ℝ × Piece)} (hE : MeasList γ W E)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → PlaneField)
    (x : Ω → Curve × Curve) (hx : HasLawOn P (fun ω => (h ω, x ω)) ((coneField γ W).prod M)) :
    let d : Ω → CutData := fun ω => slitList γ (h ω) (E (x ω).1)
    ∃ (Θ : Type) (_ : MeasurableSpace Θ) (Q : Measure Θ) (_ : IsProbabilityMeasure Q)
      (c : Ω × Θ → ℕ → Fin 1 → Curve),
      HasLawOn (P.prod Q) (fun p => ((d p.1).out, c p))
        (((P.prod Q).map fun p => (d p.1).out).prod
          (Measure.infinitePi fun _ : ℕ => asProb (oneCurve μ))) ∧
      ∀ᵐ p ∂P.prod Q, IsSlitCut γ (h p.1, fun _ => (x p.1).1) (d p.1) ∧
        ∀ m, ((d p.1).out m).isSome → S28K1.IsCrossing ((d p.1).piece m) (x p.1).2 (c p m 0) := by
  intro d
  obtain ⟨c, c1, c2⟩ := chords h1 hc hE P h x hx
  have : IsProbabilityMeasure (outLaw γ W) := by
    rw [← h1]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  exact ⟨ℕ → Curve, inferInstance, Measure.infinitePi fun _ => μ, inferInstance, c, image_fst c1 hE.out, c2⟩

/-- **16.C2 with its law named**: all clauses of `Sk16.n16_C2` for `rayPair γ W = canonicalPair ⟨k, W·lam k, W·lam k/2⟩ 0`. -/
theorem pair_of_rays_on {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    IsProbabilityMeasure (rayPair γ W) ∧ (rayPair γ W).map Prod.fst = outLaw γ W ∧ (rayPair γ W).map Prod.snd = outLaw γ W ∧
      (∀ᵐ x ∂rayPair γ W, ∃ a b : Passage, orderedLifts a b x) ∧
      Conditional (rayPair γ W) Prod.fst Prod.snd (fun A ν => S28K1.ChordsIn (fun _ => A) (midLaw γ W) ν) ∧
      Conditional (rayPair γ W) Prod.snd Prod.fst (fun B ν => S28K1.ChordsIn (fun _ => B) (midLaw γ W) ν) := by
  exact pair_law hγ hW

/-- **Both cuts of a given sample.** A field `h` and two curves `x` on `Ω` with law (cone field) × (pair of rays); `E` any measurable list of pieces.
`d` is the slit list of the first curve, `d'` that of the second.
* Almost surely both lists are right, and both have the geometry of 16.C4: different labels, same order on both banks.
* On `Ω × Θ` there are chords `c`, i.i.d. and independent of the fields of `d`, which are the parts of the second curve in the pieces of the
  first; and chords `c'`, i.i.d. and independent of the fields of `d'`, which are the parts of the first curve in the pieces of the second.
Nothing is said about `c` and `c'` together. -/
theorem pieces_on {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {E : Curve → ℕ → Option (ℝ × Piece)} (hE : MeasList γ W E)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → PlaneField)
    (x : Ω → Curve × Curve) (hx : HasLawOn P (fun ω => (h ω, x ω)) ((coneField γ W).prod (rayPair γ W))) :
    let d : Ω → CutData := fun ω => slitList γ (h ω) (E (x ω).1)
    let d' : Ω → CutData := fun ω => slitList γ (h ω) (E (x ω).2)
    (∀ᵐ ω ∂P, (IsSlitCut γ (h ω, fun _ => (x ω).1) (d ω) ∧ SlitGeometry (x ω).1 (d ω)) ∧
      (IsSlitCut γ (h ω, fun _ => (x ω).2) (d' ω) ∧ SlitGeometry (x ω).2 (d' ω)) ∧ ∃ a b : Passage, orderedLifts a b (x ω)) ∧
    ∃ (Θ : Type) (_ : MeasurableSpace Θ) (Q : Measure Θ) (_ : IsProbabilityMeasure Q) (c c' : Ω × Θ → ℕ → Fin 1 → Curve),
      HasLawOn (P.prod Q) (fun p => ((d p.1).out, c p))
        (((P.prod Q).map fun p => (d p.1).out).prod (Measure.infinitePi fun _ : ℕ => asProb (oneCurve (midLaw γ W)))) ∧
      HasLawOn (P.prod Q) (fun p => ((d' p.1).out, c' p))
        (((P.prod Q).map fun p => (d' p.1).out).prod (Measure.infinitePi fun _ : ℕ => asProb (oneCurve (midLaw γ W)))) ∧
      ∀ᵐ p ∂P.prod Q,
        (∀ m, ((d p.1).out m).isSome → S28K1.IsCrossing ((d p.1).piece m) (x p.1).2 (c p m 0)) ∧
        ∀ m, ((d' p.1).out m).isSome → S28K1.IsCrossing ((d' p.1).piece m) (x p.1).1 (c' p m 0) := by
  intro d d'
  obtain ⟨pM, m1, m2, ho, k1, k2⟩ := pair_law hγ hW
  have pμ : IsProbabilityMeasure (midLaw γ W) := by
    have h2 : 0 < W / 2 := by positivity
    have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
    exact Lib.StageLaw.isProbabilityMeasure_chordal hk (Lib.N7_1.legal_adj (by linarith) (by linarith)).1
  have pA : IsProbabilityMeasure (outLaw γ W) := by
    rw [← m1]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hsw : Measurable (Prod.swap : Curve × Curve → Curve × Curve) := measurable_swap
  have pM' : IsProbabilityMeasure ((rayPair γ W).map Prod.swap) := (Measure.isProbabilityMeasure_map_iff hsw.aemeasurable).2 inferInstance
  have m1' : ((rayPair γ W).map Prod.swap).map Prod.fst = outLaw γ W := by rw [Measure.map_map measurable_fst hsw]; exact m2
  obtain ⟨c, c1, c2⟩ := chords m1 k1 hE P h x hx
  obtain ⟨c', c1', c2'⟩ := chords m1' (conditional_swap k2) hE P h (fun ω => (x ω).swap) (law_swap hx)
  refine ⟨?_, ℕ → Curve, inferInstance, Measure.infinitePi fun _ => midLaw γ W, inferInstance, c, c', image_fst c1 hE.out,
    image_fst c1' hE.out, ?_⟩
  · -- field and one curve: what holds for almost every such pair holds along the sample
    have one : ∀ {z : Ω → Curve × Curve} {M : Measure (Curve × Curve)} [IsProbabilityMeasure M], M.map Prod.fst = outLaw γ W →
        HasLawOn P (fun ω => (h ω, z ω)) ((coneField γ W).prod M) → ∀ᵐ ω ∂P,
          IsSlitCut γ (h ω, fun _ => (z ω).1) (slitList γ (h ω) (E (z ω).1)) ∧ SlitGeometry (z ω).1 (slitList γ (h ω) (E (z ω).1)) := by
      intro z M _ hM hz
      have q1 : ∀ᵐ y ∂(coneField γ W).prod (outLaw γ W), IsSlitCut γ (y.1, fun _ => y.2) (slitList γ y.1 (E y.2)) :=
        (Measure.quasiMeasurePreserving_snd.ae hE.pieces).mono fun y hy => hy y.1
      have q2 := q1.and (geometry hγ hW)
      have e := Measure.map_prod_map (coneField γ W) M measurable_id measurable_fst
      rw [Measure.map_id, hM] at e
      rw [e] at q2
      have q3 := ae_of_ae_map (measurable_id.prodMap measurable_fst).aemeasurable q2
      rw [← hz.2] at q3
      filter_upwards [ae_of_ae_map hz.1 q3] with ω a using ⟨a.1, a.2 _ a.1⟩
    have hl : ∀ᵐ ω ∂P, ∃ a b : Passage, orderedLifts a b (x ω) := by
      have q := Measure.quasiMeasurePreserving_snd (μ := coneField γ W) |>.ae ho
      rw [← hx.2] at q
      exact ae_of_ae_map hx.1 q
    filter_upwards [one m1 hx, one m1' (law_swap hx), hl] with ω a b l using ⟨a, b, l⟩
  · filter_upwards [c2, c2'] with p a b using ⟨a.2, b.2⟩

end MoT.S16ON
