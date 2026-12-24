import IGBlueprint.Laws

/-!
# 25.Fl2, bridge: two general facts

`indep_map`: independence is read on the image law. `given_prod`: a conditional law after one more observed independent coordinate.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S25BRA

section Tools

/-- Independence is read on the image law. -/
theorem indep_map {Ω X ι Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → X} (hT : Measurable T) {f : ι → X → Y} (hf : ∀ j, AEMeasurable (f j) (μ.map T))
    (h : iIndepFun f (μ.map T)) : iIndepFun (fun j ω => f j (T ω)) μ := by
  have : IsProbabilityMeasure (μ.map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have h' := (iIndepFun_iff_map_fun_eq_pi_map hf).1 h
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun j => (hf j).comp_measurable hT)).2 ?_
  rw [AEMeasurable.map_map_of_aemeasurable (aemeasurable_pi_iff.2 hf) hT.aemeasurable] at h'
  refine h'.trans (congrArg Measure.pi (funext fun j => ?_))
  exact AEMeasurable.map_map_of_aemeasurable (hf j) hT.aemeasurable

theorem measurable_dirac_prod {X Y A : Type} [mX : MeasurableSpace X] [mY : MeasurableSpace Y] [mA : MeasurableSpace A] (C : Kernel A Y)
    [IsMarkovKernel C] : Measurable fun c : X × A => (Measure.dirac c.1).prod (C c.2) := by
  let D : Kernel (X × A) X := Kernel.deterministic Prod.fst measurable_fst
  let E : Kernel (X × A) Y := C.comap Prod.snd measurable_snd
  have e : (fun c : X × A => (Measure.dirac c.1).prod (C c.2)) = fun c => (D ×ₖ E) c := by
    funext c
    rw [Kernel.prod_apply, Kernel.deterministic_apply, Kernel.comap_apply]
  rw [e]; exact (D ×ₖ E).measurable

/-- The measure of a set of pairs, in two steps. -/
theorem prod_rect {X Y A : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A] {R : Measure X}
    {P : Measure Y} [SFinite P] {U : Y → A} (hU : Measurable U) (C : Kernel A Y)
    (hrect : ∀ (S : Set A) (T : Set Y), MeasurableSet S → MeasurableSet T → P {y | U y ∈ S ∧ y ∈ T} = ∫⁻ y in U ⁻¹' S, C (U y) T ∂P)
    {S : Set (X × A)} {T : Set (X × Y)} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hg : Measurable fun q : X × Y => C (U q.2) (Prod.mk q.1 ⁻¹' T)) :
    (R.prod P) {q | (q.1, U q.2) ∈ S ∧ q ∈ T} = ∫⁻ q in (fun q : X × Y => (q.1, U q.2)) ⁻¹' S, C (U q.2) (Prod.mk q.1 ⁻¹' T) ∂R.prod P := by
  have hF : Measurable fun q : X × Y => (q.1, U q.2) := measurable_fst.prodMk (hU.comp measurable_snd)
  have hB : MeasurableSet {q : X × Y | (q.1, U q.2) ∈ S ∧ q ∈ T} := (hF hS).inter hT
  rw [← lintegral_indicator (hF hS), lintegral_prod _ (hg.indicator (hF hS)).aemeasurable, Measure.prod_apply hB]
  refine lintegral_congr fun x => ?_
  have hSx : MeasurableSet (Prod.mk x ⁻¹' S) := measurable_prodMk_left hS
  have hTx : MeasurableSet (Prod.mk x ⁻¹' T) := measurable_prodMk_left hT
  refine (hrect _ _ hSx hTx).trans ?_
  rw [← lintegral_indicator (hU hSx)]
  rfl

/-- **Adding an observed coordinate.** If `C (U y)` is the law of `y` given `U y`, then `δ_x ⊗ C (U y)` is the law of `(x,y)` given `(x, U y)`. -/
theorem given_prod {X Y A : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A] {R : Measure X} [IsProbabilityMeasure R]
    {P : Measure Y} [IsProbabilityMeasure P] {U : Y → A} (hU : Measurable U) (C : Kernel A Y) [IsMarkovKernel C] (h : Given P U id C) :
    Given (R.prod P) (fun q : X × Y => (q.1, U q.2)) id fun c => (Measure.dirac c.1).prod (C c.2) := by
  have hrect := h.2.2.2.2
  have hF : Measurable fun q : X × Y => (q.1, U q.2) := measurable_fst.prodMk (hU.comp measurable_snd)
  have hKm := measurable_dirac_prod (X := X) C
  have hv : ∀ (T : Set (X × Y)), MeasurableSet T → ∀ c : X × A, ((Measure.dirac c.1).prod (C c.2)) T = C c.2 (Prod.mk c.1 ⁻¹' T) := by
    intro T hT c
    rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hT]
  have hpr : ∀ c : X × A, IsProbabilityMeasure ((Measure.dirac c.1).prod (C c.2)) := fun c => inferInstance
  unfold Given
  refine ⟨hF.aemeasurable, aemeasurable_id, hKm.aemeasurable, Filter.Eventually.of_forall hpr, ?_⟩
  intro S T hS hT
  have hg : Measurable fun q : X × Y => C (U q.2) (Prod.mk q.1 ⁻¹' T) := by
    have h2 := ((Measure.measurable_coe hT).comp hKm).comp hF
    have e : ((fun μ : Measure (X × Y) => μ T) ∘ fun c : X × A => (Measure.dirac c.1).prod (C c.2)) ∘ (fun q : X × Y => (q.1, U q.2)) =
        fun q => C (U q.2) (Prod.mk q.1 ⁻¹' T) := funext fun q => hv T hT (q.1, U q.2)
    exact e ▸ h2
  have h3 := prod_rect (R := R) hU C hrect hS hT hg
  refine h3.trans (lintegral_congr fun q => ?_)
  exact (hv T hT (q.1, U q.2)).symm

end Tools

end MoT.S25BRA
