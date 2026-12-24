import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N9_3_OneLaunch

/-!
# 27.O3, part B: limits and sequences of laws

* `ident_lim`: if `(Y n, Z)` has the law of `C` for all `n` and `Y n → Y'`, then `(Y', Z)` has the law of `C`;
* `seq_law`: a map which keeps the laws of independent variables keeps the law of the sequence.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S27O3

section Law
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem ident_lim {V O : Type*} [TopologicalSpace V] [TopologicalSpace.PseudoMetrizableSpace V] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace O] {Y : ℕ → Ω → V} {Y' : Ω → V} {Z : Ω → O} {C : Ω → V × O}
    (h : ∀ n, IdentDistrib (fun ω => (Y n ω, Z ω)) C P P) (hl : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Y' ω))) :
    IdentDistrib (fun ω => (Y' ω, Z ω)) C P P := by
  have hY : ∀ n, AEMeasurable (Y n) P := fun n => measurable_fst.comp_aemeasurable (h n).aemeasurable_fst
  have hZ : AEMeasurable Z P := measurable_snd.comp_aemeasurable (h 0).aemeasurable_fst
  have hY' : AEMeasurable Y' P := aemeasurable_of_tendsto_metrizable_ae' hY hl
  have hC := (h 0).aemeasurable_snd
  have hp := hY'.prodMk hZ
  refine ⟨hp, hC, ?_⟩
  have key : ∀ (f : BoundedContinuousFunction V ℝ≥0) (A : Set O), MeasurableSet A →
      ∫⁻ x, (f x.1 : ℝ≥0∞) * A.indicator 1 x.2 ∂P.map (fun ω => (Y' ω, Z ω)) = ∫⁻ x, (f x.1 : ℝ≥0∞) * A.indicator 1 x.2 ∂P.map C := by
    intro f A hA
    have hg : Measurable fun x : V × O => (f x.1 : ℝ≥0∞) * A.indicator 1 x.2 :=
      ((f.continuous.measurable.comp measurable_fst).coe_nnreal_ennreal).mul ((measurable_one.indicator hA).comp measurable_snd)
    rw [lintegral_map' hg.aemeasurable hp, lintegral_map' hg.aemeasurable hC]
    have h1 : ∀ n, ∫⁻ ω, (f (Y n ω) : ℝ≥0∞) * A.indicator 1 (Z ω) ∂P = ∫⁻ ω, (f (C ω).1 : ℝ≥0∞) * A.indicator 1 (C ω).2 ∂P := fun n =>
      ((h n).comp hg).lintegral_eq
    have h2 : Tendsto (fun n => ∫⁻ ω, (f (Y n ω) : ℝ≥0∞) * A.indicator 1 (Z ω) ∂P) atTop
        (𝓝 (∫⁻ ω, (f (Y' ω) : ℝ≥0∞) * A.indicator 1 (Z ω) ∂P)) := by
      refine tendsto_lintegral_of_dominated_convergence' (fun _ => ((nndist f 0 : ℝ≥0) : ℝ≥0∞))
        (fun n => hg.comp_aemeasurable ((hY n).prodMk hZ)) (fun n => .of_forall fun ω => ?_) ?_ ?_
      · refine (mul_le_mul' (ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f _)) ?_).trans (mul_one _).le
        exact indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le
      · rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.coe_ne_top
      · filter_upwards [hl] with ω hω
        refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_coe.2 ((f.continuous.tendsto _).comp hω)) (Or.inr ?_)
        exact ne_top_of_le_ne_top ENNReal.one_ne_top (indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le)
    simp only [h1] at h2
    exact tendsto_nhds_unique h2 tendsto_const_nhds |>.symm ▸ rfl
  have := Measure.isFiniteMeasure_map P fun ω => (Y' ω, Z ω)
  have := Measure.isFiniteMeasure_map P C
  refine Measure.ext_prod fun {s t} hs ht => ?_
  have h3 : ((P.map fun ω => (Y' ω, Z ω)).restrict (univ ×ˢ t)).map Prod.fst = ((P.map C).restrict (univ ×ˢ t)).map Prod.fst := by
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
    have hf : Measurable fun v => (f v : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
    have ht' : MeasurableSet (univ ×ˢ t : Set (V × O)) := MeasurableSet.univ.prod ht
    rw [lintegral_map hf measurable_fst, lintegral_map hf measurable_fst, ← lintegral_indicator ht', ← lintegral_indicator ht']
    have e : (univ ×ˢ t).indicator (fun a : V × O => (f a.1 : ℝ≥0∞)) = fun x => (f x.1 : ℝ≥0∞) * t.indicator 1 x.2 := by
      funext x
      by_cases hx : x.2 ∈ t <;> simp [indicator, hx]
    rw [e]
    exact key f t ht
  have h4 := congrArg (fun μ => μ s) h3
  rw [Measure.map_apply measurable_fst hs, Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs),
    Measure.restrict_apply (measurable_fst hs)] at h4
  have e : Prod.fst ⁻¹' s ∩ univ ×ˢ t = s ×ˢ t := by ext x; simp
  rwa [e] at h4

omit [IsProbabilityMeasure P] in
theorem seq_law {E : Type*} [MeasurableSpace E] {F : ℕ → Ω → E} {T : E → E} (hT : Measurable T) (hi : iIndepFun F P)
    (h : ∀ j, IdentDistrib (fun ω => T (F j ω)) (F j) P P) : IdentDistrib (fun ω j => T (F j ω)) (fun ω j => F j ω) P P :=
  IdentDistrib.pi h (hi.comp (fun _ => T) fun _ => hT) hi

end Law

end MoT.S27O3
