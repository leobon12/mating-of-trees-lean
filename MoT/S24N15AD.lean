import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.S32Contour

/-!
# 24.N15a, part D: the probability space

`Ω = (Ω₀ × (I × (I × ℝ))) × TwoSided`: the space of 24.N14 (a), two uniform variables, `W`, and the two-sided path `b`; the maximum `M` is separate.
`theta`: with `v = β(M, b)` the new radial path and `f` the redrawing, the new sample has together with the data the law of the old one.
`skew`: a stationary field seen from a random time which is independent of it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical unitInterval

namespace MoT.S24N15A

/-- The auxiliary variables: two uniform ones and `W`. -/
abbrev Aux : Type := I × (I × ℝ)

section Theta

variable {Ω₀ X V G TS : Type} [MeasurableSpace Ω₀] [MeasurableSpace X] [MeasurableSpace V] [MeasurableSpace G] [MeasurableSpace TS]
  {P : Measure Ω₀} [IsProbabilityMeasure P] {ξ : Measure X} [IsProbabilityMeasure ξ] {ν : Measure V} [IsProbabilityMeasure ν]
  {τ : Measure TS} [IsProbabilityMeasure τ] {e : Measure ℝ} [IsProbabilityMeasure e] {g : Measure ℝ} [IsProbabilityMeasure g]

/-- The law of the auxiliary variables. -/
def auxLaw (g : Measure ℝ) : Measure Aux := (volume : Measure I).prod ((volume : Measure I).prod g)

instance : IsProbabilityMeasure (auxLaw g) := by unfold auxLaw; infer_instance

/-- The data, the new path, the redrawn sample, and `W`. -/
def thetaF (x : Ω₀ → X) (β : ℝ × TS → V) (f : (X × V) × I → G) (q : ((Ω₀ × Aux) × TS) × ℝ) : ((X × V) × G) × ℝ :=
  (((x q.1.1.1, β (q.2, q.1.2)), f ((x q.1.1.1, β (q.2, q.1.2)), q.1.1.2.1)), q.1.1.2.2.2)

theorem theta {x : Ω₀ → X} (hx : MeasurePreserving x P ξ) {β : ℝ × TS → V} (hβ : MeasurePreserving β (e.prod τ) ν)
    {f : (X × V) × I → G} (hf : Measurable f) :
    MeasurePreserving (thetaF x β f) (((P.prod (auxLaw g)).prod τ).prod e)
      ((((ξ.prod ν).prod (volume : Measure I)).map fun q => (q.1, f q)).prod g) := by
  have m1 : MeasurePreserving (fun q : ((Ω₀ × Aux) × TS) × ℝ => (q.1.1, β (q.2, q.1.2))) (((P.prod (auxLaw g)).prod τ).prod e)
      ((P.prod (auxLaw g)).prod ν) :=
    ((MeasurePreserving.id (P.prod (auxLaw g))).prod (hβ.comp Measure.measurePreserving_swap)).comp (measurePreserving_prodAssoc _ _ _)
  have m2 : MeasurePreserving (fun q : (Ω₀ × Aux) × V => ((q.1.1, q.2), q.1.2)) ((P.prod (auxLaw g)).prod ν) ((P.prod ν).prod (auxLaw g)) :=
    ((measurePreserving_prodAssoc P ν (auxLaw g)).symm _).comp
      (((MeasurePreserving.id P).prod Measure.measurePreserving_swap).comp (measurePreserving_prodAssoc P (auxLaw g) ν))
  have m3 : MeasurePreserving (fun q : (Ω₀ × V) × Aux => ((q.1, q.2.1), q.2.2.2)) ((P.prod ν).prod (auxLaw g))
      (((P.prod ν).prod (volume : Measure I)).prod g) :=
    ((MeasurePreserving.id _).prod measurePreserving_snd).comp
      ((measurePreserving_prodAssoc (P.prod ν) (volume : Measure I) ((volume : Measure I).prod g)).symm _)
  have m4 : MeasurePreserving (fun q : ((Ω₀ × V) × I) × ℝ => (((x q.1.1.1, q.1.1.2), q.1.2), q.2)) (((P.prod ν).prod (volume : Measure I)).prod g)
      (((ξ.prod ν).prod (volume : Measure I)).prod g) :=
    ((hx.prod (MeasurePreserving.id ν)).prod (MeasurePreserving.id _)).prod (MeasurePreserving.id g)
  have hF : Measurable fun q : (X × V) × I => (q.1, f q) := measurable_fst.prodMk hf
  have m5 : MeasurePreserving (fun q : ((X × V) × I) × ℝ => ((q.1.1, f q.1), q.2)) (((ξ.prod ν).prod (volume : Measure I)).prod g)
      ((((ξ.prod ν).prod (volume : Measure I)).map fun q => (q.1, f q)).prod g) :=
    (MeasurePreserving.mk hF rfl).prod (MeasurePreserving.id g)
  exact m5.comp (m4.comp (m3.comp (m2.comp m1)))

end Theta

section Skew

variable {Ω' A Z TS : Type} [MeasurableSpace Ω'] [MeasurableSpace A] [MeasurableSpace Z] [MeasurableSpace TS]
  {μ : Measure Ω'} [SFinite μ] {ρ : Measure A} [SFinite ρ] {lam : Measure Z} [SFinite lam] {τ : Measure TS} [SFinite τ]

/-- **A stationary field seen from an independent time.** -/
theorem skew {a : Ω' → A} {z : Ω' → Z} (ha : Measurable a) (hz : Measurable z) (h : μ.map (fun ω => (a ω, z ω)) = ρ.prod lam)
    {S : TS → Z → Z} (hS : Measurable fun q : TS × Z => S q.1 q.2) (hp : ∀ b, lam.map (S b) = lam) :
    (μ.prod τ).map (fun q => (a q.1, (q.2, S q.2 (z q.1)))) = ρ.prod (τ.prod lam) := by
  have hSb (b : TS) : Measurable (S b) := hS.comp measurable_prodMk_left
  have hm : Measurable fun q : Ω' × TS => (a q.1, (q.2, S q.2 (z q.1))) :=
    (ha.comp measurable_fst).prodMk (measurable_snd.prodMk (hS.comp (measurable_snd.prodMk (hz.comp measurable_fst))))
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hFm : Measurable fun q : Ω' × TS => F (a q.1, (q.2, S q.2 (z q.1))) := hF.comp hm
  rw [lintegral_map hF hm, lintegral_prod_symm' _ hFm, lintegral_prod _ hF.aemeasurable]
  have e1 (b : TS) : ∫⁻ ω, F (a ω, (b, S b (z ω))) ∂μ = ∫⁻ x, ∫⁻ y, F (x, (b, y)) ∂lam ∂ρ := by
    have hg : Measurable fun q : A × Z => F (q.1, (b, S b q.2)) :=
      hF.comp (measurable_fst.prodMk (measurable_const.prodMk ((hSb b).comp measurable_snd)))
    have h1 := lintegral_map (μ := μ) hg (ha.prodMk hz)
    rw [h, lintegral_prod _ hg.aemeasurable] at h1
    refine h1.symm.trans (lintegral_congr fun x => ?_)
    have h2 : Measurable fun y : Z => F (x, (b, y)) := hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    conv_rhs => rw [← hp b, lintegral_map h2 (hSb b)]
  simp only [e1]
  have h3 : Measurable fun q : TS × A => ∫⁻ y, F (q.2, (q.1, y)) ∂lam :=
    (hF.comp ((measurable_snd.comp measurable_fst).prodMk ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
  rw [lintegral_lintegral_swap h3.aemeasurable]
  refine lintegral_congr fun x => ?_
  have h4 : Measurable fun q : TS × Z => F (x, q) := hF.comp measurable_prodMk_left
  exact (lintegral_prod _ h4.aemeasurable).symm

/-- A bias which is a function of the first of two independent variables. -/
theorem bias_law {a : Ω' → A} {z : Ω' → Z} (ha : Measurable a) (hz : Measurable z) (h : μ.map (fun ω => (a ω, z ω)) = ρ.prod lam)
    {j : A → ℝ≥0∞} (hj : Measurable j) [SFinite (ρ.withDensity j)] :
    (μ.withDensity fun ω => j (a ω)).map (fun ω => (a ω, z ω)) = (ρ.withDensity j).prod lam := by
  rw [prod_withDensity_left hj, ← h]
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hj' : Measurable fun q : A × Z => j q.1 := hj.comp measurable_fst
  have hja : Measurable fun ω => j (a ω) := hj.comp ha
  have hFa : Measurable fun ω => F (a ω, z ω) := hF.comp (ha.prodMk hz)
  rw [lintegral_map hF (ha.prodMk hz), lintegral_withDensity_eq_lintegral_mul _ hja hFa,
    lintegral_withDensity_eq_lintegral_mul _ hj' hF, lintegral_map (hj'.mul hF) (ha.prodMk hz)]
  rfl

/-- One more independent variable. -/
theorem add_aux {R W : Type} [MeasurableSpace R] [MeasurableSpace W] {N : Measure R} [IsProbabilityMeasure N] {n : Measure W} [SFinite n]
    {w : R → W} (hw : MeasurePreserving w N n) {a : Ω' → A} {z : Ω' → Z} (ha : Measurable a) (hz : Measurable z)
    (h : μ.map (fun ω => (a ω, z ω)) = ρ.prod lam) :
    (μ.prod N).map (fun q => ((a q.1, w q.2), z q.1)) = (ρ.prod n).prod lam := by
  have m1 : MeasurePreserving (fun q : Ω' × R => ((a q.1, z q.1), w q.2)) (μ.prod N) ((ρ.prod lam).prod n) :=
    (MeasurePreserving.mk (ha.prodMk hz) h).prod hw
  have m2 : MeasurePreserving (fun q : (A × Z) × W => ((q.1.1, q.2), q.1.2)) ((ρ.prod lam).prod n) ((ρ.prod n).prod lam) :=
    ((measurePreserving_prodAssoc ρ n lam).symm _).comp
      (((MeasurePreserving.id ρ).prod Measure.measurePreserving_swap).comp (measurePreserving_prodAssoc ρ lam n))
  exact (m2.comp m1).map_eq

end Skew

end MoT.S24N15A
