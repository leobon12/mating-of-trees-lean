import MoT.S16RAA
import MoT.S16RAC

/-!
# Items for every embedding, part A: a sample in the right chart on `Ω × [0, 1]`

`exists_sample`: `ℂˣ` acts on a standard Borel space `X`, `μ` is a law on `X`, and the random point `S` has the law `μ` on invariant events. Then with one
uniform variable added to the space there is a point of law `μ` in the orbit of `S`. `exists_lift`: the same for the fibres of a map which a Borel function reads.
`ae_strip`, `map_strip`, `lintegral_strip`, `section_meas`: the uniform variable is removed again.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal unitInterval

namespace MoT.Full

/-! ## Removing the uniform variable -/

section Strip

variable {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U] {P : Measure Ω} {ν : Measure U} [IsProbabilityMeasure ν]

/-- An almost sure fact which does not mention the new variable. -/
theorem ae_strip {p : Ω → Prop} (h : ∀ᵐ q ∂P.prod ν, p q.1) : ∀ᵐ ω ∂P, p ω :=
  (Measure.ae_ae_of_ae_prod h).mono fun _ h => h.exists.choose_spec

theorem ae_add {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ q ∂P.prod ν, p q.1 := Measure.quasiMeasurePreserving_fst.ae h

/-- For almost every value `u` of the new variable, an almost sure fact holds almost surely. -/
theorem ae_fix [IsProbabilityMeasure P] {p : Ω × U → Prop} (h : ∀ᵐ q ∂P.prod ν, p q) : ∀ᵐ u ∂ν, ∀ᵐ ω ∂P, p (ω, u) := by
  have h1 : ∀ᵐ q ∂ν.prod P, p q.swap := by
    have := (Measure.measurePreserving_swap (μ := ν) (ν := P)).quasiMeasurePreserving
    exact this.ae h
  exact Measure.ae_ae_of_ae_prod h1

theorem section_meas [IsProbabilityMeasure P] {T : Type} [MeasurableSpace T] {F : Ω × U → T} (h : AEMeasurable F (P.prod ν)) :
    ∀ᵐ u ∂ν, AEMeasurable (fun ω => F (ω, u)) P :=
  (ae_fix h.ae_eq_mk).mono fun u hu => ⟨fun ω => h.mk F (ω, u), h.measurable_mk.comp measurable_prodMk_right, hu⟩

/-- A function of the old variable, equal to a measurable function on the larger space, is measurable and has its law. -/
theorem map_strip [IsProbabilityMeasure P] {T : Type} [MeasurableSpace T] {F : Ω → T} {G : Ω × U → T} (hG : AEMeasurable G (P.prod ν))
    (h : ∀ᵐ q ∂P.prod ν, F q.1 = G q) : AEMeasurable F P ∧ P.map F = (P.prod ν).map G := by
  have h1 : AEMeasurable (fun q : Ω × U => F q.1) (P.prod ν) := hG.congr (h.mono fun _ h => h.symm)
  obtain ⟨u, hu⟩ := (section_meas h1).exists
  have hu : AEMeasurable F P := hu
  refine ⟨hu, ?_⟩
  rw [← Measure.map_congr (show (fun q : Ω × U => F q.1) =ᵐ[P.prod ν] G from h)]
  have hf : (P.prod ν).map Prod.fst = P := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have h2 : AEMeasurable F ((P.prod ν).map Prod.fst) := by rw [hf]; exact hu
  have h3 := AEMeasurable.map_map_of_aemeasurable h2 measurable_fst.aemeasurable
  rw [hf] at h3
  exact h3

theorem eLpNorm_strip [IsProbabilityMeasure P] {F : Ω → ℝ} (hF : AEMeasurable F P) (p : ℝ≥0∞) :
    eLpNorm (fun q : Ω × U => F q.1) p (P.prod ν) = eLpNorm F p P := by
  have hf : (P.prod ν).map Prod.fst = P := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have h2 : AEStronglyMeasurable F ((P.prod ν).map Prod.fst) := by rw [hf]; exact hF.aestronglyMeasurable
  have h3 := eLpNorm_map_measure (p := p) h2 measurable_fst.aemeasurable
  rw [hf] at h3
  exact h3.symm

end Strip

/-! ## The sample -/

/-- `J` is a Borel function into a standard Borel space; `S` has the values `J ∘ S` of the law `μ`. Then there is, with a uniform variable, a point of law `μ` with
the same value of `J`, and it has every almost sure property of `μ`. -/
theorem exists_lift {Ω X Y : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ] {J : X → Y} (hJ : Measurable J) {T : Ω → Y} (hT : AEMeasurable T P)
    (hl : P.map T = μ.map J) :
    ∃ f : Ω × I → X, Measurable f ∧ (P.prod volume).map f = μ ∧ ∀ᵐ q ∂P.prod (volume : Measure I), J (f q) = T q.1 := by
  let κ := condDistrib id J μ
  obtain ⟨g, hg, hgκ⟩ := Kernel.exists_measurable_map_eq_unitInterval κ
  have hT' := hT.measurable_mk
  have hTl : P.map (hT.mk T) = μ.map J := by rw [← hl]; exact Measure.map_congr hT.ae_eq_mk.symm
  have hp : Measurable fun q : Ω × I => (hT.mk T q.1, q.2) := (hT'.comp measurable_fst).prodMk measurable_snd
  have hpl : (P.prod (volume : Measure I)).map (fun q => (hT.mk T q.1, q.2)) = (μ.map J).prod volume := by
    have := Measure.map_prod_map P (volume : Measure I) hT' measurable_id
    rw [Measure.map_id, hTl] at this
    exact this.symm
  have : IsProbabilityMeasure (μ.map J) := (Measure.isProbabilityMeasure_map_iff hJ.aemeasurable).2 inferInstance
  refine ⟨fun q => g (hT.mk T q.1) q.2, hg.comp hp, ?_, ?_⟩
  · have e : (fun q : Ω × I => g (hT.mk T q.1) q.2) = Function.uncurry g ∘ fun q => (hT.mk T q.1, q.2) := rfl
    rw [e, ← Measure.map_map hg hp, hpl]
    have e2 : ((μ.map J).prod (volume : Measure I)).map (Function.uncurry g) = (μ.map J).bind κ := by
      ext B hB
      rw [Measure.map_apply hg hB, Measure.prod_apply (hg hB), Measure.bind_apply hB (Kernel.aemeasurable _)]
      refine lintegral_congr fun y => ?_
      have hy : Measurable (g y) := hg.comp measurable_prodMk_left
      rw [← hgκ y, Measure.map_apply hy hB]; rfl
    rw [e2]
    exact (condDistrib_comp_map hJ.aemeasurable aemeasurable_id).trans Measure.map_id
  · have h1 := S16RA.ae_fibre (μ := μ) hJ (J := (id : Y → Y)) measurable_id (p := fun _ => True) (Eventually.of_forall fun _ => trivial)
    have hS : MeasurableSet {q : Y × I | J (g q.1 q.2) = q.1} := measurableSet_eq_fun (hJ.comp hg) measurable_fst
    have h2 : ∀ᵐ q ∂(μ.map J).prod (volume : Measure I), q ∈ {q : Y × I | J (g q.1 q.2) = q.1} := by
      refine (Measure.ae_prod_mem_iff_ae_ae_mem hS).2 (h1.mono fun y hy => ?_)
      have h3 : ∀ᵐ r ∂κ y, J r = y := hy.mono fun r h => h.2
      rw [← hgκ y] at h3
      have hy : Measurable (g y) := hg.comp measurable_prodMk_left
      exact ae_of_ae_map hy.aemeasurable h3
    rw [← hpl] at h2
    filter_upwards [ae_of_ae_map hp.aemeasurable h2, ae_add (ν := (volume : Measure I)) hT.ae_eq_mk] with q h3 h4
    exact h3.trans h4.symm

/-- **The sample in the right chart.** `act` is a jointly Borel action of `ℂˣ`, `r` a Borel radius which follows it on `μ`-almost all points, and `S` has the law
`μ` on invariant events. -/
theorem exists_sample {Ω X : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ] {act : ℂ → X → X} {r : X → ℝ} (hA : Measurable fun q : ℂ × X => act q.1 q.2)
    (hAA : ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → ∀ p, act b (act a p) = act (a * b) p) (h1 : ∀ p, act 1 p = p) (hr : Measurable r) (h0 : ∀ p, 0 < r p)
    (hμ : ∀ᵐ p ∂μ, ∀ s : ℂ, s ≠ 0 → r (act s p) = r p / ‖s‖) {S : Ω → X} (hS : AEMeasurable S P)
    (inv : ∀ D : Set X, MeasurableSet D → (∀ s : ℂ, s ≠ 0 → ∀ p, act s p ∈ D ↔ p ∈ D) → P.map S D = μ D) :
    ∃ f : Ω × I → X, Measurable f ∧ (P.prod volume).map f = μ ∧ ∀ᵐ q ∂P.prod (volume : Measure I), ∃ a : ℂ, a ≠ 0 ∧ S q.1 = act a (f q) := by
  obtain ⟨J, E, hJ, hE, h2, h3, h4⟩ := S16RA.exists_invariant hA hAA h1 hr h0
  have hE1 : ∀ᵐ q ∂μ, q ∈ E := hμ.mono fun q hq => h3 q hq
  have hE2 : ∀ᵐ ω ∂P, S ω ∈ E := by
    refine ae_of_ae_map (p := fun x => x ∈ E) hS ?_
    have := inv Eᶜ hE.compl fun s hs p => not_congr (h2 s hs p).2
    exact measure_eq_zero_iff_ae_notMem.1 (this.trans (measure_eq_zero_iff_ae_notMem.2 (hE1.mono fun q hq h' => h' hq))) |>.mono fun q hq => not_not.1 hq
  have hJl : P.map (J ∘ S) = μ.map J := by
    rw [← AEMeasurable.map_map_of_aemeasurable hJ.aemeasurable hS]
    refine Measure.ext fun B hB => ?_
    rw [Measure.map_apply hJ hB, Measure.map_apply hJ hB]
    exact inv _ (hJ hB) fun s hs p => by rw [mem_preimage, mem_preimage, (h2 s hs p).1]
  obtain ⟨f, hf, hfl, hfJ⟩ := exists_lift hJ (hJ.comp_aemeasurable hS) hJl
  refine ⟨f, hf, hfl, ?_⟩
  rw [← hfl] at hE1
  filter_upwards [hfJ, ae_of_ae_map hf.aemeasurable hE1, ae_add hE2] with q e1 e2 e3
  exact h4 _ e2 _ e3 e1

end MoT.Full
