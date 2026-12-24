import MoT.POIAI

/-!
# 35.S1, part A: the marked jumps are a Poisson process, for marks in any measurable space

27.F1(a) (`Pf.S27_F1.f1_marked_poisson`) asks for a standard Borel space of marks and for marks which are jointly measurable in time and
sample. Here the space of marks is arbitrary and only the point measure of the marked jumps is measurable. The proof is that of 27.F1(a), on
the completion of the probability space: a mark at a measurable label is measurable there, by its conditional law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S1

open MoT.Lev
/-- If the outer measures of the two parts of a measurable set add up, the parts are measurable up to null sets. -/
theorem nullMeasurable_of_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {E S : Set Ω} (hE : MeasurableSet E)
    (h : P (E ∩ S) + P (E ∩ Sᶜ) = P E) : NullMeasurableSet (E ∩ S) P := by
  set T := toMeasurable P (E ∩ S) ∩ E with hT
  set T' := toMeasurable P (E ∩ Sᶜ) ∩ E with hT'
  have hTm : MeasurableSet T := (measurableSet_toMeasurable _ _).inter hE
  have hTm' : MeasurableSet T' := (measurableSet_toMeasurable _ _).inter hE
  have h1 : E ∩ S ⊆ T := fun x hx => ⟨subset_toMeasurable _ _ hx, hx.1⟩
  have h1' : E ∩ Sᶜ ⊆ T' := fun x hx => ⟨subset_toMeasurable _ _ hx, hx.1⟩
  have h2 : P T = P (E ∩ S) := le_antisymm ((measure_mono inter_subset_left).trans (measure_toMeasurable _).le) (measure_mono h1)
  have h2' : P T' = P (E ∩ Sᶜ) := le_antisymm ((measure_mono inter_subset_left).trans (measure_toMeasurable _).le) (measure_mono h1')
  have hU : T ∪ T' = E := by
    refine Subset.antisymm (union_subset inter_subset_right inter_subset_right) fun x hx => ?_
    by_cases hs : x ∈ S
    · exact Or.inl (h1 ⟨hx, hs⟩)
    · exact Or.inr (h1' ⟨hx, hs⟩)
  have h3 : P (T ∩ T') = 0 := by
    have := measure_union_add_inter (μ := P) T hTm'
    rw [hU, h2, h2', h] at this
    have h5 : P E + P (T ∩ T') = P E + 0 := by rw [this, add_zero]
    exact (ENNReal.add_right_inj (measure_ne_top P E)).1 h5
  refine NullMeasurableSet.congr hTm.nullMeasurableSet ?_
  have h4 : ∀ᵐ x ∂P, x ∉ T ∩ T' := measure_eq_zero_iff_ae_notMem.1 h3
  filter_upwards [h4] with x hx
  refine propext ⟨fun hxT => ⟨hxT.2, ?_⟩, fun hxS => h1 hxS⟩
  by_contra hs
  exact hx ⟨hxT, h1' ⟨hxT.2, hs⟩⟩

/-- The identity from the completion. -/
def ofC {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) : NullMeasurableSpace Ω P → Ω := fun ω => ω

/-- The identity from the completion preserves the measure. -/
theorem measurePreserving_ofC {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) : MeasurePreserving (ofC P) P.completion P := by
  have hj : Measurable (ofC P) := fun s hs => (hs.nullMeasurableSet : NullMeasurableSet s P)
  refine ⟨hj, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hj hs]
  exact Measure.completion_apply P s

theorem identDistrib_ofC {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {f : Ω → S} (hf : AEMeasurable f P) :
    IdentDistrib f (f ∘ ofC P) P P.completion := by
  have h := measurePreserving_ofC P
  have hf' : AEMeasurable f (P.completion.map (ofC P)) := by rw [h.map_eq]; exact hf
  refine ⟨hf, hf'.comp_aemeasurable h.measurable.aemeasurable, ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable hf' h.measurable.aemeasurable, h.map_eq]

/-- **From the points to the marked points**, when the marks are measurable only up to null sets. -/
theorem marked_null {Ω S T ι : Type*} {𝓢 mΩ : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSpace T] [Countable ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Measure S} [SigmaFinite M] {K : Kernel S T} [IsMarkovKernel K] (h𝓢 : 𝓢 ≤ mΩ) {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet[𝓢] (E i)) {x : ι → Ω → S} (hx : ∀ i, Measurable[𝓢] (x i)) {y : ι → Ω → T}
    (hy : ∀ i A, MeasurableSet A → NullMeasurableSet (y i ⁻¹' A) P)
    (hN : AEMeasurable (fun ω => Measure.sum fun i => (E i).indicator (fun ω => Measure.dirac (x i ω)) ω) P)
    (hN' : AEMeasurable (fun ω => Measure.sum fun i => (E i).indicator (fun ω => Measure.dirac (x i ω, y i ω)) ω) P)
    (h : IsPoisson (fun ω => Measure.sum fun i => (E i).indicator (fun ω => Measure.dirac (x i ω)) ω) M P)
    (hc : ∀ (F : Finset ι) (A : ι → Set T), (∀ i, MeasurableSet (A i)) → ∀ G, MeasurableSet[𝓢] G → (∀ i ∈ F, G ⊆ E i) →
      P (G ∩ {ω | ∀ i ∈ F, y i ω ∈ A i}) = ∫⁻ ω in G, ∏ i ∈ F, K (x i ω) (A i) ∂P) :
    IsPoisson (fun ω => Measure.sum fun i => (E i).indicator (fun ω => Measure.dirac (x i ω, y i ω)) ω) (M ⊗ₘ K) P := by
  have hP := measurePreserving_ofC P
  have h1 := MoT.POIA.of_identDistrib h (identDistrib_ofC hN)
  have h2 := (identDistrib_ofC hN').symm
  refine MoT.POIA.of_identDistrib ?_ h2
  refine MoT.POIA.marked_aux (Ω := NullMeasurableSpace Ω P) (P := P.completion) (𝓢 := 𝓢.comap (ofC P)) (E := E) (x := x) (y := y) ?_ ?_ ?_ ?_ h1 ?_
  · rintro s ⟨s, hs, rfl⟩
    exact hP.measurable (h𝓢 _ hs)
  · exact fun i => ⟨E i, hE i, rfl⟩
  · rintro i s hs
    exact ⟨x i ⁻¹' s, hx i hs, rfl⟩
  · exact fun i A hA => hy i A hA
  · rintro F A hA G ⟨G, hG, rfl⟩ hGE
    have hm : Measurable fun ω => ∏ i ∈ F, K (x i ω) (A i) :=
      Finset.measurable_prod _ fun i _ => (K.measurable_coe (hA i)).comp ((hx i).mono h𝓢 le_rfl)
    refine (Measure.completion_apply P _).trans ((hc F A hA G hG hGE).trans ?_)
    conv_lhs => rw [← hP.map_eq]
    rw [setLIntegral_map (h𝓢 _ hG) hm hP.measurable]
    rfl

end MoT.S35S1
