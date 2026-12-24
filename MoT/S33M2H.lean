import MoT.POIAI

/-!
# 33.M2, part H: marks

If the marks of a countable family of points are, given `𝓢`, independent with laws `K (point)`, then the law of the marked point measure,
jointly with a further `𝓢`-measurable variable, depends only on the joint law of that variable and the point measure without marks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M2

open MoT.Lev MoT.POIA

variable {S T ι : Type*} [MeasurableSpace S] [MeasurableSpace T] [Countable ι] {K : Kernel S T} [IsMarkovKernel K]

/-- The points `x i` which exist (`ω ∈ E i`). -/
def pts {Ω S : Type*} [MeasurableSpace S] (E : ι → Set Ω) (x : ι → Ω → S) (ω : Ω) : Measure S :=
  Measure.sum fun i => (E i).indicator (fun ω => Measure.dirac (x i ω)) ω

omit [Countable ι] in
theorem lintegral_pts {Ω : Type*} (E : ι → Set Ω) (x : ι → Ω → S) {f : S → ℝ≥0∞} (hf : Measurable f) (ω : Ω) :
    ∫⁻ z, f z ∂pts E x ω = ∑' i, (E i).indicator (fun ω => f (x i ω)) ω := by
  rw [pts, lintegral_sum_measure]
  refine tsum_congr fun i => ?_
  by_cases hω : ω ∈ E i
  · simp only [indicator_of_mem hω, lintegral_dirac' _ hf]
  · simp only [indicator_of_notMem hω, lintegral_zero_measure]

theorem measurable_pts {Ω : Type*} [MeasurableSpace Ω] {E : ι → Set Ω} (hE : ∀ i, MeasurableSet (E i)) {x : ι → Ω → S}
    (hx : ∀ i, Measurable (x i)) : Measurable (pts E x) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have h : ∀ ω, pts E x ω A = ∑' i, (E i).indicator (fun ω => A.indicator (1 : S → ℝ≥0∞) (x i ω)) ω := fun ω => by
    rw [← lintegral_indicator_one hA, lintegral_pts E x (measurable_one.indicator hA)]
  simp_rw [h]
  exact Measurable.tsum fun i => ((measurable_one.indicator hA).comp (hx i)).indicator (hE i)

/-- The conditional Laplace functional of the marked points. -/
theorem lap_pts {Ω : Type*} {𝓢 mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (h𝓢 : 𝓢 ≤ mΩ) {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet[𝓢] (E i)) {x : ι → Ω → S} (hx : ∀ i, Measurable[𝓢] (x i)) {y : ι → Ω → T} (hy : ∀ i, Measurable (y i))
    (hc : ∀ (F : Finset ι) (A : ι → Set T), (∀ i, MeasurableSet (A i)) → ∀ G, MeasurableSet[𝓢] G → (∀ i ∈ F, G ⊆ E i) →
      P (G ∩ {ω | ∀ i ∈ F, y i ω ∈ A i}) = ∫⁻ ω in G, ∏ i ∈ F, K (x i ω) (A i) ∂P)
    {G : Set Ω} (hG : MeasurableSet[𝓢] G) {f : S × T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in G, nexp (∫⁻ z, f z ∂pts E (fun i ω => (x i ω, y i ω)) ω) ∂P = ∫⁻ ω in G, nexp (∫⁻ z, gK K f z ∂pts E x ω) ∂P := by
  classical
  have hE' : ∀ i, MeasurableSet (E i) := fun i => h𝓢 _ (hE i)
  have hx' : ∀ i, Measurable (x i) := fun i => (hx i).mono h𝓢 le_rfl
  have hg := measurable_gK (K := K) hf
  have ha : ∀ i, Measurable fun ω => f (x i ω, y i ω) := fun i => hf.comp ((hx' i).prodMk (hy i))
  have hb : ∀ i, Measurable fun ω => gK K f (x i ω) := fun i => hg.comp (hx' i)
  -- finitely many points
  have hfin : ∀ F : Finset ι, ∫⁻ ω in G, nexp (∑ i ∈ F, (E i).indicator (fun ω => f (x i ω, y i ω)) ω) ∂P =
      ∫⁻ ω in G, nexp (∑ i ∈ F, (E i).indicator (fun ω => gK K f (x i ω)) ω) ∂P := by
    intro F
    let C : Finset ι → Set Ω := fun t => (⋂ i ∈ t, E i) ∩ ⋂ i ∈ F \ t, (E i)ᶜ
    have hsplit : ∀ (a : ι → Ω → ℝ≥0∞) (ω : Ω), nexp (∑ i ∈ F, (E i).indicator (a i) ω) =
        ∑ t ∈ F.powerset, (C t).indicator (fun ω => ∏ i ∈ t, nexp (a i ω)) ω := by
      intro a ω
      have h1 : ∀ i, nexp ((E i).indicator (a i) ω) = (E i).indicator (fun ω => nexp (a i ω)) ω + (E i)ᶜ.indicator 1 ω := by
        intro i
        by_cases hω : ω ∈ E i <;> simp [hω]
      rw [nexp_sum]
      simp_rw [h1]
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hω : ω ∈ C t
      · rw [indicator_of_mem hω]
        have h2 := mem_iInter₂.1 hω.1
        have h3 := mem_iInter₂.1 hω.2
        rw [Finset.prod_eq_one (s := F \ t) fun i hi => by rw [indicator_of_mem (h3 i hi)]; rfl, mul_one]
        exact Finset.prod_congr rfl fun i hi => indicator_of_mem (h2 i hi) _
      · rw [indicator_of_notMem hω]
        by_cases h2 : ω ∈ ⋂ i ∈ t, E i
        · have h3 : ω ∉ ⋂ i ∈ F \ t, (E i)ᶜ := fun h3 => hω ⟨h2, h3⟩
          simp only [mem_iInter, not_forall] at h3
          obtain ⟨i, hi, h4⟩ := h3
          rw [Finset.prod_eq_zero (s := F \ t) hi (indicator_of_notMem h4 _), mul_zero]
        · simp only [mem_iInter, not_forall] at h2
          obtain ⟨i, hi, h4⟩ := h2
          rw [Finset.prod_eq_zero (s := t) hi (indicator_of_notMem h4 _), zero_mul]
    have hCm : ∀ t : Finset ι, MeasurableSet[𝓢] (C t) := fun t =>
      @MeasurableSet.inter _ 𝓢 _ _ (@Finset.measurableSet_biInter _ _ 𝓢 _ t fun i _ => hE i)
        (@Finset.measurableSet_biInter _ _ 𝓢 _ (F \ t) fun i _ => @MeasurableSet.compl _ _ 𝓢 (hE i))
    have hkey : ∀ a : ι → Ω → ℝ≥0∞, (∀ i, Measurable (a i)) →
        ∫⁻ ω in G, nexp (∑ i ∈ F, (E i).indicator (a i) ω) ∂P = ∑ t ∈ F.powerset, ∫⁻ ω in C t ∩ G, ∏ i ∈ t, nexp (a i ω) ∂P := by
      intro a ha
      simp_rw [hsplit a]
      have hm : ∀ t ∈ F.powerset, Measurable ((C t).indicator fun ω => ∏ i ∈ t, nexp (a i ω)) := fun t _ =>
        (Finset.measurable_fun_prod _ fun i _ => measurable_nexp.comp (ha i)).indicator (h𝓢 _ (hCm t))
      rw [lintegral_finsetSum _ hm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [lintegral_indicator (h𝓢 _ (hCm t)), Measure.restrict_restrict (h𝓢 _ (hCm t))]
    rw [hkey _ ha, hkey _ hb]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h1 := marked_fin h𝓢 hx hy hc t (G := C t ∩ G) (@MeasurableSet.inter _ 𝓢 _ _ (hCm t) hG)
      (fun i hi ω hω => mem_iInter₂.1 hω.1.1 i hi) (u := fun z => nexp (f z)) (measurable_nexp.comp hf)
    rw [h1]
    simp_rw [nexp_gK]
  -- the limit over the finite sets
  obtain ⟨e, he⟩ := exists_injective_nat ι
  let F : ℕ → Finset ι := fun n => (((Finset.range n).finite_toSet.preimage he.injOn)).toFinset
  have hFt : Tendsto F atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun m n hmn i hi => ?_) fun i => ⟨e i + 1, ?_⟩
    · simp only [F, Finite.mem_toFinset, mem_preimage, Finset.coe_range, mem_Iio] at hi ⊢
      omega
    · simp [F]
  have hlim : ∀ a : ι → Ω → ℝ≥0∞, (∀ i, Measurable (a i)) →
      Tendsto (fun n => ∫⁻ ω in G, nexp (∑ i ∈ F n, (E i).indicator (a i) ω) ∂P) atTop
        (𝓝 (∫⁻ ω in G, nexp (∑' i, (E i).indicator (a i) ω) ∂P)) := by
    intro a ha
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (fun n => .of_forall fun ω => nexp_le_one _) ?_
      (.of_forall fun ω => ?_)
    · exact measurable_nexp.comp (Finset.measurable_fun_sum _ fun i _ => (ha i).indicator (hE' i))
    · simp
    · exact (continuous_nexp.tendsto _).comp ((ENNReal.summable.hasSum).comp hFt)
  simp_rw [lintegral_pts E _ hf, lintegral_pts E _ hg]
  refine tendsto_nhds_unique (hlim _ ha) ?_
  simp_rw [hfin]
  exact hlim _ hb

/-- **The law of the marked points** depends only on the law of the points without marks. -/
theorem marks_law {Ω Ω' V : Type*} {𝓢 mΩ : MeasurableSpace Ω} {𝓢' mΩ' : MeasurableSpace Ω'} [MeasurableSpace V] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (h𝓢 : 𝓢 ≤ mΩ) (h𝓢' : 𝓢' ≤ mΩ')
    {E : ι → Set Ω} (hE : ∀ i, MeasurableSet[𝓢] (E i)) {x : ι → Ω → S} (hx : ∀ i, Measurable[𝓢] (x i)) {y : ι → Ω → T}
    (hy : ∀ i, Measurable (y i))
    (hc : ∀ (F : Finset ι) (A : ι → Set T), (∀ i, MeasurableSet (A i)) → ∀ G, MeasurableSet[𝓢] G → (∀ i ∈ F, G ⊆ E i) →
      P (G ∩ {ω | ∀ i ∈ F, y i ω ∈ A i}) = ∫⁻ ω in G, ∏ i ∈ F, K (x i ω) (A i) ∂P)
    {E' : ι → Set Ω'} (hE' : ∀ i, MeasurableSet[𝓢'] (E' i)) {x' : ι → Ω' → S} (hx' : ∀ i, Measurable[𝓢'] (x' i)) {y' : ι → Ω' → T}
    (hy' : ∀ i, Measurable (y' i))
    (hc' : ∀ (F : Finset ι) (A : ι → Set T), (∀ i, MeasurableSet (A i)) → ∀ G, MeasurableSet[𝓢'] G → (∀ i ∈ F, G ⊆ E' i) →
      P' (G ∩ {ω | ∀ i ∈ F, y' i ω ∈ A i}) = ∫⁻ ω in G, ∏ i ∈ F, K (x' i ω) (A i) ∂P')
    {Z : Ω → V} (hZ : Measurable[𝓢] Z) {Z' : Ω' → V} (hZ' : Measurable[𝓢'] Z')
    (h : IdentDistrib (fun ω => (Z ω, pts E x ω)) (fun ω => (Z' ω, pts E' x' ω)) P P') :
    IdentDistrib (fun ω => (Z ω, pts E (fun i ω => (x i ω, y i ω)) ω)) (fun ω => (Z' ω, pts E' (fun i ω => (x' i ω, y' i ω)) ω)) P P' := by
  have m1 : Measurable fun ω => (Z ω, pts E (fun i ω => (x i ω, y i ω)) ω) :=
    (hZ.mono h𝓢 le_rfl).prodMk (measurable_pts (fun i => h𝓢 _ (hE i)) fun i => ((hx i).mono h𝓢 le_rfl).prodMk (hy i))
  have m2 : Measurable fun ω => (Z' ω, pts E' (fun i ω => (x' i ω, y' i ω)) ω) :=
    (hZ'.mono h𝓢' le_rfl).prodMk (measurable_pts (fun i => h𝓢' _ (hE' i)) fun i => ((hx' i).mono h𝓢' le_rfl).prodMk (hy' i))
  refine ⟨m1.aemeasurable, m2.aemeasurable, ?_⟩
  have := Measure.isFiniteMeasure_map P fun ω => (Z ω, pts E (fun i ω => (x i ω, y i ω)) ω)
  refine Measure.ext_prod fun {B C} hB hC => ?_
  -- for fixed `B` both sides are laws of random measures
  let μ : Measure (Measure (S × T)) := (P.restrict (Z ⁻¹' B)).map (pts E fun i ω => (x i ω, y i ω))
  let ν : Measure (Measure (S × T)) := (P'.restrict (Z' ⁻¹' B)).map (pts E' fun i ω => (x' i ω, y' i ω))
  have n1 : Measurable (pts E fun i ω => (x i ω, y i ω)) := measurable_snd.comp m1
  have n2 : Measurable (pts E' fun i ω => (x' i ω, y' i ω)) := measurable_snd.comp m2
  have : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hμν : μ = ν := by
    refine ext_measure fun f hf => ?_
    rw [lintegral_map (measurable_nexp_int hf) n1, lintegral_map (measurable_nexp_int hf) n2,
      lap_pts h𝓢 hE hx hy hc (hZ hB) hf, lap_pts h𝓢' hE' hx' hy' hc' (hZ' hB) hf]
    have hg := measurable_gK (K := K) hf
    have hu : Measurable fun q : V × Measure S => B.indicator (1 : V → ℝ≥0∞) q.1 * nexp (∫⁻ z, gK K f z ∂q.2) :=
      ((measurable_one.indicator hB).comp measurable_fst).mul ((measurable_nexp_int hg).comp measurable_snd)
    have h1 := (h.comp hu).lintegral_eq
    simp only [Function.comp_def] at h1
    have e : (fun ω => B.indicator (1 : V → ℝ≥0∞) (Z ω) * nexp (∫⁻ z, gK K f z ∂pts E x ω)) =
        (Z ⁻¹' B).indicator fun ω => nexp (∫⁻ z, gK K f z ∂pts E x ω) := by
      funext ω
      by_cases hω : Z ω ∈ B
      · rw [indicator_of_mem hω, indicator_of_mem (show ω ∈ Z ⁻¹' B from hω), Pi.one_apply, one_mul]
      · rw [indicator_of_notMem hω, indicator_of_notMem (show ω ∉ Z ⁻¹' B from hω), zero_mul]
    rw [e, lintegral_indicator (h𝓢 _ (hZ hB))] at h1
    have e' : (fun ω => B.indicator (1 : V → ℝ≥0∞) (Z' ω) * nexp (∫⁻ z, gK K f z ∂pts E' x' ω)) =
        (Z' ⁻¹' B).indicator fun ω => nexp (∫⁻ z, gK K f z ∂pts E' x' ω) := by
      funext ω
      by_cases hω : Z' ω ∈ B
      · rw [indicator_of_mem hω, indicator_of_mem (show ω ∈ Z' ⁻¹' B from hω), Pi.one_apply, one_mul]
      · rw [indicator_of_notMem hω, indicator_of_notMem (show ω ∉ Z' ⁻¹' B from hω), zero_mul]
    rw [e', lintegral_indicator (h𝓢' _ (hZ' hB))] at h1
    exact h1
  have h2 := congrArg (fun ρ => ρ C) hμν
  simp only [μ, ν] at h2
  rw [Measure.map_apply n1 hC, Measure.map_apply n2 hC, Measure.restrict_apply (n1 hC), Measure.restrict_apply (n2 hC)] at h2
  rw [Measure.map_apply m1 (hB.prod hC), Measure.map_apply m2 (hB.prod hC)]
  convert h2 using 2 <;> · ext ω; simp only [mem_preimage, mem_prod, mem_inter_iff]; tauto

end MoT.S33M2
