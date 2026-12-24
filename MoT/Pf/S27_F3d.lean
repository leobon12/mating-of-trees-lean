import MoT.Pf.S27_F3c

/-!
# 27.F3 (c): the strong Markov property of the marked path
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MeasurableSpace
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S27_F3

open MoT.Lev MoT.Sec27 MoT.Pf.S27_F1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}
variable {𝓓 : Type*} [MeasurableSpace 𝓓] {D : ℝ≥0 → Ω → 𝓓} {K : Kernel ℝ 𝓓} [IsMarkovKernel K]
variable {Q : Ω → Measure (ℝ≥0 × ℝ × 𝓓)}

lemma measurable_counts [CountablyGenerated (ℝ × 𝓓)] : Measurable (counts (𝓓 := 𝓓)) :=
  Measurable.of_eval fun c => (Measure.measurable_coe (measurableSet_cbox c)).ennreal_toReal

lemma rep_mem_goodm (hR : Rep K p X D Q P) : ∀ᵐ ω ∂P, Q ω ∈ goodm ∧ ∀ s, shiftQ s (Q ω) ∈ goodm := by
  filter_upwards [hR.ae] with ω h
  have hg := h.1
  rw [h.2] at hg
  have h2 : ∀ s, shiftQ s (Q ω) ∈ goodm := fun s => by
    rw [h.2]
    exact marks_mem_goodm hg s
  refine ⟨?_, h2⟩
  have := h2 0
  rwa [h.2, shiftQ_zero_marks hg.cad, ← h.2] at this

/-- The counts after the times `s n`, which decrease to `s`, converge to the counts after `s`. -/
lemma tendsto_counts [CountablyGenerated (ℝ × 𝓓)] {μ : Measure (ℝ≥0 × ℝ × 𝓓)} (hμ : μ ∈ goodm) {s : ℝ≥0}
    {u : ℕ → ℝ≥0} (hu : ∀ n, s < u n) (hlim : Tendsto u atTop (𝓝 s)) (c : ℝ≥0 × ℕ × Finset ℕ) :
    Tendsto (fun n => counts (shiftQ (u n) μ) c) atTop (𝓝 (counts (shiftQ s μ) c)) := by
  obtain ⟨b, m, F⟩ := c
  set R : Set (ℝ × 𝓓) := (Ioi (un m) ×ˢ univ) ∩ cyl F with hR
  have hRm : MeasurableSet R := (measurableSet_Ioi.prod .univ).inter (measurableSet_cyl F)
  have e : ∀ v, counts (shiftQ v μ) (b, m, F) = (μ (Ioc v (v + b) ×ˢ R)).toReal := fun v => by
    show (shiftQ v μ (Ioc 0 b ×ˢ R)).toReal = _
    rw [shiftQ_box v b μ hRm]
  simp only [e]
  set B : Set (ℝ≥0 × ℝ × 𝓓) := bx (s + 1 + b) m with hB
  have hsub : ∀ v, s ≤ v → v ≤ s + 1 → Ioc v (v + b) ×ˢ R ⊆ B := fun v _ h2 =>
    prod_mono (Ioc_subset_Ioc zero_le (add_le_add h2 le_rfl)) inter_subset_left
  have hBfin : μ B ≠ ⊤ := hμ.1 _ _
  have hfin : μ (Ioc s (s + b) ×ˢ R) ≠ ⊤ :=
    ne_top_of_le_ne_top hBfin (measure_mono (hsub s le_rfl le_self_add))
  refine (ENNReal.tendsto_toReal hfin).comp ?_
  have hev : ∀ᶠ n in atTop, u n ≤ s + 1 :=
    (hlim.eventually_lt_const (lt_add_of_pos_right s one_pos)).mono fun n h => h.le
  refine tendsto_measure_of_tendsto_indicator atTop (fun n => measurableSet_Ioc.prod hRm) (measurableSet_bx _ _)
    hBfin (hev.mono fun n h => hsub _ (hu n).le h) fun q => ?_
  by_cases hq : q.2 ∈ R
  swap
  · exact Eventually.of_forall fun n => by simp [mem_prod, hq]
  by_cases h1 : q.1 ≤ s
  · refine Eventually.of_forall fun n => ?_
    simp only [mem_prod, mem_Ioc, hq, and_true]
    exact iff_of_false (fun h => absurd (h.1.trans_le h1) (hu n).not_gt) fun h => absurd h.1 h1.not_gt
  rw [not_le] at h1
  have h3 : ∀ᶠ n in atTop, u n < q.1 := hlim.eventually_lt_const h1
  by_cases h2 : q.1 ≤ s + b
  · filter_upwards [h3] with n hn
    simp only [mem_prod, mem_Ioc, hq, and_true]
    exact iff_of_true ⟨hn, h2.trans (add_le_add (hu n).le le_rfl)⟩ ⟨h1, h2⟩
  · rw [not_le] at h2
    have h4 : ∀ᶠ n in atTop, u n + b < q.1 := (hlim.add_const b).eventually_lt_const h2
    filter_upwards [h4] with n hn
    simp only [mem_prod, mem_Ioc, hq, and_true]
    exact iff_of_false (fun h => absurd h.2 hn.not_ge) fun h => absurd h.2 h2.not_ge

lemma strong_of_rep [StandardBorelSpace 𝓓] (hR : Rep K p X D Q P) {𝓕 : Filtration ℝ≥0 mΩ} (h𝓕 : IsMarkedFilt 𝓕 X D P) (S : Ω → ℝ≥0)
    (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) :
    IdentDistrib (fun ω => markedAfter (path X ω) (fun r => D r ω) (S ω))
        (fun ω => markedAfter (path X ω) (fun r => D r ω) 0) P P ∧
      Indep hS.measurableSpace
        (MeasurableSpace.comap (fun ω => markedAfter (path X ω) (fun r => D r ω) (S ω)) inferInstance) P := by
  have hQm : ∀ s, Measurable fun ω => shiftQ s (Q ω) := fun s => (measurable_shiftQ s).comp hR.meas
  have hgood := rep_mem_goodm hR
  have h := of_strong (Z := fun s ω => counts (shiftQ s (Q ω))) (fun s => measurable_counts.comp (hQm s))
    (fun d => indep_comap_ae (W := fun ω => markedAfter (path X ω) (fun r => D r ω) d) (h := fun z => counts z.2)
      (measurable_counts.comp measurable_snd)
      ((markedAfter_ae hR d).mono fun ω h => (congrArg (fun z => counts z.2) h).symm) (h𝓕.indep d))
    (fun d => ((ident_shift hR d).comp measurable_counts).trans ((ident_shift hR 0).comp measurable_counts).symm) hS
    (hgood.mono fun ω h c => tendsto_counts h.1 (fun n => lt_up n _) (tendsto_up _) c)
  set Sh : Ω → Measure (ℝ≥0 × ℝ × 𝓓) := fun ω => shiftQ (S ω) (Q ω) with hSh
  have hShg : ∀ᵐ ω ∂P, Sh ω ∈ goodm := hgood.mono fun ω h => h.2 _
  have hSh0g : ∀ᵐ ω ∂P, shiftQ 0 (Q ω) ∈ goodm := hgood.mono fun ω h => h.2 _
  have hShm : AEMeasurable Sh P := aemeasurable_of_counts hShg h.1.aemeasurable_fst
  have hset : ∀ V : Set (Measure (ℝ≥0 × ℝ × 𝓓)), MeasurableSet V → ∃ U : Set (ℝ≥0 × ℕ × Finset ℕ → ℝ),
      MeasurableSet U ∧ Sh ⁻¹' V =ᵐ[P] (fun ω => counts (Sh ω)) ⁻¹' U ∧
        (fun ω => shiftQ 0 (Q ω)) ⁻¹' V =ᵐ[P] (fun ω => counts (shiftQ 0 (Q ω))) ⁻¹' U := by
    intro V hV
    obtain ⟨U, hU, hVU⟩ := exists_counts_set hV
    exact ⟨U, hU, hShg.mono fun ω h => propext (hVU _ h), hSh0g.mono fun ω h => propext (hVU _ h)⟩
  have hlaw : IdentDistrib Sh (fun ω => shiftQ 0 (Q ω)) P P := by
    refine ⟨hShm, (hQm 0).aemeasurable, Measure.ext fun V hV => ?_⟩
    obtain ⟨U, hU, e1, e2⟩ := hset V hV
    rw [Measure.map_apply_of_aemeasurable hShm hV, Measure.map_apply (hQm 0) hV, measure_congr e1, measure_congr e2]
    exact h.1.measure_mem_eq hU
  have hind : Indep hS.measurableSpace (MeasurableSpace.comap Sh inferInstance) P := by
    have h2 := h.2
    rw [Indep_iff] at h2 ⊢
    rintro E B hE ⟨V, hV, rfl⟩
    obtain ⟨U, hU, e1, -⟩ := hset V hV
    rw [measure_congr e1, measure_congr (ae_eq_set_inter (Filter.EventuallyEq.rfl : E =ᵐ[P] E) e1)]
    exact h2 E _ hE ⟨U, hU, rfl⟩
  have hS' : (fun ω => markedAfter (path X ω) (fun r => D r ω) (S ω)) =ᵐ[P] fun ω => (pathOf p (Sh ω), Sh ω) := by
    filter_upwards [hR.ae] with ω h
    have hg := h.1
    rw [h.2] at hg
    rw [markedAfter_eq hg, hSh]
    simp only [← h.2]
  refine ⟨?_, indep_comap_ae (measurable_pair p) hS' hind⟩
  have hS'm : AEMeasurable (fun ω => markedAfter (path X ω) (fun r => D r ω) (S ω)) P :=
    ((measurable_pair p).comp_aemeasurable hShm).congr hS'.symm
  have h0 := markedAfter_ae hR 0
  have h0m : AEMeasurable (fun ω => markedAfter (path X ω) (fun r => D r ω) 0) P :=
    ((measurable_pair p).comp (hQm 0)).aemeasurable.congr h0.symm
  exact (IdentDistrib.of_ae_eq hS'm hS').trans ((hlaw.comp (measurable_pair p)).trans
    (IdentDistrib.of_ae_eq h0m h0).symm)

/-- **F3, the strong Markov property of the marked path.** -/
theorem f3_strong_markov_aux [StandardBorelSpace 𝓓] (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P)
    (hD : HasMarks K X D P) {𝓕 : Filtration ℝ≥0 mΩ} (h𝓕 : IsMarkedFilt 𝓕 X D P) (S : Ω → ℝ≥0)
    (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) :
    IdentDistrib (fun ω => markedAfter (path X ω) (fun r => D r ω) (S ω))
        (fun ω => markedAfter (path X ω) (fun r => D r ω) 0) P P ∧
      Indep hS.measurableSpace
        (MeasurableSpace.comap (fun ω => markedAfter (path X ω) (fun r => D r ω) (S ω)) inferInstance) P := by
  obtain ⟨Q, hR⟩ := exists_rep hp hX hD
  exact strong_of_rep hR h𝓕 S hS

end MoT.Pf.S27_F3
