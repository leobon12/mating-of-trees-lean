import MoT.Pf.S27_F3a

/-!
# 27.F3 (a): the filtration of the marked process and the strong Markov property

The strong Markov property is proved for every family of random vectors `Z s`, independent of the past at `s`, with a law
which does not depend on `s`, and which is right continuous along the dyadic times above the stopping time. It is used for
the increments of the path and for the numbers of marked jumps in boxes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S27_F3

open MoT.Lev MoT.Sec27 MoT.Pf.S27_F1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}
variable {𝓓 : Type*} [MeasurableSpace 𝓓] {D : ℝ≥0 → Ω → 𝓓} {K : Kernel ℝ 𝓓} [IsMarkovKernel K]
variable {Q : Ω → Measure (ℝ≥0 × ℝ × 𝓓)}

/-! ## Independence up to null sets -/

lemma indep_comap_ae {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] {m : MeasurableSpace Ω} {W : Ω → β}
    {Z : Ω → γ} {h : β → γ} (hh : Measurable h) (hZ : Z =ᵐ[P] fun ω => h (W ω))
    (hi : Indep m (MeasurableSpace.comap W inferInstance) P) : Indep m (MeasurableSpace.comap Z inferInstance) P := by
  rw [Indep_iff] at hi ⊢
  rintro A B hA ⟨U, hU, rfl⟩
  have e : Z ⁻¹' U =ᵐ[P] W ⁻¹' (h ⁻¹' U) := by
    filter_upwards [hZ] with ω hω
    exact propext (show Z ω ∈ U ↔ h (W ω) ∈ U by rw [hω])
  rw [measure_congr e, measure_congr (ae_eq_set_inter (Filter.EventuallyEq.rfl : A =ᵐ[P] A) e)]
  exact hi A _ hA ⟨_, hh hU, rfl⟩

/-! ## The filtration -/

/-- The points up to `t`. -/
def past (Q : Ω → Measure (ℝ≥0 × ℝ × 𝓓)) (t : ℝ≥0) (ω : Ω) : Measure (ℝ≥0 × ℝ × 𝓓) := (Q ω).restrict (Iic t ×ˢ univ)

lemma measurable_past (hQ : Measurable Q) (t : ℝ≥0) : Measurable (past Q t) :=
  (measurable_restrict' (measurableSet_Iic.prod .univ)).comp hQ

/-- The points up to `t`, and the null sets. -/
def filt (P : Measure Ω) (Q : Ω → Measure (ℝ≥0 × ℝ × 𝓓)) (hQ : Measurable Q) : Filtration ℝ≥0 mΩ where
  seq t := MeasurableSpace.comap (past Q t) inferInstance ⊔
    MeasurableSpace.generateFrom {A | MeasurableSet A ∧ P A = 0}
  mono' s t hst := by
    refine sup_le_sup_right ?_ _
    have e : past Q s = (fun μ => μ.restrict (Iic s ×ˢ univ)) ∘ past Q t := by
      funext ω
      show (Q ω).restrict (Iic s ×ˢ univ) = ((Q ω).restrict (Iic t ×ˢ univ)).restrict (Iic s ×ˢ univ)
      rw [Measure.restrict_restrict (measurableSet_Iic.prod .univ),
        inter_eq_left.2 (prod_mono (Iic_subset_Iic.2 hst) Subset.rfl)]
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_restrict' (measurableSet_Iic.prod .univ)).comap_le
  le' t := sup_le (measurable_past hQ t).comap_le (MeasurableSpace.generateFrom_le fun _ h => h.1)

lemma null_filt (hQ : Measurable Q) (t : ℝ≥0) {A : Set Ω} (hA : MeasurableSet A) (h0 : P A = 0) :
    MeasurableSet[filt P Q hQ t] A :=
  le_sup_right (a := MeasurableSpace.comap (past Q t) inferInstance) _
    (MeasurableSpace.measurableSet_generateFrom ⟨hA, h0⟩)

/-- Every event of the filtration is almost surely an event of the points. -/
lemma exists_ae_of_filt (hQ : Measurable Q) (t : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[filt P Q hQ t] A) :
    ∃ A', MeasurableSet[MeasurableSpace.comap (past Q t) inferInstance] A' ∧ A =ᵐ[P] A' := by
  have hle : filt P Q hQ t ≤ eventuallyMeasurableSpace (MeasurableSpace.comap (past Q t) inferInstance) (ae P) := by
    refine sup_le (le_eventuallyMeasurableSpace (l := ae P) (m := MeasurableSpace.comap (past Q t) inferInstance))
      (MeasurableSpace.generateFrom_le fun B hB => ?_)
    exact ⟨∅, @MeasurableSet.empty _ (MeasurableSpace.comap (past Q t) inferInstance), ae_eq_empty.2 hB.2⟩
  obtain ⟨A', hA', e⟩ := hle A hA
  exact ⟨A', hA', e⟩

lemma meas_filt_of_ae {β : Type*} [MeasurableSpace β] (hQ : Measurable Q) (t : ℝ≥0) {f g : Ω → β}
    (hf : Measurable f) (hg : Measurable[filt P Q hQ t] g) (h : f =ᵐ[P] g) : Measurable[filt P Q hQ t] f := by
  intro B hB
  set Z := toMeasurable P {ω | f ω ≠ g ω} with hZ
  have hZm : MeasurableSet Z := measurableSet_toMeasurable _ _
  have hZ0 : P Z = 0 := by
    rw [hZ, measure_toMeasurable]
    exact ae_iff.1 h
  have e : f ⁻¹' B = (g ⁻¹' B \ Z) ∪ (f ⁻¹' B ∩ Z) := by
    ext ω
    by_cases hω : ω ∈ Z
    · simp [hω]
    · have : f ω = g ω := by
        by_contra hne
        exact hω (subset_toMeasurable _ _ hne)
      simp [hω, this]
  rw [e]
  refine MeasurableSet.union (MeasurableSet.diff (hg hB) (null_filt hQ t hZm hZ0)) ?_
  exact null_filt hQ t ((hf hB).inter hZm) (measure_mono_null inter_subset_right hZ0)

/-- The filtration is independent of the points after `t`. -/
lemma indep_filt (hR : Rep K p X D Q P) (t : ℝ≥0) :
    Indep (filt P Q hR.meas t) (MeasurableSpace.comap (fun ω => shiftQ t (Q ω)) inferInstance) P := by
  have h := indep_shift hR t
  rw [IndepFun_iff] at h
  rw [Indep_iff]
  intro A B hA hB
  obtain ⟨A', hA', e⟩ := exists_ae_of_filt hR.meas t hA
  rw [measure_congr e, measure_congr (ae_eq_set_inter e (Filter.EventuallyEq.rfl : B =ᵐ[P] B))]
  exact h A' B hA' hB

/-- The pair of the path and the points after `t`. -/
lemma markedAfter_ae (hR : Rep K p X D Q P) (t : ℝ≥0) :
    (fun ω => markedAfter (path X ω) (fun r => D r ω) t) =ᵐ[P]
      fun ω => (pathOf p (shiftQ t (Q ω)), shiftQ t (Q ω)) := by
  filter_upwards [hR.ae] with ω h
  have hg := h.1
  rw [h.2] at hg
  rw [markedAfter_eq hg, ← h.2]

lemma measurable_pair (p : ℝ) : Measurable fun μ : Measure (ℝ≥0 × ℝ × 𝓓) => (pathOf p μ, μ) :=
  (measurable_pathOf p).prodMk measurable_id

lemma isMarkedFilt_filt (hR : Rep K p X D Q P) (hXm : ∀ t, Measurable (X t)) :
    IsMarkedFilt (filt P Q hR.meas) X D P := by
  have hadap : ∀ t, Measurable[filt P Q hR.meas t] (X t) := by
    intro t
    have hg : Measurable[filt P Q hR.meas t] fun ω => pathOf p (past Q t ω) t :=
      (((measurable_pi_apply t).comp (measurable_pathOf p)).comp (comap_measurable (past Q t))).mono le_sup_left le_rfl
    refine meas_filt_of_ae hR.meas t (hXm t) hg ?_
    filter_upwards [hR.ae] with ω h
    exact (pathOf_past h.1 le_rfl).symm
  have hafter : ∀ t, Indep (filt P Q hR.meas t)
      (MeasurableSpace.comap (fun ω => markedAfter (path X ω) (fun r => D r ω) t) inferInstance) P := fun t =>
    indep_comap_ae (measurable_pair p) (markedAfter_ae hR t) (indep_filt hR t)
  refine ⟨⟨hadap, fun t => ?_, fun A hA h0 => null_filt hR.meas 0 hA h0⟩, fun t => ?_, hafter⟩
  · exact indep_comap_ae (W := fun ω => markedAfter (path X ω) (fun r => D r ω) t) (h := Prod.fst) measurable_fst
      (ae_eq_refl _) (hafter t)
  · refine ⟨past Q t, (comap_measurable (past Q t)).mono le_sup_left le_rfl, ?_⟩
    filter_upwards [hR.ae] with ω h
    show (Q ω).restrict (Iic t ×ˢ univ) = _
    rw [h.2, markedUpTo_eq]

/-- **F3(a).** A filtration for the marked process exists. -/
theorem f3_marked_filtration_aux [StandardBorelSpace 𝓓] (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P)
    (hXm : ∀ t, Measurable (X t)) (hD : HasMarks K X D P) :
    ∃ 𝓕 : Filtration ℝ≥0 mΩ, IsMarkedFilt 𝓕 X D P := by
  obtain ⟨Q, hR⟩ := exists_rep hp hX hD
  exact ⟨_, isMarkedFilt_filt hR hXm⟩

/-! ## Dyadic times above a time -/

/-- The first dyadic time of order `n` above `v`. -/
def up (n : ℕ) (v : ℝ≥0) : ℝ≥0 := ((⌊v * 2 ^ n⌋₊ + 1 : ℕ) : ℝ≥0) / 2 ^ n

lemma lt_up (n : ℕ) (v : ℝ≥0) : v < up n v := by
  rw [up, lt_div_iff₀ (by positivity), Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one _

lemma up_le (n : ℕ) (v : ℝ≥0) : up n v ≤ v + (1 / 2) ^ n := by
  rw [up, div_le_iff₀ (by positivity), add_mul, ← mul_pow, one_div, inv_mul_cancel₀ (two_ne_zero), one_pow,
    Nat.cast_add, Nat.cast_one]
  exact add_le_add (Nat.floor_le zero_le') le_rfl

lemma tendsto_up (v : ℝ≥0) : Tendsto (fun n => up n v) atTop (𝓝 v) := by
  have h : Tendsto (fun n : ℕ => v + (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 (v + 0)) :=
    tendsto_const_nhds.add (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => (lt_up n v).le) fun n => up_le n v

lemma tendsto_up_within (v : ℝ≥0) : Tendsto (fun n => up n v) atTop (𝓝[>] v) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_up v, Eventually.of_forall fun n => lt_up n v⟩

lemma up_eq_iff (n k : ℕ) (v : ℝ≥0) :
    ⌊v * 2 ^ n⌋₊ + 1 = k + 1 ↔ v < ((k + 1 : ℕ) : ℝ≥0) / 2 ^ n ∧ ¬ v < (k : ℝ≥0) / 2 ^ n := by
  have h2 : (0 : ℝ≥0) < 2 ^ n := by positivity
  rw [Nat.add_right_cancel_iff, Nat.floor_eq_iff zero_le', lt_div_iff₀ h2, lt_div_iff₀ h2, not_lt, Nat.cast_add,
    Nat.cast_one, and_comm]

/-! ## The strong Markov property -/

variable {ι : Type*}

/-- The finite dimensional form, with the past at optional times. -/
lemma strong_fin (𝓕 : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → ι → ℝ) (hZm : ∀ s, AEMeasurable (Z s) P)
    (hind : ∀ d, Indep (𝓕 d) (MeasurableSpace.comap (Z d) MeasurableSpace.pi) P)
    (hlaw : ∀ d, IdentDistrib (Z d) (Z 0) P P) (S : Ω → ℝ≥0) (hSm : Measurable S)
    (hm : AEMeasurable (fun ω => Z (S ω) ω) P)
    (hcont : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n => Z (up n (S ω)) ω i) atTop (𝓝 (Z (S ω) ω i)))
    (E : Set Ω) (hEm : MeasurableSet E) (hE : ∀ t, MeasurableSet[𝓕 t] (E ∩ {ω | S ω < t}))
    (hS : ∀ t, MeasurableSet[𝓕 t] {ω | S ω < t}) (I : Finset ι) :
    (P.restrict E).map (fun ω => I.restrict (Z (S ω) ω)) = P E • P.map (fun ω => I.restrict (Z 0 ω)) := by
  have hres : Measurable fun z : ι → ℝ => I.restrict z := Finset.measurable_restrict I
  have h1 : AEMeasurable (fun ω => I.restrict (Z (S ω) ω)) (P.restrict E) := (hres.comp_aemeasurable hm).restrict
  have h2 : AEMeasurable (fun ω => I.restrict (Z 0 ω)) P := hres.comp_aemeasurable (hZm 0)
  have : IsFiniteMeasure (P E • P.map (fun ω => I.restrict (Z 0 ω))) := Measure.smul_finite _ (measure_ne_top _ _)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map h1 f.continuous.aestronglyMeasurable, integral_smul_measure,
    integral_map h2 f.continuous.aestronglyMeasurable, smul_eq_mul]
  set c := ∫ ω, f (I.restrict (Z 0 ω)) ∂P with hc
  set k : ℕ → Ω → ℕ := fun n ω => ⌊S ω * 2 ^ n⌋₊ with hk
  have hkm : ∀ n, Measurable (k n) := fun n => (hSm.mul_const _).nat_floor
  have hup : ∀ n ω, up n (S ω) = ((k n ω + 1 : ℕ) : ℝ≥0) / 2 ^ n := fun n ω => rfl
  set g : ℕ → Ω → ℝ := fun n ω => f (I.restrict (Z (up n (S ω)) ω)) with hg
  have hfm : ∀ s, AEStronglyMeasurable (fun ω => f (I.restrict (Z s ω))) P := fun s =>
    (f.continuous.measurable.comp_aemeasurable (hres.comp_aemeasurable (hZm s))).aestronglyMeasurable
  have hgm : ∀ n, AEStronglyMeasurable (g n) P := by
    intro n
    have h : AEStronglyMeasurable (g n) (P.restrict (⋃ j, k n ⁻¹' {j})) := by
      rw [aestronglyMeasurable_iUnion_iff]
      intro j
      refine (hfm (((j + 1 : ℕ) : ℝ≥0) / 2 ^ n)).restrict.congr ?_
      filter_upwards [ae_restrict_mem (hkm n (measurableSet_singleton j))] with ω hω
      simp only [hg, hup]
      rw [show k n ω = j from hω]
    rwa [show (⋃ j, k n ⁻¹' {j}) = univ from by ext; simp, Measure.restrict_univ] at h
  have hsum : ∀ n, ∫ ω in E, g n ω ∂P = P.real E * c := by
    intro n
    set A : ℕ → Set Ω := fun j => E ∩ {ω | k n ω = j} with hA
    have hAm : ∀ j, MeasurableSet (A j) := fun j => hEm.inter (hkm n (measurableSet_singleton j))
    have hAd : Pairwise (Function.onFun Disjoint A) := fun a b hab =>
      Set.disjoint_left.2 fun ω ha hb => hab (ha.2.symm.trans hb.2)
    have hAU : ⋃ j, A j = E := by
      ext ω
      simp [hA]
    have hAF : ∀ j, MeasurableSet[𝓕 (((j + 1 : ℕ) : ℝ≥0) / 2 ^ n)] (A j) := by
      intro j
      have hle : (j : ℝ≥0) / 2 ^ n ≤ ((j + 1 : ℕ) : ℝ≥0) / 2 ^ n := by gcongr; exact Nat.le_succ j
      have e : A j = (E ∩ {ω | S ω < ((j + 1 : ℕ) : ℝ≥0) / 2 ^ n}) \ {ω | S ω < (j : ℝ≥0) / 2 ^ n} := by
        ext ω
        have := up_eq_iff n j (S ω)
        rw [Nat.add_right_cancel_iff] at this
        simp only [hA, hk, mem_inter_iff, mem_ofPred_eq, this, mem_diff]
        tauto
      rw [e]
      exact (hE _).diff (𝓕.mono hle _ (hS _))
    have hterm : ∀ j, ∫ ω in A j, g n ω ∂P = P.real (A j) * c := by
      intro j
      set d : ℝ≥0 := ((j + 1 : ℕ) : ℝ≥0) / 2 ^ n with hd
      have e1 : ∫ ω in A j, g n ω ∂P = ∫ ω in A j, f (I.restrict (Z d ω)) ∂P := by
        refine setIntegral_congr_fun (hAm j) fun ω hω => ?_
        simp only [hg, hup, hd]
        rw [show k n ω = j from hω.2]
      have hmeas : Measurable fun z : ι → ℝ => f (I.restrict z) := f.continuous.measurable.comp hres
      have hi : IndepFun ((A j).indicator (1 : Ω → ℝ)) (fun ω => f (I.restrict (Z d ω))) P := by
        rw [IndepFun_iff_Indep]
        refine indep_of_indep_of_le_left (indep_of_indep_of_le_right (hind d) ?_) ?_
        · rw [show (fun ω => f (I.restrict (Z d ω))) = (fun z : ι → ℝ => f (I.restrict z)) ∘ Z d from rfl,
            ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono hmeas.comap_le
        · have h1 : Measurable[𝓕 d] ((A j).indicator (1 : Ω → ℝ)) := Measurable.indicator measurable_const (hAF j)
          exact h1.comap_le
      have h3 := hi.integral_fun_mul_eq_mul_integral ((measurable_one.indicator (hAm j)).aestronglyMeasurable) (hfm d)
      have h4 : ∫ ω, f (I.restrict (Z d ω)) ∂P = c := ((hlaw d).comp hmeas).integral_eq
      rw [e1, ← integral_indicator (hAm j)]
      rw [integral_indicator_one (hAm j), h4] at h3
      rw [← h3]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      by_cases h : ω ∈ A j
      · simp [indicator_of_mem h]
      · simp [indicator_of_notMem h]
    have hint : IntegrableOn (g n) (⋃ j, A j) P :=
      (Integrable.of_bound (hgm n) ‖f‖ (Eventually.of_forall fun ω => f.norm_coe_le_norm _)).integrableOn
    rw [← hAU, integral_iUnion hAm hAd hint]
    simp_rw [hterm]
    rw [tsum_mul_right]
    congr 1
    simp only [measureReal_def]
    rw [← ENNReal.tsum_toReal_eq (fun j => measure_ne_top _ _), ← measure_iUnion hAd hAm]
  have hlim : Tendsto (fun n => ∫ ω in E, g n ω ∂P) atTop (𝓝 (∫ ω in E, f (I.restrict (Z (S ω) ω)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => (hgm n).restrict)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => f.norm_coe_le_norm _) ?_
    refine ae_restrict_of_ae (hcont.mono fun ω h => ?_)
    exact (f.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun i => h i)
  simp_rw [hsum] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- **The strong Markov property**, for the whole family. -/
lemma strong (𝓕 : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → ι → ℝ) (hZm : ∀ s, AEMeasurable (Z s) P)
    (hind : ∀ d, Indep (𝓕 d) (MeasurableSpace.comap (Z d) MeasurableSpace.pi) P)
    (hlaw : ∀ d, IdentDistrib (Z d) (Z 0) P P) (S : Ω → ℝ≥0) (hSm : Measurable S)
    (hm : AEMeasurable (fun ω => Z (S ω) ω) P)
    (hcont : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n => Z (up n (S ω)) ω i) atTop (𝓝 (Z (S ω) ω i)))
    (E : Set Ω) (hEm : MeasurableSet E) (hE : ∀ t, MeasurableSet[𝓕 t] (E ∩ {ω | S ω < t}))
    (hS : ∀ t, MeasurableSet[𝓕 t] {ω | S ω < t}) :
    (P.restrict E).map (fun ω => Z (S ω) ω) = P E • P.map (Z 0) := by
  have h0 := hZm 0
  have : IsFiniteMeasure (P E • P.map (Z 0)) := Measure.smul_finite _ (measure_ne_top _ _)
  set ν : (I : Finset ι) → Measure (I → ℝ) := fun I => (P E • P.map (Z 0)).map (fun z : ι → ℝ => I.restrict z) with hν
  have h1 : IsProjectiveLimit ((P.restrict E).map (fun ω => Z (S ω) ω)) ν := by
    intro I
    have hres : Measurable fun z : ι → ℝ => I.restrict z := Finset.measurable_restrict I
    rw [AEMeasurable.map_map_of_aemeasurable hres.aemeasurable hm.restrict]
    refine (strong_fin 𝓕 Z hZm hind hlaw S hSm hm hcont E hEm hE hS I).trans ?_
    show _ = (P E • P.map (Z 0)).map (fun z : ι → ℝ => I.restrict z)
    rw [Measure.map_smul _ hres.aemeasurable, AEMeasurable.map_map_of_aemeasurable hres.aemeasurable h0]
    rfl
  have h2 : IsProjectiveLimit (P E • P.map (Z 0)) ν := fun I => rfl
  have : ∀ I, IsFiniteMeasure (ν I) := fun I => by rw [hν]; infer_instance
  exact h1.unique h2

/-- The product formula. -/
lemma strong_prod (𝓕 : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → ι → ℝ) (hZm : ∀ s, AEMeasurable (Z s) P)
    (hind : ∀ d, Indep (𝓕 d) (MeasurableSpace.comap (Z d) MeasurableSpace.pi) P)
    (hlaw : ∀ d, IdentDistrib (Z d) (Z 0) P P) (S : Ω → ℝ≥0) (hSm : Measurable S)
    (hm : AEMeasurable (fun ω => Z (S ω) ω) P)
    (hcont : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n => Z (up n (S ω)) ω i) atTop (𝓝 (Z (S ω) ω i)))
    (E : Set Ω) (hEm : MeasurableSet E) (hE : ∀ t, MeasurableSet[𝓕 t] (E ∩ {ω | S ω < t}))
    (hS : ∀ t, MeasurableSet[𝓕 t] {ω | S ω < t}) {U : Set (ι → ℝ)} (hU : MeasurableSet U) :
    P (E ∩ {ω | Z (S ω) ω ∈ U}) = P E * P (Z 0 ⁻¹' U) := by
  have h := congrArg (fun μ : Measure (ι → ℝ) => μ U)
    (strong 𝓕 Z hZm hind hlaw S hSm hm hcont E hEm hE hS)
  simp only [Measure.smul_apply, smul_eq_mul] at h
  rw [Measure.map_apply_of_aemeasurable hm.restrict hU, Measure.map_apply_of_aemeasurable (hZm 0) hU,
    Measure.restrict_apply₀ (hm.restrict.nullMeasurable hU)] at h
  rw [inter_comm]
  exact h

end MoT.Pf.S27_F3
