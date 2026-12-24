import MoT.S32L6CC

/-!
# 32.L6a, part F: marks at chosen times, and the conditional law of the marks of the records

`CondIndepMarks` is stated for finitely many labels chosen by the information `𝓢`. Here: `𝓢` may be completed by the null sets (`marks_aug`);
the labels may be chosen on an event of `𝓢` only (`marks_on`); the marks at chosen labels are a.e. measurable (`aem_mark`); and for
countably many labels in each of finitely many groups the marks of the groups are independent with the product laws (`marks_groups`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32LM

open MoT.Lev MoT.Sk31 MoT.S32L6C

theorem meas_inf {Ω : Type*} [MeasurableSpace Ω] {B : ℕ → Set Ω} (hB : ∀ n, MeasurableSet (B n)) :
    Measurable fun ω => (⨅ n, if ω ∈ B n then (q n : ℝ≥0∞) else ⊤).toNNReal :=
  ENNReal.measurable_toNNReal.comp (Measurable.iInf fun n => Measurable.ite (hB n) measurable_const measurable_const)

theorem meas_cond {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {G : Set Ω} (hG : MeasurableSet G) {f g : Ω → E}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun ω => if ω ∈ G then f ω else g ω := Measurable.ite hG hf hg

/-- The measurable events which agree up to a null set with an event of `𝓢`. -/
@[instance_reducible]
def aug {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (𝓢 : MeasurableSpace Ω) : MeasurableSpace Ω := mΩ ⊓ eventuallyMeasurableSpace 𝓢 (ae P)

variable {Ω : Type*} {𝓢 mΩ : MeasurableSpace Ω} {P : Measure Ω}

theorem mem_aug {A : Set Ω} :
    MeasurableSet[aug P 𝓢] A ↔ MeasurableSet A ∧ ∃ B, MeasurableSet[𝓢] B ∧ A =ᵐ[P] B :=
  MeasurableSpace.measurableSet_inf

theorem aug_le : aug P 𝓢 ≤ mΩ := inf_le_left

theorem exists_base {V : Ω → ℝ≥0} (hV : Measurable[aug P 𝓢] V) : ∃ V₀, Measurable[𝓢] V₀ ∧ V =ᵐ[P] V₀ := by
  choose B hB hB' using fun n => (mem_aug.1 (hV (measurableSet_Iio (a := q n)))).2
  refine ⟨fun ω => (⨅ n, if ω ∈ B n then (q n : ℝ≥0∞) else ⊤).toNNReal, ?_, ?_⟩
  · exact @meas_inf _ 𝓢 _ hB
  · filter_upwards [ae_all_iff.2 fun n => (hB' n).mem_iff] with ω h
    have h' : ∀ n, V ω < q n ↔ ω ∈ B n := h
    rw [iInf_q (S := {V ω}) (m := V ω) (fun r hr => (mem_singleton_iff.1 hr).ge)
      (fun n hn => ⟨_, rfl, ((h' n).2 hn).le⟩) fun n hn => (h' n).1 hn, ENNReal.toNNReal_coe]

variable {S : Type*} [MeasurableSpace S] {J : Ω → Set ℝ≥0} {D : ℝ≥0 → Ω → S} {κ : ℝ≥0 → Ω → Measure S}

/-- The null sets may be added to the information. -/
theorem marks_aug (h : CondIndepMarks P 𝓢 J D κ) : CondIndepMarks P (aug P 𝓢) J D κ := by
  intro n V hV hVJ hVi G hG A hA
  choose V₀ hV₀ he using fun i => exists_base (hV i)
  obtain ⟨-, G₀, hG₀, hG'⟩ := mem_aug.1 hG
  have e1 : ∀ᵐ ω ∂P, ∀ i, V i ω = V₀ i ω := ae_all_iff.2 he
  have h1 := h n V₀ hV₀ (by filter_upwards [hVJ, e1] with ω a b i; rw [← b i]; exact a i)
    (by filter_upwards [hVi, e1] with ω a b i j hij; exact a (by simpa only [b] using hij)) G₀ hG₀ A hA
  have e3 : ({ω | ∀ i, D (V i ω) ω ∈ A i} : Set Ω) =ᵐ[P] {ω | ∀ i, D (V₀ i ω) ω ∈ A i} := by
    filter_upwards [e1] with ω hω
    exact propext (by show (∀ i, D (V i ω) ω ∈ A i) ↔ ∀ i, D (V₀ i ω) ω ∈ A i; simp only [hω])
  rw [measure_congr (hG'.inter e3), h1, setLIntegral_congr hG']
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [e1] with ω a
  simp only [a]

/-- Labels chosen on an event `G` only, over any finite index set. `U` is a sequence of different labels, used off `G`. -/
theorem marks_on (h𝓢 : 𝓢 ≤ mΩ) (h : CondIndepMarks P 𝓢 J D κ) {U : ℕ → Ω → ℝ≥0} (hU : ∀ n, Measurable[𝓢] (U n))
    (hUJ : ∀ᵐ ω ∂P, ∀ n, U n ω ∈ J ω) (hUi : ∀ᵐ ω ∂P, Function.Injective fun n => U n ω)
    {σ : Type*} [Fintype σ] {V : σ → Ω → ℝ≥0} (hV : ∀ s, Measurable[𝓢] (V s)) {G : Set Ω} (hG : MeasurableSet[𝓢] G)
    (hVJ : ∀ᵐ ω ∂P, ω ∈ G → ∀ s, V s ω ∈ J ω) (hVi : ∀ᵐ ω ∂P, ω ∈ G → Function.Injective fun s => V s ω)
    {A : σ → Set S} (hA : ∀ s, MeasurableSet (A s)) :
    P (G ∩ {ω | ∀ s, D (V s ω) ω ∈ A s}) = ∫⁻ ω in G, ∏ s, κ (V s ω) ω (A s) ∂P := by
  let e := Fintype.equivFin σ
  have h1 := h (Fintype.card σ) (fun i ω => if ω ∈ G then V (e.symm i) ω else U i ω)
    (fun i => @meas_cond _ _ 𝓢 _ _ hG _ _ (hV _) (hU _))
    (by
      filter_upwards [hVJ, hUJ] with ω a b i
      split_ifs with hω
      exacts [a hω _, b _])
    (by
      filter_upwards [hVi, hUi] with ω a b i j hij
      by_cases hω : ω ∈ G
      · simp only [hω, ↓reduceIte] at hij
        exact e.symm.injective (a hω hij)
      · simp only [hω, ↓reduceIte] at hij
        exact Fin.ext (b hij)) G hG (fun i => A (e.symm i)) fun i => hA _
  have e1 : G ∩ {ω | ∀ s, D (V s ω) ω ∈ A s} =
      G ∩ {ω | ∀ i, D (if ω ∈ G then V (e.symm i) ω else U i ω) ω ∈ A (e.symm i)} := by
    ext ω
    refine and_congr_right fun hω => ?_
    show (∀ s, D (V s ω) ω ∈ A s) ↔ ∀ i, D (if ω ∈ G then V (e.symm i) ω else U i ω) ω ∈ A (e.symm i)
    simp only [hω, ↓reduceIte]
    exact ⟨fun h i => h _, fun h s => by simpa using h (e s)⟩
  rw [e1, h1]
  refine setLIntegral_congr_fun (h𝓢 _ hG) fun ω hω => ?_
  simp only [hω, ↓reduceIte]
  exact e.symm.prod_comp fun s => κ (V s ω) ω (A s)

/-- The mark at a chosen label is a.e. measurable: outer measure of an event and of its complement add up to one. -/
theorem aem_mark [IsProbabilityMeasure P] [MeasurableSpace.CountablyGenerated S] (h : CondIndepMarks P 𝓢 J D κ)
    (hκ : ∀ t ω, IsProbabilityMeasure (κ t ω)) {V : Ω → ℝ≥0} (hV : Measurable[𝓢] V) (hVJ : ∀ᵐ ω ∂P, V ω ∈ J ω) :
    AEMeasurable (fun ω => D (V ω) ω) P := by
  have h1 : ∀ A, MeasurableSet A → P {ω | D (V ω) ω ∈ A} = ∫⁻ ω, κ (V ω) ω A ∂P := fun A hA => by
    have := h 1 (fun _ => V) (fun _ => hV) (by filter_upwards [hVJ] with ω a _ using a) (.of_forall fun ω i j _ => Subsingleton.elim i j)
      univ (@MeasurableSet.univ _ 𝓢) (fun _ => A) fun _ => hA
    simpa using this
  refine NullMeasurable.aemeasurable fun A hA => ?_
  set B : Set Ω := (fun ω => D (V ω) ω) ⁻¹' A with hB
  have hsum : P B + P Bᶜ ≤ 1 := by
    have a1 : P B = ∫⁻ ω, κ (V ω) ω A ∂P := h1 A hA
    have a2 : P Bᶜ = ∫⁻ ω, κ (V ω) ω Aᶜ ∂P := h1 _ hA.compl
    rw [a1, a2]
    refine (le_lintegral_add _ _).trans ?_
    have a3 : ∀ ω, κ (V ω) ω A + κ (V ω) ω Aᶜ = 1 := fun ω => by
      rw [measure_add_measure_compl hA, (hκ _ _).measure_univ]
    simp only [a3, lintegral_one, measure_univ, le_refl]
  have hu : toMeasurable P B ∪ toMeasurable P Bᶜ = univ :=
    eq_univ_of_forall fun ω => (em (ω ∈ B)).imp (fun h => subset_toMeasurable _ _ h) fun h => subset_toMeasurable _ _ h
  have h0 : P (toMeasurable P B ∩ toMeasurable P Bᶜ) = 0 := by
    have := measure_union_add_inter (μ := P) (toMeasurable P B) (measurableSet_toMeasurable P Bᶜ)
    rw [hu, measure_univ, measure_toMeasurable, measure_toMeasurable] at this
    have h2 : 1 + P (toMeasurable P B ∩ toMeasurable P Bᶜ) ≤ 1 + 0 := by rw [this, add_zero]; exact hsum
    exact le_antisymm ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 h2) zero_le
  refine NullMeasurableSet.congr (measurableSet_toMeasurable P B).nullMeasurableSet ?_
  refine ae_eq_set.2 ⟨measure_mono_null (t := toMeasurable P B ∩ toMeasurable P Bᶜ)
    (fun ω hω => ⟨hω.1, subset_toMeasurable _ _ hω.2⟩) h0, ?_⟩
  rw [sdiff_eq_empty.2 (subset_toMeasurable P B), measure_empty]

/-- From cylinders to all events, one group at a time: `y i` are random elements of `T`, `L i` random laws on `T`. -/
theorem groups_ext {T : Type*} [mT : MeasurableSpace T] [IsProbabilityMeasure P] {C : Set (Set T)} (hC : mT = .generateFrom C)
    (hpi : IsPiSystem C) (hu : univ ∈ C) {G : Set Ω} (hG : MeasurableSet G) {y : ℕ → Ω → T} (hy : ∀ i, Measurable (y i))
    {L : ℕ → Ω → Measure T} (hL : ∀ i, Measurable (L i)) (F : Finset ℕ)
    (h : ∀ A : ℕ → Set T, (∀ i, A i ∈ C) → P (G ∩ {ω | ∀ i ∈ F, y i ω ∈ A i}) = ∫⁻ ω in G, ∏ i ∈ F, L i ω (A i) ∂P)
    (A : ℕ → Set T) (hA : ∀ i, MeasurableSet (A i)) :
    P (G ∩ {ω | ∀ i ∈ F, y i ω ∈ A i}) = ∫⁻ ω in G, ∏ i ∈ F, L i ω (A i) ∂P := by
  have hCm : ∀ B ∈ C, MeasurableSet B := fun B hB => by rw [hC]; exact .basic _ hB
  have key : ∀ H : Finset ℕ, ∀ A : ℕ → Set T, (∀ i, MeasurableSet (A i)) → (∀ i, i ∉ H → A i ∈ C) →
      P (G ∩ {ω | ∀ i ∈ F, y i ω ∈ A i}) = ∫⁻ ω in G, ∏ i ∈ F, L i ω (A i) ∂P := by
    intro H
    induction H using Finset.induction_on with
    | empty => exact fun A _ hA' => h A fun i => hA' i (Finset.notMem_empty i)
    | insert j H hj ih =>
      intro A hA hA'
      by_cases hjF : j ∈ F
      swap
      · have h1 := ih (Function.update A j univ)
          (fun i => by rcases eq_or_ne i j with rfl | hi <;> simp [*]) fun i hi => by
            rcases eq_or_ne i j with rfl | hij
            · simpa using hu
            · rw [Function.update_of_ne hij]; exact hA' i (by simp [hij, hi])
        have e : ∀ i ∈ F, Function.update A j univ i = A i := fun i hi => Function.update_of_ne (fun e : i = j => hjF (e ▸ hi)) _ _
        have e1 : {ω | ∀ i ∈ F, y i ω ∈ Function.update A j univ i} = {ω | ∀ i ∈ F, y i ω ∈ A i} := by
          ext ω
          exact forall₂_congr fun i hi => by rw [e i hi]
        rw [e1] at h1
        rw [h1]
        exact lintegral_congr fun ω => Finset.prod_congr rfl fun i hi => by rw [e i hi]
      have hR : MeasurableSet (G ∩ {ω | ∀ i ∈ F.erase j, y i ω ∈ A i}) := by
        refine hG.inter ?_
        have : {ω | ∀ i ∈ F.erase j, y i ω ∈ A i} = ⋂ i ∈ F.erase j, y i ⁻¹' A i := by ext ω; simp
        rw [this]
        exact Finset.measurableSet_biInter _ fun i _ => hy i (hA i)
      have hdm : Measurable fun ω => ∏ i ∈ F.erase j, L i ω (A i) :=
        Finset.measurable_fun_prod _ fun i _ => (Measure.measurable_coe (hA i)).comp (hL i)
      let μ₁ : Measure T := (P.restrict (G ∩ {ω | ∀ i ∈ F.erase j, y i ω ∈ A i})).map (y j)
      let μ₂ : Measure T := ((P.restrict G).withDensity fun ω => ∏ i ∈ F.erase j, L i ω (A i)).bind (L j)
      have h1 : ∀ B, MeasurableSet B → μ₁ B = P (G ∩ {ω | ∀ i ∈ F, y i ω ∈ Function.update A j B i}) := fun B hB => by
        show (Measure.map _ _) B = _
        rw [Measure.map_apply (hy j) hB, Measure.restrict_apply (hy j hB)]
        congr 1
        ext ω
        simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, Finset.mem_erase]
        constructor
        · rintro ⟨a, b, c⟩
          refine ⟨b, fun i hi => ?_⟩
          rcases eq_or_ne i j with rfl | hij
          · simpa using a
          · rw [Function.update_of_ne hij]; exact c i ⟨hij, hi⟩
        · rintro ⟨b, c⟩
          refine ⟨by simpa using c j hjF, b, fun i hi => ?_⟩
          have := c i hi.2
          rwa [Function.update_of_ne hi.1] at this
      have h2 : ∀ B, MeasurableSet B → μ₂ B = ∫⁻ ω in G, ∏ i ∈ F, L i ω (Function.update A j B i) ∂P := fun B hB => by
        show (Measure.bind _ _) B = _
        rw [Measure.bind_apply hB (hL j).aemeasurable]
        refine (lintegral_withDensity_eq_lintegral_mul _ hdm ((Measure.measurable_coe hB).comp (hL j))).trans ?_
        refine lintegral_congr fun ω => ?_
        rw [← Finset.prod_erase_mul _ _ hjF, Function.update_self]
        refine congrArg (fun c : ℝ≥0∞ => c * L j ω B) ?_
        exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have hI : ∀ B, MeasurableSet B → B ∈ C → μ₁ B = μ₂ B := fun B hB hBC => by
        rw [h1 B hB, h2 B hB]
        refine ih _ (fun i => ?_) fun i hi => ?_
        · rcases eq_or_ne i j with rfl | hij
          · rwa [Function.update_self]
          · rw [Function.update_of_ne hij]; exact hA i
        · rcases eq_or_ne i j with rfl | hij
          · rwa [Function.update_self]
          · rw [Function.update_of_ne hij]; exact hA' i (by simp [hij, hi])
      have : IsFiniteMeasure μ₁ := inferInstance
      have h3 : μ₁ = μ₂ := ext_of_generate_finite C hC hpi (fun B hB => hI B (hCm B hB) hB) (hI univ .univ hu)
      have h4 := h1 (A j) (hA j)
      rw [h3, h2 (A j) (hA j)] at h4
      simpa only [Function.update_eq_self] using h4.symm
  have h1 := key F (fun i => if i ∈ F then A i else univ) (fun i => by split_ifs; exacts [hA i, .univ]) fun i hi => by
    rw [ite_eq_right hi]; exact hu
  have e1 : {ω | ∀ i ∈ F, y i ω ∈ (if i ∈ F then A i else univ : Set T)} = {ω | ∀ i ∈ F, y i ω ∈ A i} := by
    ext ω
    exact forall₂_congr fun i hi => by rw [ite_eq_left hi]
  rw [e1] at h1
  rw [h1]
  exact lintegral_congr fun ω => Finset.prod_congr rfl fun i hi => by rw [ite_eq_left hi]

end MoT.S32LM
