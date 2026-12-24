/- The product law of the records: independence across each cut gives the joint independence of the
records of the intervals of a partition and of the two exterior records, and then the conditional
law of the records of the curve given the increments of the pair and the exterior records. -/
import MoT.Sec23Records
import MoT.Pf.S23_T1

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open MoT.Sec23
open scoped ENNReal

namespace MoT.Pf.S23_T3

/-! ### The increments -/

@[simp] theorem incr_apply (a b : ℝ) (z : C(ℝ, ℝ × ℝ)) (x : ℝ) :
    incr a b z x = z (max a (min x b)) - z a := rfl

theorem incr_self (a : ℝ) (z : C(ℝ, ℝ × ℝ)) : incr a a z = 0 := by
  ext1 x
  rw [incr_apply, max_eq_left (min_le_right _ _), sub_self, ContinuousMap.zero_apply]

theorem incr_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (z : C(ℝ, ℝ × ℝ)) :
    incr a b z + incr b c z = incr a c z := by
  ext1 x
  rw [ContinuousMap.add_apply, incr_apply, incr_apply, incr_apply]
  rcases le_total x b with h | h
  · rw [min_eq_left h, min_eq_left (h.trans hbc), max_eq_left h, sub_self, add_zero]
  · have h1 : b ≤ min x c := le_min h hbc
    rw [min_eq_right h, max_eq_right hab, max_eq_right h1, max_eq_right (hab.trans h1),
      add_comm, sub_add_sub_cancel]

theorem sum_incr {τ : ℕ → ℝ} (hτ : Monotone τ) (z : C(ℝ, ℝ × ℝ)) (n : ℕ) :
    ∑ i ∈ Finset.range n, incr (τ i) (τ (i + 1)) z = incr (τ 0) (τ n) z := by
  induction n with
  | zero => rw [Finset.sum_range_zero, incr_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, incr_add (hτ n.zero_le) (hτ n.le_succ)]

theorem measurable_incr (a b : ℝ) : Measurable (incr a b) := by
  have h : Continuous (incr a b) := by
    let p : C(ℝ, ℝ) := ⟨fun t => max a (min t b), by fun_prop⟩
    have h1 : Continuous fun z : C(ℝ, ℝ × ℝ) => z.comp p := ContinuousMap.continuous_precomp p
    have h2 : Continuous fun z : C(ℝ, ℝ × ℝ) => ContinuousMap.const ℝ (z a) :=
      ContinuousMap.continuous_const'.comp (continuous_eval_const a)
    exact (h1.sub h2).congr fun z => rfl
  exact h.measurable

/-! ### A product of disintegrations -/

/-- Independent pairs: the law of the first entries on the event that the second entries lie in
`T i` has the product of the conditional probabilities as a density. -/
theorem pi_restrict_map {n : ℕ} {R B : Type*} [MeasurableSpace R] [StandardBorelSpace R]
    [Nonempty R] [MeasurableSpace B] (μ : Fin n → Measure (B × R)) [∀ i, IsProbabilityMeasure (μ i)]
    (T : Fin n → Set R) (hT : ∀ i, MeasurableSet (T i)) :
    ((Measure.pi fun i => (μ i).map Prod.swap).restrict {x | ∀ i, (x i).1 ∈ T i}).map
        (fun x i => (x i).2) =
      (Measure.pi fun i => (μ i).fst).withDensity
        fun b => ∏ i, (μ i).condKernel (b i) (T i) := by
  have hf : ∀ i, Measurable fun b => (μ i).condKernel b (T i) := fun i =>
    Kernel.measurable_coe _ (hT i)
  have hs : ∀ i, IsProbabilityMeasure ((μ i).map Prod.swap) := fun i =>
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  set ν : Fin n → Measure B := fun i => (μ i).fst.withDensity fun b => (μ i).condKernel b (T i)
    with hν
  have hfin : ∀ i, IsFiniteMeasure (ν i) := fun i => by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
    refine (lintegral_mono fun b => prob_le_one).trans ?_
    rw [lintegral_one, measure_univ]
  have hbox : ∀ (i : Fin n) (C : Set B), MeasurableSet C →
      (μ i).map Prod.swap (T i ×ˢ C) = ν i C := by
    intro i C hC
    rw [Measure.map_apply measurable_swap ((hT i).prod hC), preimage_swap_prod,
      hν, withDensity_apply _ hC, Measure.setLIntegral_condKernel_eq_measure_prod hC (hT i)]
  have h1 : Measure.pi ν =
      ((Measure.pi fun i => (μ i).map Prod.swap).restrict {x | ∀ i, (x i).1 ∈ T i}).map
        (fun x i => (x i).2) := by
    refine Measure.pi_eq fun C hC => ?_
    have hm : Measurable fun (x : Fin n → R × B) i => (x i).2 :=
      measurable_pi_iff.2 fun i => (measurable_pi_apply i).snd
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hC),
      Measure.restrict_apply (hm (MeasurableSet.univ_pi hC))]
    have : (fun (x : Fin n → R × B) i => (x i).2) ⁻¹' univ.pi C ∩ {x | ∀ i, (x i).1 ∈ T i} =
        univ.pi fun i => T i ×ˢ C i := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_univ_pi, mem_ofPred_eq, mem_prod]
      exact ⟨fun h i => ⟨h.2 i, h.1 i⟩, fun h => ⟨fun i => (h i).2, fun i => (h i).1⟩⟩
    rw [this, Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ => hbox i _ (hC i)
  have h2 : Measure.pi ν = (Measure.pi fun i => (μ i).fst).withDensity
      fun b => ∏ i, (μ i).condKernel (b i) (T i) := by
    refine Measure.pi_eq fun C hC => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hC),
      ← lintegral_indicator (MeasurableSet.univ_pi hC)]
    have : (univ.pi C).indicator (fun b => ∏ i, (μ i).condKernel (b i) (T i)) =
        fun b => ∏ i, (C i).indicator (fun c => (μ i).condKernel c (T i)) (b i) := by
      funext b
      by_cases h : b ∈ univ.pi C
      · rw [indicator_of_mem h]
        exact Finset.prod_congr rfl fun i _ =>
          (indicator_of_mem (h i trivial) (fun c => (μ i).condKernel c (T i))).symm
      · rw [indicator_of_notMem h]
        obtain ⟨i, hi⟩ : ∃ i, b i ∉ C i := by
          simpa only [mem_univ_pi, not_forall] using h
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
    have hg : ∀ i, Measurable ((C i).indicator fun c => (μ i).condKernel c (T i)) := fun i =>
      (hf i).indicator (hC i)
    have hmp : ∀ i, IsProbabilityMeasure (μ i).fst := fun i => inferInstance
    rw [this, lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
      (fun i (b : Fin n → B) => (C i).indicator (fun c => (μ i).condKernel c (T i)) (b i))
      (iIndepFun_pi fun i => (hg i).aemeasurable) fun i => (hg i).comp (measurable_pi_apply i)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [(measurePreserving_eval (fun i => (μ i).fst) i).lintegral_comp (hg i),
      lintegral_indicator (hC i), hν, withDensity_apply _ (hC i)]
  rw [← h1, h2]

/-! ### Independence of the records -/

section

variable {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ × ℝ → Ω → R}

omit [IsProbabilityMeasure P] in
/-- Independence across a cut, applied at the points of the partition one after the other. -/
theorem measure_box
    (hI1 : ∀ (c : ℝ) (A B : ℕ → ℝ × ℝ), (∀ m, (A m).1 < (A m).2 ∧ (A m).2 ≤ c) →
      (∀ m, c ≤ (B m).1 ∧ (B m).1 < (B m).2) →
      IndepFun (fun ω m => X (A m) ω) (fun ω m => X (B m) ω) P)
    {n : ℕ} {τ : ℕ → ℝ} (hτ : Monotone τ) (hτs : ∀ i < n, τ i < τ (i + 1))
    (S : ℕ → Set R) (hS : ∀ i, MeasurableSet (S i))
    (U V : Set (ℕ → R)) (hU : MeasurableSet U) (hV : MeasurableSet V) :
    P ((fun ω (m : ℕ) => X (τ 0 - (m + 1), τ 0) ω) ⁻¹' U ∩
        (⋂ i ∈ Finset.range n, X (τ i, τ (i + 1)) ⁻¹' S i) ∩
        (fun ω (m : ℕ) => X (τ n, τ n + (m + 1)) ω) ⁻¹' V) =
      P ((fun ω (m : ℕ) => X (τ 0 - (m + 1), τ 0) ω) ⁻¹' U) *
        (∏ i ∈ Finset.range n, P (X (τ i, τ (i + 1)) ⁻¹' S i)) *
        P ((fun ω (m : ℕ) => X (τ n, τ n + (m + 1)) ω) ⁻¹' V) := by
  set past : ℕ → Set Ω := fun k => (fun ω (m : ℕ) => X (τ 0 - (m + 1), τ 0) ω) ⁻¹' U ∩
    ⋂ i ∈ Finset.range k, X (τ i, τ (i + 1)) ⁻¹' S i with hpast
  -- the event before `τ k` against any event of records after `τ k`
  have hcut : ∀ k ≤ n, ∀ B : ℕ → ℝ × ℝ, (∀ m, τ k ≤ (B m).1 ∧ (B m).1 < (B m).2) →
      ∀ W : Set (ℕ → R), MeasurableSet W →
        P (past k ∩ (fun ω m => X (B m) ω) ⁻¹' W) =
          P (past k) * P ((fun ω m => X (B m) ω) ⁻¹' W) := by
    intro k hk B hB W hW
    set A : ℕ → ℝ × ℝ := fun m => if m < k then (τ m, τ (m + 1))
      else (τ 0 - ((m - k : ℕ) + 1), τ 0) with hA
    have hAc : ∀ m, (A m).1 < (A m).2 ∧ (A m).2 ≤ τ k := by
      intro m
      by_cases h : m < k
      · rw [hA]; simp only [h, ↓reduceIte]
        exact ⟨hτs m (h.trans_le hk), hτ h⟩
      · rw [hA]; simp only [h, ↓reduceIte]
        have : (0 : ℝ) ≤ ((m - k : ℕ) : ℝ) := Nat.cast_nonneg _
        exact ⟨by linarith, hτ k.zero_le⟩
    set E : Set (ℕ → R) := (fun x (m : ℕ) => x (m + k)) ⁻¹' U ∩
      ⋂ i ∈ Finset.range k, (fun x : ℕ → R => x i) ⁻¹' S i with hE
    have hEm : MeasurableSet E :=
      ((measurable_pi_iff.2 fun m => measurable_pi_apply (m + k)) hU).inter
        (Finset.measurableSet_biInter _ fun i _ => measurable_pi_apply i (hS i))
    have hpE : past k = (fun ω m => X (A m) ω) ⁻¹' E := by
      ext ω
      have h1 : (fun m => X (A (m + k)) ω) = fun m : ℕ => X (τ 0 - (m + 1), τ 0) ω := by
        funext m
        have : ¬ m + k < k := by omega
        simp only [hA, this, ↓reduceIte, Nat.add_sub_cancel]
      have h2 : ∀ i ∈ Finset.range k, A i = (τ i, τ (i + 1)) := fun i hi => by
        simp only [hA, Finset.mem_range.1 hi, ↓reduceIte]
      simp only [hpast, hE, preimage_inter, preimage_iInter, mem_inter_iff, mem_preimage,
        mem_iInter]
      rw [h1]
      refine and_congr_right fun _ => forall₂_congr fun i hi => ?_
      rw [h2 i hi]
    rw [hpE]
    exact (hI1 (τ k) A B hAc hB).measure_inter_preimage_eq_mul E W hEm hW
  have hprod : ∀ k ≤ n, P (past k) =
      P ((fun ω (m : ℕ) => X (τ 0 - (m + 1), τ 0) ω) ⁻¹' U) *
        ∏ i ∈ Finset.range k, P (X (τ i, τ (i + 1)) ⁻¹' S i) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [hpast, Finset.range_zero, Finset.notMem_empty, iInter_of_empty, iInter_univ,
        inter_univ, Finset.prod_empty, mul_one]
    | succ k ih =>
      intro hk
      have hstep : past (k + 1) = past k ∩ X (τ k, τ (k + 1)) ⁻¹' S k := by
        simp only [hpast, Finset.range_add_one, Finset.set_biInter_insert]
        rw [inter_comm (X (τ k, τ (k + 1)) ⁻¹' S k), inter_assoc]
      have h := hcut k (by omega) (fun _ => (τ k, τ (k + 1)))
        (fun _ => ⟨le_rfl, hτs k (by omega)⟩) ((fun x : ℕ → R => x 0) ⁻¹' S k)
        (measurable_pi_apply 0 (hS k))
      have e : (fun ω (_ : ℕ) => X (τ k, τ (k + 1)) ω) ⁻¹' ((fun x : ℕ → R => x 0) ⁻¹' S k) =
          X (τ k, τ (k + 1)) ⁻¹' S k := rfl
      rw [e] at h
      rw [hstep, h, ih (by omega), Finset.prod_range_succ, mul_assoc]
  have h := hcut n le_rfl (fun m => (τ n, τ n + (m + 1)))
    (fun m => ⟨le_rfl, by have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; linarith⟩) V hV
  rw [hprod n le_rfl] at h
  exact h

/-- The records of the intervals and the two exterior records are independent. -/
theorem indep (hX : ∀ I, Measurable (X I))
    (hI1 : ∀ (c : ℝ) (A B : ℕ → ℝ × ℝ), (∀ m, (A m).1 < (A m).2 ∧ (A m).2 ≤ c) →
      (∀ m, c ≤ (B m).1 ∧ (B m).1 < (B m).2) →
      IndepFun (fun ω m => X (A m) ω) (fun ω m => X (B m) ω) P)
    {n : ℕ} (t : Fin (n + 1) → ℝ) (ht : StrictMono t)
    (V : Ω → Fin n → R) (hV : V = fun ω i => X (t i.castSucc, t i.succ) ω)
    (L F : Ω → ℕ → R) (hL : L = fun ω (m : ℕ) => X (t 0 - (m + 1), t 0) ω)
    (hF : F = fun ω (m : ℕ) => X (t (Fin.last n), t (Fin.last n) + (m + 1)) ω) :
    P.map V = (Measure.pi fun i : Fin n => P.map (X (t i.castSucc, t i.succ))) ∧
      IndepFun L F P ∧ IndepFun V (fun ω => (L ω, F ω)) P := by
  set τ : ℕ → ℝ := fun i => t ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩ with hτd
  have hτ : Monotone τ := fun i j h => ht.monotone (Fin.mk_le_mk.2 (min_le_min_right n h))
  have hτs : ∀ i < n, τ i < τ (i + 1) := fun i hi =>
    ht (Fin.mk_lt_mk.2 (by omega))
  have hτc : ∀ i : Fin n, τ i = t i.castSucc := fun i =>
    congrArg t (Fin.ext (min_eq_left i.2.le))
  have hτn : ∀ i : Fin n, τ (i + 1) = t i.succ := fun i =>
    congrArg t (Fin.ext (min_eq_left i.2))
  have hτ0 : τ 0 = t 0 := congrArg t (Fin.ext (Nat.zero_min n))
  have hτl : τ n = t (Fin.last n) := congrArg t (Fin.ext (min_self n))
  have hVm : Measurable V := hV ▸ measurable_pi_iff.2 fun i => hX _
  have hLm : Measurable L := hL ▸ measurable_pi_iff.2 fun m => hX _
  have hFm : Measurable F := hF ▸ measurable_pi_iff.2 fun m => hX _
  have key : ∀ (S : Fin n → Set R), (∀ i, MeasurableSet (S i)) → ∀ (U W : Set (ℕ → R)),
      MeasurableSet U → MeasurableSet W →
      P (L ⁻¹' U ∩ V ⁻¹' univ.pi S ∩ F ⁻¹' W) =
        P (L ⁻¹' U) * (∏ i, P (X (t i.castSucc, t i.succ) ⁻¹' S i)) * P (F ⁻¹' W) := by
    intro S hS U W hU hW
    set S' : ℕ → Set R := fun i => if h : i < n then S ⟨i, h⟩ else univ with hS'
    have hS'i : ∀ i : Fin n, S' i = S i := fun i => by simp only [hS', i.2, ↓reduceDIte]
    have hS'm : ∀ i, MeasurableSet (S' i) := fun i => by
      simp only [hS']; split
      exacts [hS _, .univ]
    have h := measure_box hI1 hτ hτs S' hS'm U W hU hW
    have e1 : (⋂ i ∈ Finset.range n, X (τ i, τ (i + 1)) ⁻¹' S' i) = V ⁻¹' univ.pi S := by
      ext ω
      simp only [mem_iInter, Finset.mem_range, mem_preimage, mem_univ_pi, hV]
      refine ⟨fun h i => ?_, fun h i hi => ?_⟩
      · have := h i i.2
        rwa [hS'i, hτc, hτn] at this
      · rw [hτc ⟨i, hi⟩ , hτn ⟨i, hi⟩, hS'i ⟨i, hi⟩]
        exact h ⟨i, hi⟩
    have e2 : ∏ i ∈ Finset.range n, P (X (τ i, τ (i + 1)) ⁻¹' S' i) =
        ∏ i : Fin n, P (X (t i.castSucc, t i.succ) ⁻¹' S i) := by
      rw [← Fin.prod_univ_eq_prod_range fun i => P (X (τ i, τ (i + 1)) ⁻¹' S' i)]
      exact Finset.prod_congr rfl fun i _ => by rw [hτc, hτn, hS'i]
    rw [e1, e2, hτ0, hτl] at h
    rw [hL, hF]
    exact h
  have hV1 : ∀ (S : Fin n → Set R), (∀ i, MeasurableSet (S i)) →
      P (V ⁻¹' univ.pi S) = ∏ i, P (X (t i.castSucc, t i.succ) ⁻¹' S i) := fun S hS => by
    have h := key S hS univ univ .univ .univ
    simpa only [preimage_univ, univ_inter, inter_univ, measure_univ, one_mul, mul_one] using h
  have hLF : ∀ (U W : Set (ℕ → R)), MeasurableSet U → MeasurableSet W →
      P (L ⁻¹' U ∩ F ⁻¹' W) = P (L ⁻¹' U) * P (F ⁻¹' W) := fun U W hU hW => by
    have h := key (fun _ => univ) (fun _ => .univ) U W hU hW
    simpa only [pi_univ, preimage_univ, inter_univ, measure_univ, Finset.prod_const_one,
      mul_one] using h
  have hLFi : IndepFun L F P := indepFun_iff_measure_inter_preimage_eq_mul.2 hLF
  refine ⟨?_, hLFi, ?_⟩
  · have hpp : ∀ i : Fin n, IsProbabilityMeasure (P.map (X (t i.castSucc, t i.succ))) := fun i =>
      (Measure.isProbabilityMeasure_map_iff (hX _).aemeasurable).2 inferInstance
    refine (Measure.pi_eq (μ' := P.map V) fun S hS => ?_).symm
    rw [Measure.map_apply hVm (MeasurableSet.univ_pi hS), hV1 S hS]
    exact Finset.prod_congr rfl fun i _ => (Measure.map_apply (hX _) (hS i)).symm
  · set p1 : Set (Set Ω) := (preimage V) ''
      (univ.pi '' univ.pi fun _ : Fin n => {s : Set R | MeasurableSet s}) with hp1
    set p2 : Set (Set Ω) := (preimage fun ω => (L ω, F ω)) ''
      image2 (· ×ˢ ·) {s : Set (ℕ → R) | MeasurableSet s} {s : Set (ℕ → R) | MeasurableSet s}
      with hp2
    have hpre : ∀ {α β : Type _} (f : α → β) (C : Set (Set β)), IsPiSystem C →
        IsPiSystem (preimage f '' C) := by
      rintro α β f C hC _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩ h
      exact ⟨s ∩ s', hC s hs s' hs' (nonempty_of_nonempty_preimage (f := f) h), rfl⟩
    refine IndepSets.indep (p1 := p1) (p2 := p2) hVm.comap_le (hLm.prodMk hFm).comap_le
      (hpre V _ isPiSystem_pi) (hpre _ _ isPiSystem_prod) ?_ ?_ ?_
    · rw [hp1, ← MeasurableSpace.comap_generateFrom, generateFrom_pi]
    · rw [hp2, ← MeasurableSpace.comap_generateFrom, generateFrom_prod]
    · rw [IndepSets_iff]
      rintro _ _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩ ⟨_, ⟨U, hU, W, hW, rfl⟩, rfl⟩
      have hS' : ∀ i, MeasurableSet (S i) := fun i => hS i trivial
      have e : (fun ω => (L ω, F ω)) ⁻¹' (U ×ˢ W) = L ⁻¹' U ∩ F ⁻¹' W := rfl
      rw [e, hLF U W hU hW, hV1 S hS']
      have h := key S hS' U W hU hW
      rw [show V ⁻¹' univ.pi S ∩ (L ⁻¹' U ∩ F ⁻¹' W) = L ⁻¹' U ∩ V ⁻¹' univ.pi S ∩ F ⁻¹' W by
        rw [← inter_assoc, inter_comm (V ⁻¹' _)], h, mul_right_comm, mul_comm]

end

/-! ### The two statements -/

theorem measurable_xRec {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] (q : ι → ℝ) (η : Ω → ℝ → ℂ)
    (hm : ∀ s, Measurable fun ω => η ω s) (hc : ∀ ω, Continuous (η ω))
    (Z : Ω → C(ℝ, ℝ × ℝ)) (hZ : Measurable Z) (a b : ℝ) :
    Measurable fun ω => xRec q a b (η ω) (Z ω) :=
  (MoT.Pf.S23_T1.t23_1_rec q a b η hm hc).prodMk ((measurable_incr a b).comp hZ)

theorem t23_3_indep {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] (P : Measure Ω)
    [IsProbabilityMeasure P] (q : ι → ℝ) (η : Ω → ℝ → ℂ)
    (hm : ∀ s, Measurable fun ω => η ω s) (hc : ∀ ω, Continuous (η ω))
    (Z : Ω → C(ℝ, ℝ × ℝ)) (hZ : Measurable Z)
    (hI1 : ∀ (c : ℝ) (A B : ℕ → ℝ × ℝ), (∀ m, (A m).1 < (A m).2 ∧ (A m).2 ≤ c) →
      (∀ m, c ≤ (B m).1 ∧ (B m).1 < (B m).2) →
      IndepFun (fun ω m => xRec q (A m).1 (A m).2 (η ω) (Z ω))
        (fun ω m => xRec q (B m).1 (B m).2 (η ω) (Z ω)) P)
    {n : ℕ} (t : Fin (n + 1) → ℝ) (ht : StrictMono t) :
    P.map (fun ω => (fun i : Fin n => xRec q (t i.castSucc) (t i.succ) (η ω) (Z ω),
        (fun m : ℕ => xRec q (t 0 - (m + 1)) (t 0) (η ω) (Z ω),
          fun m : ℕ => xRec q (t (Fin.last n)) (t (Fin.last n) + (m + 1)) (η ω) (Z ω)))) =
      (Measure.pi fun i : Fin n =>
          P.map fun ω => xRec q (t i.castSucc) (t i.succ) (η ω) (Z ω)).prod
        ((P.map fun ω (m : ℕ) => xRec q (t 0 - (m + 1)) (t 0) (η ω) (Z ω)).prod
          (P.map fun ω (m : ℕ) =>
            xRec q (t (Fin.last n)) (t (Fin.last n) + (m + 1)) (η ω) (Z ω))) := by
  have hX : ∀ I : ℝ × ℝ, Measurable fun ω => xRec q I.1 I.2 (η ω) (Z ω) := fun I =>
    measurable_xRec q η hm hc Z hZ I.1 I.2
  obtain ⟨h1, h2, h3⟩ := indep (X := fun I ω => xRec q I.1 I.2 (η ω) (Z ω)) hX hI1 t ht
    _ rfl _ _ rfl rfl
  have hVm : Measurable fun ω (i : Fin n) => xRec q (t i.castSucc) (t i.succ) (η ω) (Z ω) :=
    measurable_pi_iff.2 fun i => hX (_, _)
  have hLm : Measurable fun ω (m : ℕ) => xRec q (t 0 - (m + 1)) (t 0) (η ω) (Z ω) :=
    measurable_pi_iff.2 fun m => hX (_, _)
  have hFm : Measurable fun ω (m : ℕ) =>
      xRec q (t (Fin.last n)) (t (Fin.last n) + (m + 1)) (η ω) (Z ω) :=
    measurable_pi_iff.2 fun m => hX (_, _)
  rw [(indepFun_iff_map_prod_eq_prod_map_map hVm.aemeasurable (hLm.prodMk hFm).aemeasurable).1 h3,
    (indepFun_iff_map_prod_eq_prod_map_map hLm.aemeasurable hFm.aemeasurable).1 h2, h1]

theorem t23_3_cond {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] (P : Measure Ω)
    [IsProbabilityMeasure P] (q : ι → ℝ) (η : Ω → ℝ → ℂ)
    (hm : ∀ s, Measurable fun ω => η ω s) (hc : ∀ ω, Continuous (η ω))
    (Z : Ω → C(ℝ, ℝ × ℝ)) (hZ : Measurable Z)
    (hI1 : ∀ (c : ℝ) (A B : ℕ → ℝ × ℝ), (∀ m, (A m).1 < (A m).2 ∧ (A m).2 ≤ c) →
      (∀ m, c ≤ (B m).1 ∧ (B m).1 < (B m).2) →
      IndepFun (fun ω m => xRec q (A m).1 (A m).2 (η ω) (Z ω))
        (fun ω m => xRec q (B m).1 (B m).2 (η ω) (Z ω)) P)
    {n : ℕ} (t : Fin (n + 1) → ℝ) (ht : StrictMono t)
    (G : Ω → ((ℕ → (ι × ι × ι → OnePoint ℂ) × C(ℝ, ℝ × ℝ)) ×
        (ℕ → (ι × ι × ι → OnePoint ℂ) × C(ℝ, ℝ × ℝ))) × C(ℝ, ℝ × ℝ))
    (hG : G = fun ω => ((fun m : ℕ => xRec q (t 0 - (m + 1)) (t 0) (η ω) (Z ω),
        fun m : ℕ => xRec q (t (Fin.last n)) (t (Fin.last n) + (m + 1)) (η ω) (Z ω)),
      incr (t 0) (t (Fin.last n)) (Z ω)))
    (S : Set _) (hS : MeasurableSet S) (T : Fin n → Set (ι × ι × ι → OnePoint ℂ))
    (hT : ∀ i, MeasurableSet (T i)) :
    P (G ⁻¹' S ∩ {ω | ∀ i, intervalRec q (t i.castSucc) (t i.succ) (η ω) ∈ T i}) =
      ∫⁻ ω in G ⁻¹' S, ∏ i : Fin n,
        condDistrib (fun ω => intervalRec q (t i.castSucc) (t i.succ) (η ω))
          (fun ω => incr (t i.castSucc) (t i.succ) (Z ω)) P
          (incr (t i.castSucc) (t i.succ) (Z ω)) (T i) ∂P := by
  have hX : ∀ I : ℝ × ℝ, Measurable fun ω => xRec q I.1 I.2 (η ω) (Z ω) := fun I =>
    measurable_xRec q η hm hc Z hZ I.1 I.2
  obtain ⟨h1, -, h3⟩ := indep (X := fun I ω => xRec q I.1 I.2 (η ω) (Z ω)) hX hI1 t ht
    _ rfl _ _ rfl rfl
  have hr : ∀ i : Fin n, Measurable fun ω => intervalRec q (t i.castSucc) (t i.succ) (η ω) :=
    fun i => MoT.Pf.S23_T1.t23_1_rec q _ _ η hm hc
  have hb : ∀ i : Fin n, Measurable fun ω => incr (t i.castSucc) (t i.succ) (Z ω) :=
    fun i => (measurable_incr _ _).comp hZ
  set V : Ω → Fin n → (ι × ι × ι → OnePoint ℂ) × C(ℝ, ℝ × ℝ) :=
    fun ω i => xRec q (t i.castSucc) (t i.succ) (η ω) (Z ω) with hVd
  set Y := fun ω => ((fun m : ℕ => xRec q (t 0 - (m + 1)) (t 0) (η ω) (Z ω)),
    fun m : ℕ => xRec q (t (Fin.last n)) (t (Fin.last n) + (m + 1)) (η ω) (Z ω)) with hYd
  set B : Ω → Fin n → C(ℝ, ℝ × ℝ) :=
    fun ω i => incr (t i.castSucc) (t i.succ) (Z ω) with hBd
  have hVm : Measurable V := measurable_pi_iff.2 fun i => hX (_, _)
  have hYm : Measurable Y := (measurable_pi_iff.2 fun m => hX (_, _)).prodMk
    (measurable_pi_iff.2 fun m => hX (_, _))
  have hBm : Measurable B := measurable_pi_iff.2 hb
  -- the laws of the pairs, increments first
  set μ : Fin n → Measure (C(ℝ, ℝ × ℝ) × (ι × ι × ι → OnePoint ℂ)) := fun i =>
    P.map fun ω => (incr (t i.castSucc) (t i.succ) (Z ω),
      intervalRec q (t i.castSucc) (t i.succ) (η ω)) with hμ
  have hμp : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff ((hb i).prodMk (hr i)).aemeasurable).2 inferInstance
  have hsw : ∀ i : Fin n, (μ i).map Prod.swap =
      P.map fun ω => xRec q (t i.castSucc) (t i.succ) (η ω) (Z ω) := fun i => by
    rw [hμ, Measure.map_map measurable_swap ((hb i).prodMk (hr i))]; rfl
  have hfst : ∀ i : Fin n, (μ i).fst =
      P.map fun ω => incr (t i.castSucc) (t i.succ) (Z ω) := fun i => by
    exact Measure.fst_map_prodMk (hb i) (hr i)
  set f : (Fin n → C(ℝ, ℝ × ℝ)) → ℝ≥0∞ := fun b => ∏ i, (μ i).condKernel (b i) (T i) with hf
  have hfm : Measurable f := Finset.measurable_prod _ fun i _ =>
    (Kernel.measurable_coe _ (hT i)).comp (measurable_pi_apply i)
  set E : Set (Fin n → (ι × ι × ι → OnePoint ℂ) × C(ℝ, ℝ × ℝ)) := {x | ∀ i, (x i).1 ∈ T i}
    with hE
  have hEm : MeasurableSet E := by
    rw [hE, ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i).fst (hT i)
  have hsnd : Measurable fun (x : Fin n → (ι × ι × ι → OnePoint ℂ) × C(ℝ, ℝ × ℝ)) i =>
      (x i).2 := measurable_pi_iff.2 fun i => (measurable_pi_apply i).snd
  have hlawV : P.map V = Measure.pi fun i => (μ i).map Prod.swap := by
    rw [h1]; exact congrArg _ (funext fun i => (hsw i).symm)
  have hdens : ((P.map V).restrict E).map (fun x i => (x i).2) =
      (Measure.pi fun i => (μ i).fst).withDensity f := by
    rw [hlawV]; exact pi_restrict_map μ T hT
  have hlawB : P.map B = Measure.pi fun i => (μ i).fst := by
    have h := pi_restrict_map μ (fun _ => univ) (fun _ => .univ)
    simp only [mem_univ, implies_true, ofPred_true, Measure.restrict_univ, measure_univ,
      Finset.prod_const_one] at h
    rw [← hlawV, Measure.map_map hsnd hVm] at h
    exact h.trans withDensity_one
  -- the two measures on the exterior records and the increments
  have hYB : P.map (fun ω => (Y ω, B ω)) = (P.map Y).prod (P.map B) :=
    (indepFun_iff_map_prod_eq_prod_map_map hYm.aemeasurable hBm.aemeasurable).1
      (h3.symm.comp measurable_id hsnd)
  have hmain : (P.restrict (V ⁻¹' E)).map (fun ω => (Y ω, B ω)) =
      (P.map fun ω => (Y ω, B ω)).withDensity fun p => f p.2 := by
    have h2 : (P.map fun ω => (Y ω, B ω)).withDensity (fun p => f p.2) =
        (P.map Y).prod ((Measure.pi fun i => (μ i).fst).withDensity f) := by
      rw [hYB, hlawB, prod_withDensity_right hfm]
    rw [h2, ← hdens]
    have : IsFiniteMeasure (((P.map V).restrict E).map fun x i => (x i).2) :=
      Measure.isFiniteMeasure_map _ _
    refine (Measure.prod_eq fun D C hD hC => ?_).symm
    rw [Measure.map_apply (hYm.prodMk hBm) (hD.prod hC),
      Measure.restrict_apply (hYm.prodMk hBm (hD.prod hC)), Measure.map_apply hYm hD,
      Measure.map_apply hsnd hC, Measure.restrict_apply (hsnd hC),
      Measure.map_apply hVm ((hsnd hC).inter hEm)]
    have e : (fun ω => (Y ω, B ω)) ⁻¹' (D ×ˢ C) ∩ V ⁻¹' E =
        Y ⁻¹' D ∩ V ⁻¹' ((fun x i => (x i).2) ⁻¹' C ∩ E) := by
      rw [preimage_inter, ← inter_assoc]; rfl
    rw [e, inter_comm, mul_comm]
    exact h3.measure_inter_preimage_eq_mul _ _ ((hsnd hC).inter hEm) hD
  -- the conditioning on `Y` and `B_J` is that on `Y` and the increments
  set W : Set (((ℕ → (ι × ι × ι → OnePoint ℂ) × C(ℝ, ℝ × ℝ)) ×
      (ℕ → (ι × ι × ι → OnePoint ℂ) × C(ℝ, ℝ × ℝ))) × (Fin n → C(ℝ, ℝ × ℝ))) :=
    {p | (p.1, ∑ i, p.2 i) ∈ S} with hW
  have hWm : MeasurableSet W := by
    have hsum : Continuous fun b : Fin n → C(ℝ, ℝ × ℝ) => ∑ i, b i :=
      continuous_finsetSum _ fun i _ => continuous_apply i
    exact (measurable_fst.prodMk (hsum.measurable.comp measurable_snd)) hS
  have hJ : ∀ ω, ∑ i, B ω i = incr (t 0) (t (Fin.last n)) (Z ω) := by
    intro ω
    set τ : ℕ → ℝ := fun i => t ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩ with hτd
    have hτ : Monotone τ := fun i j h => ht.monotone (Fin.mk_le_mk.2 (min_le_min_right n h))
    have hτc : ∀ i : Fin n, τ i = t i.castSucc := fun i =>
      congrArg t (Fin.ext (min_eq_left i.2.le))
    have hτn : ∀ i : Fin n, τ (i + 1) = t i.succ := fun i =>
      congrArg t (Fin.ext (min_eq_left i.2))
    have hτ0 : τ 0 = t 0 := congrArg t (Fin.ext (Nat.zero_min n))
    have hτl : τ n = t (Fin.last n) := congrArg t (Fin.ext (min_self n))
    rw [← hτ0, ← hτl, ← sum_incr hτ,
      ← Fin.sum_univ_eq_sum_range fun i => incr (τ i) (τ (i + 1)) (Z ω)]
    exact Finset.sum_congr rfl fun i _ => by rw [hBd, hτc, hτn]
  have hGW : G ⁻¹' S = (fun ω => (Y ω, B ω)) ⁻¹' W := by
    ext ω
    rw [hG, mem_preimage, mem_preimage, hW, mem_ofPred_eq, hJ]
  have hTE : {ω | ∀ i, intervalRec q (t i.castSucc) (t i.succ) (η ω) ∈ T i} = V ⁻¹' E := rfl
  have h := DFunLike.congr_fun hmain W
  rw [Measure.map_apply (hYm.prodMk hBm) hWm, Measure.restrict_apply (hYm.prodMk hBm hWm),
    withDensity_apply _ hWm] at h
  rw [hGW, hTE]
  have hf2 : Measurable fun p : ((ℕ → (ι × ι × ι → OnePoint ℂ) × C(ℝ, ℝ × ℝ)) ×
      (ℕ → (ι × ι × ι → OnePoint ℂ) × C(ℝ, ℝ × ℝ))) × (Fin n → C(ℝ, ℝ × ℝ)) => f p.2 :=
    Measurable.comp (g := f) (f := Prod.snd) hfm measurable_snd
  refine h.trans ((setLIntegral_map hWm hf2 (hYm.prodMk hBm)).trans ?_)
  simp only [condDistrib]
  rfl

end MoT.Pf.S23_T3
