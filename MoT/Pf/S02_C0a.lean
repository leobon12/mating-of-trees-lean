import InteractingSLE.Spec.Sec2.RestartMarkov
import Mathlib
import QuantumZipper.Proofs.Probability.BMExistence

/-!
# Processes with independent stationary increments: augmentation and the strong Markov property

Tools for Section 2, piece C0, for a process with values in a normed space and continuous paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MoT.Pf.S02_C0

open InteractingSLE.Sec2.Restart

section General

variable {Ω : Type*} {m m₁ m₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ## The sets which agree a.e. with a set of a σ-algebra -/

/-- The measurable sets which agree a.e. with a set of `m`. -/
@[instance_reducible]
def augm (P : Measure Ω) (m : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' A := MeasurableSet[mΩ] A ∧ ∃ A', MeasurableSet[m] A' ∧ A =ᵐ[P] A'
  measurableSet_empty := ⟨@MeasurableSet.empty Ω mΩ, ∅, @MeasurableSet.empty Ω m, EventuallyEq.rfl⟩
  measurableSet_compl A h := by
    obtain ⟨hA, A', hA', e⟩ := h
    exact ⟨hA.compl, A'ᶜ, hA'.compl, e.compl⟩
  measurableSet_iUnion f h := by
    choose hf f' hf' e using h
    exact ⟨MeasurableSet.iUnion hf, ⋃ n, f' n, MeasurableSet.iUnion hf', Filter.EventuallyEqSet.countable_iUnion e⟩

lemma augm_le : augm P m ≤ mΩ := fun _ h => h.1

lemma augm_mono (h : m₁ ≤ m₂) : augm P m₁ ≤ augm P m₂ := by
  rintro A ⟨hA, A', hA', e⟩
  exact ⟨hA, A', h _ hA', e⟩

lemma le_augm (h : m ≤ mΩ) : m ≤ augm P m :=
  fun A hA => ⟨h A hA, A, hA, EventuallyEq.rfl⟩

lemma augm_null {A : Set Ω} (hA : MeasurableSet A) (h0 : P A = 0) :
    MeasurableSet[augm P m] A :=
  ⟨hA, ∅, @MeasurableSet.empty Ω m, ae_eq_empty.2 h0⟩

lemma indep_augm (h : Indep m₁ m₂ P) : Indep (augm P m₁) m₂ P := by
  rw [Indep_iff] at h ⊢
  rintro A G ⟨-, A', hA', e⟩ hG
  rw [measure_congr (e.inter (EventuallyEq.refl _ G)), measure_congr e]
  exact h _ _ hA' hG

/-! ## Independence and restricted laws -/

lemma restrict_map_of_indep {β : Type*} [MeasurableSpace β] (hm : m ≤ mΩ)
    {Y : Ω → β} (hY : Measurable Y) (h : Indep m (MeasurableSpace.comap Y inferInstance) P)
    {A : Set Ω} (hA : MeasurableSet[m] A) : (P.restrict A).map Y = P A • P.map Y := by
  ext s hs
  rw [Measure.map_apply hY hs, Measure.restrict_apply (hY hs), Measure.smul_apply,
    Measure.map_apply hY hs, smul_eq_mul, inter_comm]
  exact (Indep_iff _ _ _).1 h _ _ hA ⟨s, hs, rfl⟩

lemma indep_of_restrict_map {β : Type*} [MeasurableSpace β]
    {Y : Ω → β} (hY : Measurable Y)
    (h : ∀ A, MeasurableSet[m] A → (P.restrict A).map Y = P A • P.map Y) :
    Indep m (MeasurableSpace.comap Y inferInstance) P := by
  rw [Indep_iff]
  rintro A _ hA ⟨s, hs, rfl⟩
  have := congrArg (fun μ : Measure β => μ s) (h A hA)
  simp only [Measure.map_apply hY hs, Measure.restrict_apply (hY hs), Measure.smul_apply,
    smul_eq_mul] at this
  rwa [inter_comm] at this

/-- Independence from the whole path follows from independence from all finite families. -/
lemma indep_comap_pi {ι β : Type*} [MeasurableSpace β] [IsZeroOrProbabilityMeasure P]
    (hm : m ≤ mΩ) {Y : ι → Ω → β} (hY : ∀ i, Measurable (Y i))
    (h : ∀ I : Finset ι, Indep m (MeasurableSpace.comap (fun ω (i : I) => Y i ω) MeasurableSpace.pi) P) :
    Indep m (MeasurableSpace.comap (fun ω i => Y i ω) MeasurableSpace.pi) P := by
  classical
  set F : Finset ι → MeasurableSpace Ω := fun I =>
    MeasurableSpace.comap (fun ω (i : I) => Y i ω) MeasurableSpace.pi with hF
  have hmono : Monotone F := by
    intro I J hIJ
    have e : (fun ω (i : I) => Y i ω) = Finset.restrict₂ (π := fun _ => β) hIJ ∘ fun ω (i : J) => Y i ω := rfl
    simp only [hF]
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Finset.measurable_restrict₂ hIJ).comap_le
  have hle : ∀ I, F I ≤ mΩ := fun I => (Measurable.of_eval fun i : I => hY i).comap_le
  have hsup : Indep (⨆ I, F I) m P :=
    indep_iSup_of_monotone (fun I => (h I).symm) hle hm hmono
  refine (indep_of_indep_of_le_left hsup ?_).symm
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_le fun i => le_iSup_of_le {i} ?_
  rw [MeasurableSpace.comap_comp]
  have e : (fun b : ι → β => b i) ∘ (fun ω i => Y i ω) =
      (fun v : (({i} : Finset ι) → β) => v ⟨i, Finset.mem_singleton_self i⟩) ∘
        fun ω (j : ({i} : Finset ι)) => Y j ω := rfl
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le

end General

/-! ## Increment paths -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The path of the increments after time `t`. -/
def incPath (Z : ℝ≥0 → Ω → E) (t : ℝ≥0) (ω : Ω) : ℝ≥0 → E := fun u => Z (t + u) ω - Z t ω

lemma measurable_incPath {Z : ℝ≥0 → Ω → E} (hm : ∀ t, Measurable (Z t)) (t : ℝ≥0) :
    Measurable (incPath Z t) :=
  Measurable.of_eval fun u => (hm (t + u)).sub (hm t)

/-- A process with continuous paths whose future increments are independent of the past and have a
law which does not depend on the present time. -/
structure IncProc (𝓕 : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → E) (P : Measure Ω) : Prop where
  meas : ∀ t, Measurable[𝓕 t] (Z t)
  cont : ∀ ω, Continuous fun t => Z t ω
  fut : ∀ t, Indep (𝓕 t) (MeasurableSpace.comap (incPath Z t) MeasurableSpace.pi) P
  stat : ∀ t, P.map (incPath Z t) = P.map (incPath Z 0)

lemma IncProc.measurable {Z : ℝ≥0 → Ω → E} (h : IncProc 𝓕 Z P) (t : ℝ≥0) : Measurable (Z t) :=
  (h.meas t).mono (𝓕.le t) le_rfl

/-! ## The strong Markov property -/

/-- The restarted path, on a set of the past of the stopping time `S`, has `P A` times the law of the
path. -/
theorem IncProc.law_restart [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → E} (h : IncProc 𝓕 Z P)
    {S : Ω → ℝ≥0} (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0))
    {A : Set Ω} (hA : MeasurableSet[hS.measurableSpace] A) :
    (P.restrict A).map (fun ω u => Z (S ω + u) ω - Z (S ω) ω) = P A • P.map (incPath Z 0) := by
  have hZ := h.measurable
  have hjm : Measurable fun p : ℝ≥0 × Ω => Z p.1 p.2 :=
    measurable_uncurry_of_continuous_of_measurable h.cont hZ
  have hSm : Measurable S := by
    have := hS.measurable'
    exact WithTop.measurable_untopA.comp this
  have hZS : ∀ u : ℝ≥0, Measurable fun ω => Z (S ω + u) ω := fun u =>
    hjm.comp ((hSm.add_const u).prodMk measurable_id)
  have hZS0 : Measurable fun ω => Z (S ω) ω := hjm.comp (hSm.prodMk measurable_id)
  set V : Ω → ℝ≥0 → E := fun ω u => Z (S ω + u) ω - Z (S ω) ω with hV
  have hVm : Measurable V := Measurable.of_eval fun u => (hZS u).sub hZS0
  have hAm : MeasurableSet A := hS.measurableSpace_le _ hA
  have hAle : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] (A ∩ {ω | S ω ≤ t}) := fun t => by
    have := ((hS.measurableSet A).1 hA).2 t
    simpa only [WithTop.coe_le_coe] using this
  have hSle : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | S ω ≤ t} := fun t => by
    simpa only [WithTop.coe_le_coe] using hS t
  -- finite-dimensional laws
  have hfin : ∀ I : Finset ℝ≥0, (P.restrict A).map (fun ω (i : I) => V ω i) =
      P A • P.map (fun ω (i : I) => incPath Z 0 ω i) := by
    intro I
    set μI : Measure (I → E) := P.map (fun ω (i : I) => incPath Z 0 ω i) with hμI
    have hinc : ∀ t : ℝ≥0, Measurable fun ω (i : I) => incPath Z t ω i := fun t =>
      (Finset.measurable_restrict I).comp (measurable_incPath hZ t)
    have hstat : ∀ t : ℝ≥0, P.map (fun ω (i : I) => incPath Z t ω i) = μI := by
      intro t
      have e : ∀ s : ℝ≥0, P.map (fun ω (i : I) => incPath Z s ω i) =
          (P.map (incPath Z s)).map I.restrict := fun s =>
        (Measure.map_map (Finset.measurable_restrict I) (measurable_incPath hZ s)).symm
      rw [hμI, e, e, h.stat]
    have hfut : ∀ t : ℝ≥0, Indep (𝓕 t)
        (MeasurableSpace.comap (fun ω (i : I) => incPath Z t ω i) MeasurableSpace.pi) P := by
      intro t
      refine indep_of_indep_of_le_right (h.fut t) ?_
      have e : (fun ω (i : I) => incPath Z t ω i) = I.restrict ∘ incPath Z t := rfl
      rw [e, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (Finset.measurable_restrict I).comap_le
    have : IsProbabilityMeasure μI := (Measure.isProbabilityMeasure_map_iff (hinc 0).aemeasurable).2
      inferInstance
    -- the approximations of the stopping time from above
    set N : ℕ → Ω → ℕ := fun n ω => ⌈S ω * 2 ^ n⌉₊ with hN
    set T : ℕ → ℕ → ℝ≥0 := fun n k => (k : ℝ≥0) / 2 ^ n with hT
    have hNT : ∀ n k ω, N n ω ≤ k ↔ S ω ≤ T n k := fun n k ω => by
      simp only [hN, hT, Nat.ceil_le]
      rw [le_div_iff₀ (by positivity)]
    have hNm : ∀ n, Measurable (N n) := fun n => Nat.measurable_ceil.comp (hSm.mul_const _)
    set Vn : ℕ → Ω → (I → E) := fun n ω i => incPath Z (T n (N n ω)) ω i with hVn
    have hVnm : ∀ n, Measurable (Vn n) := by
      intro n
      have hTm : Measurable fun ω => T n (N n ω) :=
        (measurable_from_nat (f := T n)).comp (hNm n)
      refine Measurable.of_eval fun i => ?_
      exact (hjm.comp ((hTm.add_const _).prodMk measurable_id)).sub
        (hjm.comp (hTm.prodMk measurable_id))
    have hlaw : ∀ n, (P.restrict A).map (Vn n) = P A • μI := by
      intro n
      set B : ℕ → Set Ω := fun k => A ∩ {ω | N n ω = k} with hB
      have hBm : ∀ k, MeasurableSet (B k) := fun k =>
        hAm.inter (hNm n (measurableSet_singleton k))
      have hBd : Pairwise (Function.onFun Disjoint B) := fun k l hkl =>
        disjoint_left.2 fun ω hk hl => hkl (hk.2.symm.trans hl.2)
      have hBU : A = ⋃ k, B k := by
        ext ω; simp [hB]
      have hBF : ∀ k, MeasurableSet[𝓕 (T n k)] (B k) := by
        intro k
        have hbase : MeasurableSet[𝓕 (T n k)] (A ∩ {ω | S ω ≤ T n k}) := hAle _
        cases k with
        | zero =>
          have e : B 0 = A ∩ {ω | S ω ≤ T n 0} := by
            ext ω
            simp only [hB, mem_inter_iff, mem_ofPred_eq, ← hNT, Nat.le_zero]
          rwa [e]
        | succ k =>
          have e : B (k + 1) = (A ∩ {ω | S ω ≤ T n (k + 1)}) ∩ {ω | S ω ≤ T n k}ᶜ := by
            ext ω
            simp only [hB, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, ← hNT, and_assoc,
              and_congr_right_iff]
            intro _; omega
          rw [e]
          refine hbase.inter (𝓕.mono ?_ _ (hSle (T n k))).compl
          simp only [hT]
          gcongr
          exact Nat.le_succ k
      have hk : ∀ k, (P.restrict (B k)).map (Vn n) = P (B k) • μI := by
        intro k
        have e : Vn n =ᵐ[P.restrict (B k)] fun ω (i : I) => incPath Z (T n k) ω i := by
          filter_upwards [ae_restrict_mem (hBm k)] with ω hω
          simp only [hVn, hω.2.symm]
        rw [Measure.map_congr e, restrict_map_of_indep (𝓕.le _) (hinc _) (hfut _) (hBF k), hstat]
      have hPA : P A = ∑' k, P (B k) := by
        conv_lhs => rw [hBU]
        exact measure_iUnion hBd hBm
      conv_lhs => rw [hBU, Measure.restrict_iUnion hBd hBm]
      rw [Measure.map_sum (hVnm n).aemeasurable]
      simp only [hk]
      rw [hPA]
      ext s hs
      simp only [Measure.sum_apply _ hs, Measure.smul_apply, smul_eq_mul, ENNReal.tsum_mul_right]
    -- the limit
    have hlim : ∀ ω, Tendsto (fun n => Vn n ω) atTop (𝓝 fun i : I => V ω i) := by
      intro ω
      have hTlim : Tendsto (fun n => T n (N n ω)) atTop (𝓝 (S ω)) := by
        have hup : ∀ n, S ω ≤ T n (N n ω) := fun n => (hNT n _ ω).1 le_rfl
        have hlo : ∀ n, T n (N n ω) ≤ S ω + (2⁻¹ : ℝ≥0) ^ n := by
          intro n
          have h1 : (N n ω : ℝ≥0) ≤ S ω * 2 ^ n + 1 := (Nat.ceil_lt_add_one zero_le).le
          simp only [hT]
          rw [div_le_iff₀ (by positivity), add_mul, inv_pow, inv_mul_cancel₀ (by positivity)]
          exact h1
        have h2 : Tendsto (fun n : ℕ => S ω + (2⁻¹ : ℝ≥0) ^ n) atTop (𝓝 (S ω)) := by
          have := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ≥0))
            (inv_lt_one_of_one_lt₀ one_lt_two)).const_add (S ω)
          rwa [add_zero] at this
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 hup hlo
      refine tendsto_pi_nhds.2 fun i => ?_
      exact (((h.cont ω).tendsto _).comp (hTlim.add_const _)).sub (((h.cont ω).tendsto _).comp hTlim)
    have hVI : Measurable fun ω (i : I) => V ω i := (Finset.measurable_restrict I).comp hVm
    have : IsFiniteMeasure (P A • μI) := Measure.smul_finite _ (measure_ne_top _ _)
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    have h1 : Tendsto (fun n => ∫ ω, g (Vn n ω) ∂(P.restrict A)) atTop
        (𝓝 (∫ ω, g (fun i : I => V ω i) ∂(P.restrict A))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
        (fun n => (g.continuous.measurable.comp (hVnm n)).aestronglyMeasurable)
        (integrable_const _) (fun n => ae_of_all _ fun ω => g.norm_coe_le_norm _)
        (ae_of_all _ fun ω => (g.continuous.tendsto _).comp (hlim ω))
    have h2 : ∀ n, ∫ ω, g (Vn n ω) ∂(P.restrict A) = ∫ v, g v ∂(P A • μI) := fun n => by
      rw [← hlaw n, integral_map (hVnm n).aemeasurable g.continuous.aestronglyMeasurable]
    rw [integral_map hVI.aemeasurable g.continuous.aestronglyMeasurable]
    exact tendsto_nhds_unique h1 (by simp only [h2]; exact tendsto_const_nhds)
  set μ : Measure (ℝ≥0 → E) := P.map (incPath Z 0)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_incPath hZ 0).aemeasurable).2 inferInstance
  set F : ∀ I : Finset ℝ≥0, Measure (I → E) := fun I => P A • μ.map I.restrict
  have : ∀ I, IsFiniteMeasure (F I) := fun I => Measure.smul_finite _ (measure_ne_top _ _)
  have h1 : IsProjectiveLimit ((P.restrict A).map V) F := by
    intro I
    have e : μ.map I.restrict = P.map (fun ω (i : I) => incPath Z 0 ω i) :=
      Measure.map_map (Finset.measurable_restrict I) (measurable_incPath hZ 0)
    simp only [F, e]
    rw [Measure.map_map (Finset.measurable_restrict I) hVm]
    exact hfin I
  have h2 : IsProjectiveLimit (P A • μ) F := by
    intro I
    exact Measure.map_smul (P A) (Finset.measurable_restrict I).aemeasurable
  exact h1.unique h2

/-- The restarted process is again a process of the same kind, for the restarted filtration, with the
same law, and it is independent of the past of the stopping time. -/
theorem IncProc.restart [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → E} (h : IncProc 𝓕 Z P)
    (S : Ω → ℝ≥0) (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) :
    IncProc (restartFiltration 𝓕 S hS) (fun u ω => Z (S ω + u) ω - Z (S ω) ω) P ∧
      P.map (fun ω u => Z (S ω + u) ω - Z (S ω) ω) = P.map (incPath Z 0) ∧
      Indep hS.measurableSpace
        (MeasurableSpace.comap (fun ω u => Z (S ω + u) ω - Z (S ω) ω) MeasurableSpace.pi) P := by
  have hZ := h.measurable
  have hprog : IsStronglyProgressive 𝓕 Z :=
    StronglyAdapted.isStronglyProgressive_of_continuous (fun t => (h.meas t).stronglyMeasurable) h.cont
  have hmeas : ∀ u, Measurable[restartFiltration 𝓕 S hS u] fun ω => Z (S ω + u) ω - Z (S ω) ω := by
    intro u
    have h1 : Measurable[restartFiltration 𝓕 S hS u] fun ω => Z (S ω + u) ω :=
      measurable_stoppedValue hprog (isStoppingTime_add_const hS u)
    have h2 : Measurable[hS.measurableSpace] fun ω => Z (S ω) ω := measurable_stoppedValue hprog hS
    exact h1.sub (h2.mono (measurableSpace_le_restartFiltration hS u) le_rfl)
  have hm : ∀ u, Measurable fun ω => Z (S ω + u) ω - Z (S ω) ω := fun u =>
    (hmeas u).mono ((restartFiltration 𝓕 S hS).le u) le_rfl
  have hlaw : ∀ {S' : Ω → ℝ≥0} (hS' : IsStoppingTime 𝓕 fun ω => (S' ω : WithTop ℝ≥0)),
      P.map (fun ω u => Z (S' ω + u) ω - Z (S' ω) ω) = P.map (incPath Z 0) := by
    intro S' hS'
    have := h.law_restart hS' (A := univ) MeasurableSet.univ
    rwa [Measure.restrict_univ, measure_univ, one_smul] at this
  have hjm : Measurable fun p : ℝ≥0 × Ω => Z p.1 p.2 :=
    measurable_uncurry_of_continuous_of_measurable h.cont hZ
  have hpath : ∀ {S' : Ω → ℝ≥0}, Measurable S' →
      Measurable fun ω (u : ℝ≥0) => Z (S' ω + u) ω - Z (S' ω) ω := fun hS' =>
    Measurable.of_eval fun u => (hjm.comp ((hS'.add_const u).prodMk measurable_id)).sub
      (hjm.comp (hS'.prodMk measurable_id))
  have hSm : Measurable S := by
    have := hS.measurable'
    exact WithTop.measurable_untopA.comp this
  have hind : ∀ {S' : Ω → ℝ≥0} (hS' : IsStoppingTime 𝓕 fun ω => (S' ω : WithTop ℝ≥0)),
      Measurable S' → Indep hS'.measurableSpace
        (MeasurableSpace.comap (fun ω (u : ℝ≥0) => Z (S' ω + u) ω - Z (S' ω) ω) MeasurableSpace.pi) P := by
    intro S' hS' hS'm
    refine indep_of_restrict_map (hpath hS'm) fun A hA => ?_
    rw [h.law_restart hS' hA, hlaw hS']
  have hincY : ∀ t, incPath (fun u ω => Z (S ω + u) ω - Z (S ω) ω) t =
      fun ω (u : ℝ≥0) => Z ((S ω + t) + u) ω - Z (S ω + t) ω := by
    intro t; funext ω u
    simp only [incPath]
    rw [← add_assoc]; abel
  refine ⟨⟨hmeas, fun ω => ((h.cont ω).comp (continuous_const.add continuous_id)).sub continuous_const,
    fun t => ?_, fun t => ?_⟩, hlaw hS, hind hS hSm⟩
  · rw [hincY]
    exact hind (isStoppingTime_add_const hS t) (hSm.add_const t)
  · rw [hincY, hincY, hlaw (isStoppingTime_add_const hS t), hlaw (isStoppingTime_add_const hS 0)]

/-! ## From independent increments -/

/-- An adapted process whose increments are independent of the past and have a law depending only on
the length of the interval has independent stationary future paths. -/
theorem incProc_of_increments [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → E}
    (hm : ∀ t, Measurable[𝓕 t] (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω)
    (hind : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => Z t ω - Z s ω) inferInstance) (𝓕 s) P)
    (hlaw : ∀ t a b : ℝ≥0, a ≤ b →
      P.map (fun ω => Z (t + b) ω - Z (t + a) ω) = P.map (fun ω => Z b ω - Z a ω)) :
    IncProc 𝓕 Z P := by
  classical
  have hZ : ∀ t, Measurable (Z t) := fun t => (hm t).mono (𝓕.le t) le_rfl
  set vec : ℝ≥0 → (I : Finset ℝ≥0) → Ω → (I → E) := fun t I ω i => Z (t + i) ω - Z t ω with hvec
  have hvm : ∀ t I, Measurable (vec t I) := fun t I =>
    Measurable.of_eval fun i => (hZ _).sub (hZ _)
  have key : ∀ I : Finset ℝ≥0, ∀ t, Indep (𝓕 t) (MeasurableSpace.comap (vec t I) MeasurableSpace.pi) P ∧
      P.map (vec t I) = P.map (vec 0 I) := by
    intro I
    induction I using Finset.induction_on_max with
    | empty =>
      intro t
      have e : ∀ s, vec s ∅ = fun _ i => (isEmptyElim i : E) := fun s => by
        funext ω i; exact isEmptyElim i
      refine ⟨?_, by rw [e, e]⟩
      rw [e, MeasurableSpace.comap_const]
      exact indep_bot_right _
    | insert a I hlt IH =>
      intro t
      set c : ℝ≥0 := I.sup id with hc'
      have hca : c ≤ a := Finset.sup_le fun x hx => (hlt x hx).le
      have hIc : ∀ x ∈ I, x ≤ c := fun x hx => Finset.le_sup (f := id) hx
      have hcI : I.Nonempty → c ∈ I := by
        intro hI
        obtain ⟨x, hx, e⟩ := Finset.exists_mem_eq_sup I hI id
        rw [hc', e]; exact hx
      have hc0 : ¬ I.Nonempty → c = 0 := by
        intro hI
        rw [Finset.not_nonempty_iff_eq_empty] at hI
        simp [hc', hI]
      set J : Finset ℝ≥0 := insert a I
      set D : ℝ≥0 → Ω → E := fun s ω => Z (s + a) ω - Z (s + c) ω with hD
      have hDm : ∀ s, Measurable (D s) := fun s => (hZ _).sub (hZ _)
      set g : (I → E) × E → (J → E) := fun p j =>
        if h : (j : ℝ≥0) ∈ I then p.1 ⟨j, h⟩ else (if h' : c ∈ I then p.1 ⟨c, h'⟩ else 0) + p.2 with hg
      have hgm : Measurable g := by
        refine Measurable.of_eval fun j => ?_
        simp only [hg]
        split_ifs
        · exact (measurable_pi_apply _).comp measurable_fst
        · exact ((measurable_pi_apply _).comp measurable_fst).add measurable_snd
        · exact measurable_const.add measurable_snd
      have hrepr : ∀ s, vec s J = g ∘ fun ω => (vec s I ω, D s ω) := by
        intro s
        funext ω j
        simp only [hvec, hg, hD, Function.comp_apply]
        split_ifs with h1 h2
        · rfl
        · have hj : (j : ℝ≥0) = a := (Finset.mem_insert.1 j.2).resolve_right h1
          rw [hj]; abel
        · have hj : (j : ℝ≥0) = a := (Finset.mem_insert.1 j.2).resolve_right h1
          have : c = 0 := hc0 fun hI => h2 (hcI hI)
          rw [hj, this, add_zero]; abel
      have hIF : MeasurableSpace.comap (vec t I) MeasurableSpace.pi ≤ 𝓕 (t + c) := by
        refine Measurable.comap_le ?_
        refine @Measurable.of_eval _ _ _ (𝓕 (t + c)) _ _ fun i => ?_
        exact ((hm _).mono (𝓕.mono (add_le_add le_rfl (hIc i i.2))) le_rfl).sub
          ((hm _).mono (𝓕.mono le_self_add) le_rfl)
      have hDind : Indep (MeasurableSpace.comap (D t) inferInstance) (𝓕 (t + c)) P :=
        hind _ _ (add_le_add le_rfl hca)
      have htc : 𝓕 t ≤ 𝓕 (t + c) := 𝓕.mono le_self_add
      have h3 : Indep (𝓕 t) (MeasurableSpace.comap (vec t I) MeasurableSpace.pi ⊔
          MeasurableSpace.comap (D t) inferInstance) P :=
        indep_sup_right_of_indep (𝓕.le _) (hvm t I).comap_le (hDm t).comap_le (IH t).1
          (indep_of_indep_of_le_left hDind.symm (sup_le htc hIF))
      refine ⟨indep_of_indep_of_le_right h3 ?_, ?_⟩
      · rw [hrepr, ← MeasurableSpace.comap_comp]
        refine (MeasurableSpace.comap_mono hgm.comap_le).trans ?_
        exact (MeasurableSpace.comap_prodMk (vec t I) (D t)).le
      · have hprod : ∀ s, P.map (fun ω => (vec s I ω, D s ω)) = (P.map (vec s I)).prod (P.map (D s)) := by
          intro s
          have hi : IndepFun (vec s I) (D s) P := by
            rw [IndepFun_iff_Indep]
            have hIFs : MeasurableSpace.comap (vec s I) MeasurableSpace.pi ≤ 𝓕 (s + c) := by
              refine Measurable.comap_le ?_
              refine @Measurable.of_eval _ _ _ (𝓕 (s + c)) _ _ fun i => ?_
              exact ((hm _).mono (𝓕.mono (add_le_add le_rfl (hIc i i.2))) le_rfl).sub
                ((hm _).mono (𝓕.mono le_self_add) le_rfl)
            exact indep_of_indep_of_le_left (hind _ _ (add_le_add le_rfl hca)).symm hIFs
          exact (indepFun_iff_map_prod_eq_prod_map_map (hvm s I).aemeasurable
            (hDm s).aemeasurable).1 hi
        have hDlaw : P.map (D t) = P.map (D 0) := by
          have e0 : D 0 = fun ω => Z a ω - Z c ω := by
            funext ω; simp only [hD, zero_add]
          rw [e0]; exact hlaw t c a hca
        have hm2 : ∀ s, P.map (vec s J) = (P.map (fun ω => (vec s I ω, D s ω))).map g := fun s => by
          rw [hrepr, Measure.map_map hgm ((hvm s I).prodMk (hDm s))]
        rw [hm2, hm2, hprod, hprod, (IH t).2, hDlaw]
  refine ⟨hm, hc, fun t => ?_, fun t => ?_⟩
  · exact indep_comap_pi (𝓕.le t) (fun u => (hZ (t + u)).sub (hZ t)) fun I => (key I t).1
  · have hpm : ∀ s, Measurable (incPath Z s) := measurable_incPath hZ
    have hfin : ∀ s (I : Finset ℝ≥0), (P.map (incPath Z s)).map I.restrict = P.map (vec s I) := fun s I =>
      Measure.map_map (Finset.measurable_restrict I) (hpm s)
    have : ∀ s, IsProbabilityMeasure (P.map (incPath Z s)) := fun s =>
      (Measure.isProbabilityMeasure_map_iff (hpm s).aemeasurable).2 inferInstance
    set F : ∀ I : Finset ℝ≥0, Measure (I → E) := fun I => P.map (vec 0 I)
    have : ∀ I, IsFiniteMeasure (F I) := fun I => by
      simp only [F]; infer_instance
    have h1 : IsProjectiveLimit (P.map (incPath Z t)) F := fun I => by
      rw [hfin]; exact (key I t).2
    have h2 : IsProjectiveLimit (P.map (incPath Z 0)) F := fun I => hfin 0 I
    exact h1.unique h2

end MoT.Pf.S02_C0
