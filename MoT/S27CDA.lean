import MoT.S33J2

/-!
# 27.C4, part A: a forest is a Borel function of the list of its marked jumps

`seen F` is what the σ-algebra of `Forest` sees; `encList F` the list (time, size, disk) of the jumps. If the path is the stable process with
`E e^{-λX_t} = e^{tλ^p}`, then almost surely `seen F = readL (encList F)` for one Borel map `readL` (`seen_eq`). So the law of a random forest is
known as soon as its list is Poisson (`ident_forest`), and for the forested line the intensity is `dt ⊗ levyUp p ⊗ rootedAt` (`raw_poisson`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27CD

open MoT.For MoT.Lev MoT.Zip MoT.Sk33 MoT.Pf.S27_F1
open MoT.Sec27 (levyUp)

variable {γ : ℝ} {s : Side} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- What the σ-algebra of the records sees. -/
def seen (F : Forest γ s) : ((ℝ≥0 → ℝ) × Measure (ℝ≥0 × RDisk γ)) × Prop := ((F.path, markMeasure (jumps F.path) F.disk), IsCadlag F.path)

theorem measurable_seen : Measurable (seen : Forest γ s → _) := comap_measurable _

theorem measurable_forest {f : Ω → Forest γ s} (h : Measurable fun ω => seen (f ω)) : Measurable f := measurable_comap_iff.2 h

theorem aemeasurable_forest {f : Ω → Forest γ s} (h : AEMeasurable (fun ω => seen (f ω)) P) : AEMeasurable f P := by
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨A, hA, hAm, hA0⟩ := exists_measurable_superset_of_null (ae_iff.1 he)
  refine ⟨fun ω => if ω ∈ A then default else f ω, measurable_forest ?_, ?_⟩
  · have e : (fun ω => seen (if ω ∈ A then default else f ω)) = fun ω => if ω ∈ A then seen (default : Forest γ s) else g ω := by
      funext ω
      by_cases h : ω ∈ A
      · simp only [ite_eq_left h]
      · simp only [ite_eq_right h]
        by_contra h'
        exact h (hA h')
    rw [e]
    exact Measurable.ite hAm measurable_const hg
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hA0] with ω h
    exact (ite_eq_right h).symm

/-- The disk with its time. -/
def dropSize (q : ℝ≥0 × ℝ × RDisk γ) : ℝ≥0 × RDisk γ := (q.1, q.2.2)

theorem measurable_dropSize : Measurable (dropSize (γ := γ)) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)

/-- The record read from the list of its marked jumps. -/
def readL (γ : ℝ) (N : Measure (ℝ≥0 × ℝ × RDisk γ)) : ((ℝ≥0 → ℝ) × Measure (ℝ≥0 × RDisk γ)) × Prop :=
  ((compPath (pIdx γ) N, N.map dropSize), True)

theorem measurable_readL (γ : ℝ) : Measurable (readL γ) :=
  ((S33J2.measurable_compPath (pIdx γ)).prodMk (Measure.measurable_map _ measurable_dropSize)).prodMk measurable_const

theorem seen_eq [IsProbabilityMeasure P] (hγ : γ ∈ Ioo (√2) 2) {f : Ω → Forest γ s} (hX : IsPosStable (pIdx γ) 1 (fun t ω => (f ω).path t) P) :
    ∀ᵐ ω ∂P, seen (f ω) = readL γ (encList (f ω)) := by
  obtain ⟨N₀, -, -, h⟩ := stable_jumps hX (index_range hγ) one_pos
  filter_upwards [h] with ω ⟨h1, _, h3, h4⟩
  have e1 : (f ω).path = compPath (pIdx γ) (encList (f ω)) := by
    rw [S33J2.compPath_eq, encList, S33J2.map_markMeasure]
    exact h3.trans (by rw [h4]; rfl)
  have e2 : markMeasure (jumps (f ω).path) (f ω).disk = (encList (f ω)).map dropSize := by
    rw [encList, markMeasure, markMeasure, Measure.map_sum measurable_dropSize.aemeasurable]
    congr 1
    funext u
    rw [Measure.map_dirac' measurable_dropSize]
    rfl
  have e3 : IsCadlag (f ω).path = True := eq_true h1
  exact Prod.ext (Prod.ext e1 e2) e3

theorem aem_forest [IsProbabilityMeasure P] (hγ : γ ∈ Ioo (√2) 2) {f : Ω → Forest γ s} (hX : IsPosStable (pIdx γ) 1 (fun t ω => (f ω).path t) P)
    (hN : AEMeasurable (fun ω => encList (f ω)) P) : AEMeasurable f P :=
  aemeasurable_forest (((measurable_readL γ).comp_aemeasurable hN).congr ((seen_eq hγ hX).mono fun _ h => h.symm))

/-- Two random forests with stable paths and lists of one law have one law. -/
theorem ident_forest {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (hγ : γ ∈ Ioo (√2) 2)
    {f : Ω → Forest γ s} {f' : Ω' → Forest γ s} (hX : IsPosStable (pIdx γ) 1 (fun t ω => (f ω).path t) P)
    (hX' : IsPosStable (pIdx γ) 1 (fun t ω => (f' ω).path t) P')
    (hN : IdentDistrib (fun ω => encList (f ω)) (fun ω => encList (f' ω)) P P') : IdentDistrib f f' P P' := by
  have m := aem_forest hγ hX hN.aemeasurable_fst
  have m' := aem_forest hγ hX' hN.aemeasurable_snd
  refine ⟨m, m', Measure.ext fun B hB => ?_⟩
  obtain ⟨C, hC, rfl⟩ := hB
  have hC' : MeasurableSet ((seen : Forest γ s → _) ⁻¹' C) := measurable_seen hC
  refine (Measure.map_apply_of_aemeasurable m hC').trans (Eq.trans ?_ (Measure.map_apply_of_aemeasurable m' hC').symm)
  have h1 : P (f ⁻¹' (seen ⁻¹' C)) = P ((fun ω => encList (f ω)) ⁻¹' (readL γ ⁻¹' C)) :=
    measure_congr ((seen_eq hγ hX).mono fun ω h => congrArg (· ∈ C) h)
  have h2 : P' (f' ⁻¹' (seen ⁻¹' C)) = P' ((fun ω => encList (f' ω)) ⁻¹' (readL γ ⁻¹' C)) :=
    measure_congr ((seen_eq hγ hX').mono fun ω h => congrArg (· ∈ C) h)
  exact h1.trans ((hN.measure_mem_eq (measurable_readL γ hC)).trans h2.symm)

/-! ## The list of the forested line -/

theorem pos_range (hγ : γ ∈ Ioo (√2) 2) : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩

/-- The laws of the rooted disks as a Markov kernel in the perimeter: the kernel of 27.L1, read on surfaces. -/
def rootKer (hγ : γ ∈ Ioo (√2) 2) : Kernel ℝ (RDisk γ) := (MoT.S27FO.l1_hasMarks hγ).choose.map (RDisk.mk γ)

instance (hγ : γ ∈ Ioo (√2) 2) : IsMarkovKernel (rootKer hγ) := by
  have := (MoT.S27FO.l1_hasMarks hγ).choose_spec.choose
  unfold rootKer
  exact Kernel.IsMarkovKernel.map _ (RDisk.measurable_mk γ)

theorem rootKer_apply (hγ : γ ∈ Ioo (√2) 2) {l : ℝ} (hl : 0 < l) : rootKer hγ l = rootedAt γ l := by
  obtain ⟨_, _, hK, -⟩ := (MoT.S27FO.l1_hasMarks hγ).choose_spec
  rw [rootKer, Kernel.map_apply _ (RDisk.measurable_mk γ), hK l hl, rootedAt]

/-- The intensity of the marked jumps of the forested line. -/
def lineInt (hγ : γ ∈ Ioo (√2) 2) : Measure (ℝ≥0 × ℝ × RDisk γ) := leb.prod (levyUp (pIdx γ) ⊗ₘ rootKer hγ)

instance (hγ : γ ∈ Ioo (√2) 2) : SigmaFinite (lineInt hγ) := by unfold lineInt; infer_instance

/-- A disk with its size, as a surface. -/
def surf (γ : ℝ) (q : ℝ≥0 × ℝ × HField) : ℝ≥0 × ℝ × RDisk γ := (q.1, q.2.1, RDisk.mk γ q.2.2)

theorem measurable_surf (γ : ℝ) : Measurable (surf γ) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk ((RDisk.measurable_mk γ).comp (measurable_snd.comp measurable_snd)))

theorem raw_stable (hγ : γ ∈ Ioo (√2) 2) : IsPosStable (pIdx γ) 1 (fun t r => (toForest γ s r).path t) (rawForest γ) := (MoT.S27FO.l1_path hγ).2

/-- **The list of the forested line is Poisson.** -/
theorem raw_poisson (hγ : γ ∈ Ioo (√2) 2) : AEMeasurable (fun r => encList (toForest γ s r)) (rawForest γ) ∧
    IsPoisson (fun r => encList (toForest γ s r)) (lineInt hγ) (rawForest γ) := by
  obtain ⟨K, _, D, hK, hD, hdisk⟩ := MoT.S27FO.l1_hasMarks hγ
  have h1 := f1_marked_poisson (index_range hγ) (MoT.S27FO.l1_path hγ).2 hD
  have h1m := POIA.aemeasurable h1
  have he : (fun r => encList (toForest γ s r)) =ᵐ[rawForest γ] fun r =>
      (markMeasure (jumps (path (fun t r => rawPath (4 / γ ^ 2) r t) r)) fun t =>
        (jump (path (fun t r => rawPath (4 / γ ^ 2) r t) r) t, D t r)).map (surf γ) := by
    filter_upwards [hdisk] with r hr
    rw [encList, markMeasure, markMeasure, Measure.map_sum (measurable_surf γ).aemeasurable]
    congr 1
    funext v
    rw [Measure.map_dirac' (measurable_surf γ), hr v v.2 s]
    rfl
  have hm := ((Measure.measurable_map _ (measurable_surf γ)).comp_aemeasurable h1m)
  refine ⟨hm.congr he.symm, POIA.isPoisson_of_identDistrib ?_ (IdentDistrib.of_ae_eq hm he.symm)⟩
  have h2 := POIA.isPoisson_map h1 (measurable_surf γ)
  have e : (leb.prod (levyUp (4 / γ ^ 2) ⊗ₘ K)).map (surf γ) = lineInt hγ := by
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    have hg' := hg.comp (measurable_surf γ)
    rw [lintegral_map hg (measurable_surf γ), lineInt, lintegral_prod (fun q => g (surf γ q)) hg'.aemeasurable, lintegral_prod _ hg.aemeasurable]
    refine lintegral_congr fun v => ?_
    have a1 : Measurable fun x : ℝ × HField => g (surf γ (v, x)) := hg'.comp measurable_prodMk_left
    have a2 : Measurable fun x : ℝ × RDisk γ => g (v, x) := hg.comp measurable_prodMk_left
    rw [Measure.lintegral_compProd a1, Measure.lintegral_compProd a2]
    refine lintegral_congr_ae ?_
    have hpos : ∀ᵐ l ∂levyUp (4 / γ ^ 2), 0 < l :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hpos] with l hl
    rw [hK l hl, rootKer_apply hγ hl, rootedAt, lintegral_map (f := fun d => g (v, l, d)) (a2.comp measurable_prodMk_left) (RDisk.measurable_mk γ)]
    rfl
  exact e ▸ h2

/-- **The law of a random forest with stable path and Poisson list is that of the forested line.** -/
theorem law_of_list [IsProbabilityMeasure P] (hγ : γ ∈ Ioo (√2) 2) {f : Ω → Forest γ s}
    (hX : IsPosStable (pIdx γ) 1 (fun t ω => (f ω).path t) P) (hm : AEMeasurable (fun ω => encList (f ω)) P)
    (hN : IsPoisson (fun ω => encList (f ω)) (lineInt hγ) P) : HasLawOn P f (forestLaw γ s) := by
  obtain ⟨h1, h2⟩ := raw_poisson (s := s) hγ
  have h := ident_forest hγ hX (raw_stable (s := s) hγ) (POIA.identDistrib hN h2 hm h1)
  exact ⟨h.aemeasurable_fst, h.map_eq⟩

/-- Forests with independent lists are independent. -/
theorem indep_of_list [IsProbabilityMeasure P] (hγ : γ ∈ Ioo (√2) 2) {f : Ω → Forest γ .left} {g : Ω → Forest γ .right}
    (hX : IsPosStable (pIdx γ) 1 (fun t ω => (f ω).path t) P) (hY : IsPosStable (pIdx γ) 1 (fun t ω => (g ω).path t) P)
    (hi : IndepFun (fun ω => encList (f ω)) (fun ω => encList (g ω)) P) : IndepFun f g P := by
  have h : IndepFun (fun ω => seen (f ω)) (fun ω => seen (g ω)) P :=
    (hi.comp (measurable_readL γ) (measurable_readL γ)).congr ((seen_eq hγ hX).mono fun _ h => h.symm)
      ((seen_eq hγ hY).mono fun _ h => h.symm)
  rw [IndepFun_iff_Indep] at h ⊢
  have e1 : MeasurableSpace.comap f inferInstance = MeasurableSpace.comap (fun ω => seen (f ω)) inferInstance := MeasurableSpace.comap_comp
  have e2 : MeasurableSpace.comap g inferInstance = MeasurableSpace.comap (fun ω => seen (g ω)) inferInstance := MeasurableSpace.comap_comp
  rw [e1, e2]
  exact h

end MoT.S27CD
