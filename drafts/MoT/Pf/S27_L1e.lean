import MoT.Pf.S27_L1d

/-!
Given the path, the fields at the jumps are independent, with the laws of the disks of the jump sizes:
a reduction to the fact that the disk seed is a probability measure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S27_L1

open MoT.For MoT.Pf.S27_F1

/-- `l ↦ diskAt γ 2 l`. -/
def diskKer (γ : ℝ) [IsProbabilityMeasure (diskSeed γ)] : Kernel ℝ HField :=
  ⟨fun l => diskAt γ 2 l, by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hm : ∀ l, Measurable (resize γ l) := fun l =>
      (measurable_resize γ).comp measurable_prodMk_left
    have e : (fun l => diskAt γ 2 l A) =
        fun l => diskSeed γ (Prod.mk l ⁻¹' ((fun p : ℝ × HField => resize γ p.1 p.2) ⁻¹' A)) := by
      funext l
      rw [diskAt_eq_resize, Measure.map_apply (hm l) hA]
      rfl
    rw [e]
    exact measurable_measure_prodMk_left (measurable_resize γ hA)⟩

instance (γ : ℝ) [IsProbabilityMeasure (diskSeed γ)] : IsMarkovKernel (diskKer γ) := by
  refine ⟨fun l => ?_⟩
  show IsProbabilityMeasure (diskAt γ 2 l)
  rw [diskAt_eq_resize]
  have hm : Measurable (resize γ l) := (measurable_resize γ).comp measurable_prodMk_left
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

/-- A function measurable for the sigma-algebra of the path takes equal values on equal paths. -/
theorem eq_of_path {Ω β γ' : Type*} [MeasurableSpace β] [MeasurableSpace γ'] [MeasurableSingletonClass γ']
    {f : Ω → β} {V : Ω → γ'} (hV : Measurable[MeasurableSpace.comap f inferInstance] V) {a b : Ω} (h : f a = f b) :
    V a = V b := by
  obtain ⟨B, -, hB⟩ := hV (measurableSet_singleton (V a))
  have ha : a ∈ f ⁻¹' B := by rw [hB]; exact mem_singleton _
  have hb : b ∈ f ⁻¹' B := by
    rw [mem_preimage, ← h]
    exact ha
  rw [hB] at hb
  exact (mem_singleton_iff.1 hb).symm

/-! The next four lemmas keep the change of size abstract, so that nothing has to unfold it. -/

theorem elim_attach (o : Option (ℝ × ℝ)) (g : ℝ × ℝ → HField) :
    (o.map fun j => (j.1, j.2, g j)).elim 0 (fun j => Measure.dirac (labelSize j)) =
      o.elim 0 fun j => Measure.dirac (j.1.toNNReal, j.2) := by
  cases o <;> rfl

theorem jumpPoints_attach (γ : ℝ) (q : RawChain ℝ) (h : ℕ → HField) :
    jumpPoints (attachDisk γ (q, h)) = Measure.sum fun n => (q n).elim 0 fun j => Measure.dirac (j.1.toNNReal, j.2) := by
  unfold jumpPoints
  congr 1
  funext m
  exact elim_attach (q m) fun j => resize γ j.2 (h m)

theorem exists_map_iff (o : Option (ℝ × ℝ)) (g : ℝ × ℝ → HField) (v : ℝ) :
    (∃ j, (o.map fun j => (j.1, j.2, g j)) = some j ∧ j.1 = v) ↔ ∃ j, o = some j ∧ j.1 = v := by
  cases o with
  | none => simp
  | some y =>
    constructor
    · rintro ⟨j, hj, h⟩
      rw [Option.map_some, Option.some.injEq] at hj
      exact ⟨y, rfl, (congrArg Prod.fst hj).trans h⟩
    · rintro ⟨j, hj, h⟩
      exact ⟨_, Option.map_some .., (congrArg Prod.fst (Option.some.inj hj)).trans h⟩

theorem has_attach (γ : ℝ) (q : RawChain ℝ) (h : ℕ → HField) (v : ℝ≥0) (k : ℕ) :
    Has v (attachDisk γ (q, h)) k ↔ ∃ j, q k = some j ∧ j.1 = (v : ℝ) :=
  exists_map_iff (q k) (fun j => resize γ j.2 (h k)) v

theorem attach_apply (γ : ℝ) {q : RawChain ℝ} (h : ℕ → HField) {k : ℕ} {a l : ℝ} (hq : q k = some (a, l)) :
    attachDisk γ (q, h) k = some (a, l, resize γ l (h k)) := by
  have e : attachDisk γ (q, h) k = (q k).map fun j => (j.1, j.2, resize γ j.2 (h k)) := rfl
  rw [e, hq, Option.map_some]

theorem mark_of_entry {v : ℝ≥0} {r : RawForest} {a l : ℝ} {x : HField} (he : entry v r = some (a, l, x)) :
    markField v r = x ∧ markSize v r = l := by
  unfold markField markSize
  rw [he]
  exact ⟨rfl, rfl⟩

theorem condIndep_marks {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) [IsProbabilityMeasure (diskSeed γ)] :
    Lev.CondIndepMarks (rawForest γ)
      (MeasurableSpace.comap (Lev.path fun t r => rawPath (4 / γ ^ 2) r t) MeasurableSpace.pi)
      (fun r => Lev.jumps (Lev.path (fun t r => rawPath (4 / γ ^ 2) r t) r)) markField
      (fun v r => diskKer γ (Lev.jump (Lev.path (fun t r => rawPath (4 / γ ^ 2) r t) r) v)) := by
  set p := 4 / γ ^ 2 with hp
  intro n V hV hJ hinj G hG A hA
  set f : RawForest → (ℝ≥0 → ℝ) := Lev.path fun t r => rawPath p r t with hf
  have hfe : ∀ r, f r = rawPath p r := fun r => rfl
  have hfm : Measurable f := measurable_pi_iff.2 fun t => (l1_path hγ).1 t
  have hVm : ∀ i, Measurable (V i) := fun i => (hV i).mono hfm.comap_le le_rfl
  have hGm : MeasurableSet G := hfm.comap_le _ hG
  set μ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod (jumpMeas p) with hμ
  have : SFinite (jumpMeas p) := by unfold jumpMeas; infer_instance
  set Q := poissonSeq μ with hQ
  set H : Measure (ℕ → HField) := Measure.infinitePi fun _ : ℕ => diskSeed γ with hH
  have hseed : asProb (diskSeed γ) = diskSeed γ := by
    unfold asProb
    exact ite_eq_left (inferInstance : IsProbabilityMeasure (diskSeed γ))
  have hraw : rawForest γ = (Q.prod H).map (attachDisk γ) := by
    unfold rawForest
    rw [hseed]
  have hatt := measurable_attachDisk γ
  set h0 : ℕ → HField := fun _ => default with hh0
  set att0 : (ℕ → Option (ℝ × ℝ)) → RawForest := fun q => attachDisk γ (q, h0) with hatt0
  have hatt0m : Measurable att0 := hatt.comp measurable_prodMk_right
  have hpath : ∀ q h, f (attachDisk γ (q, h)) = f (att0 q) := by
    intro q h
    funext t
    show rawPath p (attachDisk γ (q, h)) t = rawPath p (attachDisk γ (q, h0)) t
    rw [rawPath_eq, rawPath_eq]
    have e : jumpPoints (attachDisk γ (q, h)) = jumpPoints (attachDisk γ (q, h0)) := by
      rw [jumpPoints_attach, jumpPoints_attach]
    rw [e]
  have hVq : ∀ i q h, V i (attachDisk γ (q, h)) = V i (att0 q) := fun i q h => eq_of_path (hV i) (hpath q h)
  have hGq : ∀ q h, attachDisk γ (q, h) ∈ G ↔ att0 q ∈ G := by
    intro q h
    obtain ⟨B, -, hB⟩ := hG
    rw [← hB, mem_preimage, mem_preimage, hpath q h]
  -- the sets and the integrand
  set S : Set RawForest := G ∩ {r | ∀ i, markField (V i r) r ∈ A i} with hS
  have hSm : MeasurableSet S := by
    refine hGm.inter ?_
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurable_markField.comp ((hVm i).prodMk measurable_id) (hA i)
  set F : RawForest → ℝ≥0∞ := fun r => ∏ i, diskAt γ 2 (markSize (V i r) r) (A i) with hF
  have hFm : Measurable F := by
    refine Finset.measurable_prod _ fun i _ => ?_
    have h1 : Measurable fun r => markSize (V i r) r := measurable_markSize.comp ((hVm i).prodMk measurable_id)
    exact (Kernel.measurable_coe (diskKer γ) (hA i)).comp h1
  have hnice := ae_nice hγ
  rw [← hp] at hnice
  have hR : (fun r => ∏ i, diskKer γ (Lev.jump (f r) (V i r)) (A i)) =ᵐ[rawForest γ] F := by
    filter_upwards [hnice, hJ] with r h1 h2
    refine Finset.prod_congr rfl fun i _ => ?_
    show diskAt γ 2 (Lev.jump (rawPath p r) (V i r)) (A i) = diskAt γ 2 (markSize (V i r) r) (A i)
    rw [markSize_eq h1 (h2 i)]
  show rawForest γ S = ∫⁻ r in G, ∏ i, diskKer γ (Lev.jump (f r) (V i r)) (A i) ∂rawForest γ
  rw [lintegral_congr_ae (ae_restrict_of_ae hR), ← lintegral_indicator hGm]
  have hall : ∀ᵐ r ∂rawForest γ, Nice p r ∧ (∀ i, V i r ∈ Lev.jumps (rawPath p r)) ∧
      Function.Injective fun i => V i r := hnice.and (hJ.and hinj)
  rw [hraw] at hall
  have hq := Measure.ae_ae_of_ae_prod (ae_of_ae_map hatt.aemeasurable hall)
  rw [hraw, Measure.map_apply hatt hSm, lintegral_map (hFm.indicator hGm) hatt, Measure.prod_apply (hatt hSm),
    lintegral_prod (fun x => G.indicator F (attachDisk γ x)) ((hFm.indicator hGm).comp hatt).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hq] with q hq
  obtain ⟨h1, hn1, hJ1, hinj1⟩ := hq.exists
  -- the entries of the labels, which depend on `q` only
  have hdata : ∀ i, ∃ m a l, q m = some (a, l) ∧ a = (V i (att0 q) : ℝ) ∧
      l = Lev.jump (rawPath p (att0 q)) (V i (att0 q)) := by
    intro i
    obtain ⟨m, j, hm, ha, hl⟩ := hn1.mem _ (hJ1 i)
    unfold attachDisk at hm
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hm
    have e1 : rawPath p (attachDisk γ (q, h1)) = rawPath p (att0 q) := hpath q h1
    rw [hVq i q h1] at ha
    rw [hVq i q h1, e1] at hl
    have hy' : q m = some (y.1, y.2) := hy
    exact ⟨m, y.1, y.2, hy', ha, hl⟩
  choose m a l hm ha hl using hdata
  have hminj : Function.Injective m := by
    intro i i' hii
    have h2 := hm i
    rw [hii, hm i'] at h2
    have h3 : a i' = a i := congrArg Prod.fst (Option.some.inj h2)
    rw [ha, ha, NNReal.coe_inj] at h3
    refine hinj1 ?_
    show V i (attachDisk γ (q, h1)) = V i' (attachDisk γ (q, h1))
    rw [hVq i q h1, hVq i' q h1]
    exact h3.symm
  have huniq : ∀ (i : Fin n) (h : ℕ → HField) (k : ℕ), Has (V i (att0 q)) (attachDisk γ (q, h)) k → k = m i := by
    intro i h k hk
    have htr : ∀ k, Has (V i (att0 q)) (attachDisk γ (q, h)) k → Has (V i (att0 q)) (attachDisk γ (q, h1)) k :=
      fun k hk => (has_attach γ q h1 _ k).2 ((has_attach γ q h _ k).1 hk)
    exact hn1.uniq _ _ _ (htr k hk) ((has_attach γ q h1 _ _).2 ⟨(a i, l i), hm i, ha i⟩)
  have hmark : ∀ (i : Fin n) (h : ℕ → HField),
      markField (V i (att0 q)) (attachDisk γ (q, h)) = resize γ (l i) (h (m i)) ∧
      markSize (V i (att0 q)) (attachDisk γ (q, h)) = l i := fun i h =>
    mark_of_entry (entry_eq (n := m i) (attach_apply γ h (hm i)) (ha i) (huniq i h))
  have hFq : ∀ h, F (attachDisk γ (q, h)) = ∏ i, diskAt γ 2 (l i) (A i) := by
    intro h
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hVq, (hmark i h).2]
  by_cases hqG : att0 q ∈ G
  · have hslice : Prod.mk q ⁻¹' (attachDisk γ ⁻¹' S) =
        Set.pi ↑(Finset.univ.image m) (fun k => ⋂ i ∈ {i | m i = k}, resize γ (l i) ⁻¹' A i) := by
      ext h
      have hmem : h ∈ Prod.mk q ⁻¹' (attachDisk γ ⁻¹' S) ↔ ∀ i, resize γ (l i) (h (m i)) ∈ A i := by
        show attachDisk γ (q, h) ∈ G ∧ (∀ i, markField (V i (attachDisk γ (q, h))) (attachDisk γ (q, h)) ∈ A i) ↔ _
        rw [and_iff_right ((hGq q h).2 hqG)]
        refine forall_congr' fun i => ?_
        rw [hVq, (hmark i h).1]
      rw [hmem]
      simp only [Set.mem_pi, Finset.coe_image, Finset.coe_univ, image_univ, mem_range, mem_iInter,
        mem_ofPred_eq, mem_preimage]
      constructor
      · rintro h2 k - i rfl
        exact h2 i
      · intro h2 i
        exact h2 (m i) ⟨i, rfl⟩ i rfl
    have hres : ∀ i, Measurable (resize γ (l i)) := fun i => (measurable_resize γ).comp measurable_prodMk_left
    have hinter : ∀ i, (⋂ i' ∈ {i' | m i' = m i}, resize γ (l i') ⁻¹' A i') = resize γ (l i) ⁻¹' A i := by
      intro i
      have : {i' | m i' = m i} = {i} := by
        ext i'
        exact hminj.eq_iff
      rw [this, biInter_singleton]
    rw [hslice, hH, Measure.infinitePi_pi, Finset.prod_image hminj.injOn]
    · have e : (∫⁻ h, G.indicator F (attachDisk γ (q, h)) ∂H) = ∏ i, diskAt γ 2 (l i) (A i) := by
        have : (fun h => G.indicator F (attachDisk γ (q, h))) = fun _ => ∏ i, diskAt γ 2 (l i) (A i) := by
          funext h
          rw [indicator_of_mem ((hGq q h).2 hqG), hFq]
        rw [this, lintegral_const, measure_univ, mul_one]
      rw [← hH, e]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hinter, diskAt_eq_resize, Measure.map_apply (hres i) (hA i)]
    · intro k hk
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hk
      rw [hinter]
      exact hres i (hA i)
  · have hslice : Prod.mk q ⁻¹' (attachDisk γ ⁻¹' S) = ∅ :=
      eq_empty_of_forall_notMem fun h hh => hqG ((hGq q h).1 hh.1)
    have e : (fun h => G.indicator F (attachDisk γ (q, h))) = fun _ => 0 := by
      funext h
      exact indicator_of_notMem (fun hh => hqG ((hGq q h).1 hh)) _
    rw [hslice, measure_empty, e, lintegral_zero]

/-- **27.L1, the marks**: the statement of `MoT.For.l1_hasMarks`, from the fact `MoT.For.isProb_diskSeed`. -/
theorem l1_hasMarks_of (hseed : ∀ {γ : ℝ}, γ ∈ Ioo (0 : ℝ) 2 → IsProbabilityMeasure (diskSeed γ))
    {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) :
    ∃ (K : Kernel ℝ HField) (_ : IsMarkovKernel K) (D : ℝ≥0 → RawForest → HField),
      (∀ l : ℝ, 0 < l → K l = diskAt γ 2 l) ∧
      MoT.Sec27.HasMarks K (fun t r => rawPath (4 / γ ^ 2) r t) D (rawForest γ) ∧
      ∀ᵐ r ∂rawForest γ, ∀ v ∈ Lev.jumps (rawPath (4 / γ ^ 2) r), ∀ s : Side,
        (toForest γ s r).disk v = RDisk.mk γ (D v r) := by
  have : IsProbabilityMeasure (diskSeed γ) := hseed ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  refine ⟨diskKer γ, inferInstance, markField, fun l _ => rfl,
    ⟨measurable_markField, condIndep_marks hγ⟩, ?_⟩
  filter_upwards [ae_nice hγ] with r hr v hv s
  obtain ⟨n, j, hn, h1, -, he⟩ := hr.entry_eq hv
  have hD : markField v r = j.2.2 := by
    unfold markField
    rw [he]
    rfl
  have hex : v ∈ Lev.jumps (rawPath (4 / γ ^ 2) r) ∧ ∃ q : ℝ × ℝ × HField, (∃ n, r n = some q) ∧ q.1 = v :=
    ⟨hv, j, ⟨n, hn⟩, h1⟩
  show dite _ _ _ = _
  rw [dite_eq_left hex]
  obtain ⟨⟨m, hm⟩, hq⟩ := hex.2.choose_spec
  have hmn : m = n := hr.uniq v m n ⟨_, hm, hq⟩ ⟨j, hn, h1⟩
  rw [hmn, hn] at hm
  rw [hD, ← Option.some.inj hm]

end MoT.Pf.S27_L1
