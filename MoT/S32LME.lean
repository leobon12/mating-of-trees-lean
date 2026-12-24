import MoT.S32LMD

/-!
# 32.L6a, part E: the kernel of the marks of a record

`mk K (v, a, d, V)` is the law `K_{a+d} ⊗ ⨂_k K_{size k V}` on `𝓓 × (ℕ → 𝓓)`. The sizes are read from the code of `V`, so that this is a kernel.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32LM

open MoT.Lev MoT.Sk31 MoT.S32L6C

variable {𝓓 : Type*} [MeasurableSpace 𝓓]

/-- The cylinder over the last mark and the first `n` inner marks. -/
def cyl (n : ℕ) (t : Option ℕ → Set 𝓓) : Set (𝓓 × (ℕ → 𝓓)) := {z | z.1 ∈ t none ∧ ∀ k < n, z.2 k ∈ t (some k)}

/-- The cylinders. -/
def Cyl (𝓓 : Type*) [MeasurableSpace 𝓓] : Set (Set (𝓓 × (ℕ → 𝓓))) := {A | ∃ n t, (∀ o, MeasurableSet (t o)) ∧ A = cyl n t}

omit [MeasurableSpace 𝓓] in
theorem cyl_eq (n : ℕ) (t : Option ℕ → Set 𝓓) : cyl n t = t none ×ˢ Set.pi (Finset.range n) fun k => t (some k) := by
  ext z
  simp [cyl, mem_prod, Set.mem_pi]

theorem measurableSet_cyl {n : ℕ} {t : Option ℕ → Set 𝓓} (ht : ∀ o, MeasurableSet (t o)) : MeasurableSet (cyl n t) := by
  rw [cyl_eq]
  exact (ht none).prod (MeasurableSet.pi (Finset.countable_toSet _) fun k _ => ht (some k))

theorem univ_cyl : (univ : Set (𝓓 × (ℕ → 𝓓))) ∈ Cyl 𝓓 := ⟨0, fun _ => univ, fun _ => .univ, by ext z; simp [cyl]⟩

theorem isPiSystem_cyl : IsPiSystem (Cyl 𝓓) := by
  rintro _ ⟨n, s, hs, rfl⟩ _ ⟨l, t, ht, rfl⟩ -
  refine ⟨max n l, fun o => (if ∀ k, o = some k → k < n then s o else univ) ∩ (if ∀ k, o = some k → k < l then t o else univ), fun o => ?_, ?_⟩
  · refine .inter ?_ ?_ <;> split_ifs
    exacts [hs o, .univ, ht o, .univ]
  · ext z
    simp only [cyl, mem_inter_iff, mem_ofPred_eq, reduceCtorEq, IsEmpty.forall_iff, implies_true, ↓reduceIte, Option.some.injEq,
      forall_eq', lt_max_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨h1, h3⟩, fun k _ => ⟨?_, ?_⟩⟩ <;> split_ifs with h
      exacts [h2 k h, mem_univ _, h4 k h, mem_univ _]
    · rintro ⟨⟨h1, h3⟩, h⟩
      refine ⟨⟨h1, fun k hk => ?_⟩, h3, fun k hk => ?_⟩
      · have := (h k (.inl hk)).1
        rwa [ite_eq_left hk] at this
      · have := (h k (.inr hk)).2
        rwa [ite_eq_left hk] at this

theorem generateFrom_cyl : (inferInstance : MeasurableSpace (𝓓 × (ℕ → 𝓓))) = .generateFrom (Cyl 𝓓) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · refine sup_le ?_ ?_
    · rintro _ ⟨A, hA, rfl⟩
      refine .basic _ ⟨0, fun _ => A, fun _ => hA, ?_⟩
      ext z; simp [cyl]
    · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun k => ?_
      rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      refine .basic _ ⟨k + 1, fun o => if o = some k then A else univ, fun o => ?_, ?_⟩
      · dsimp only; split_ifs
        exacts [hA, .univ]
      · ext z
        simp only [cyl, mem_preimage, mem_ofPred_eq, reduceCtorEq, ↓reduceIte, mem_univ, true_and, Option.some.injEq]
        constructor
        · intro h l _
          split_ifs with e
          exacts [e ▸ h, mem_univ _]
        · intro h
          have := h k (Nat.lt_succ_self k)
          rwa [ite_eq_left rfl] at this
  · rintro _ ⟨n, t, ht, rfl⟩
    exact measurableSet_cyl ht

variable (K : Kernel ℝ 𝓓) [IsMarkovKernel K]

/-- The size of the jump of the slot `o` of a record: `a + d` for the last jump, the `k`-th size of `V` inside. -/
def slotSize (s : ℝ≥0 × ℝ × ℝ × (ℝ≥0 → ℝ)) : Option ℕ → ℝ
  | none => s.2.1 + s.2.2.1
  | some k => size k (code s.2.2.2)

theorem measurable_slotSize (o : Option ℕ) : Measurable fun s => slotSize s o := by
  cases o with
  | none => exact (by fun_prop : Measurable fun s : ℝ≥0 × ℝ × ℝ × (ℝ≥0 → ℝ) => s.2.1 + s.2.2.1)
  | some k => exact (measurable_size k).comp (measurable_code.comp (by fun_prop))

/-- The law of the marks of a record. -/
def mkLaw (s : ℝ≥0 × ℝ × ℝ × (ℝ≥0 → ℝ)) : Measure (𝓓 × (ℕ → 𝓓)) :=
  (K (slotSize s none)).prod (Measure.infinitePi fun k => K (slotSize s (some k)))

instance (s : ℝ≥0 × ℝ × ℝ × (ℝ≥0 → ℝ)) : IsProbabilityMeasure (mkLaw K s) := by unfold mkLaw; infer_instance

theorem mkLaw_cyl (s : ℝ≥0 × ℝ × ℝ × (ℝ≥0 → ℝ)) (n : ℕ) {t : Option ℕ → Set 𝓓} (ht : ∀ o, MeasurableSet (t o)) :
    mkLaw K s (cyl n t) = ∏ o : Option (Fin n), K (slotSize s (o.map Fin.val)) (t (o.map Fin.val)) := by
  rw [cyl_eq, mkLaw, Measure.prod_prod, Measure.infinitePi_pi _ fun k _ => ht (some k), Fintype.prod_option,
    ← Fin.prod_univ_eq_prod_range (fun k => K (slotSize s (some k)) (t (some k)))]
  rfl

/-- The law of the marks as a kernel. -/
def mk : Kernel (ℝ≥0 × ℝ × ℝ × (ℝ≥0 → ℝ)) (𝓓 × (ℕ → 𝓓)) where
  toFun := mkLaw K
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_cyl isPiSystem_cyl ?_
    rintro _ ⟨n, t, ht, rfl⟩
    simp only [mkLaw_cyl K _ n ht]
    exact Finset.measurable_fun_prod _ fun o _ => (K.measurable_coe (ht _)).comp (measurable_slotSize _)

theorem mk_apply (s : ℝ≥0 × ℝ × ℝ × (ℝ≥0 → ℝ)) : mk K s = mkLaw K s := rfl

instance : IsMarkovKernel (mk K) := ⟨fun s => by rw [mk_apply]; infer_instance⟩

/-! ## The intensity -/

theorem untilZero_cadlag {x : ℝ≥0 → ℝ} (hx : IsCadlag x) : IsCadlag (untilZero x) where
  isRightContinuous s := by
    show Tendsto _ (𝓝[>] s) (𝓝 _)
    by_cases hs : s < sInf {t | x t ≤ 0}
    · rw [show untilZero x s = x s from ite_eq_left hs]
      refine (hx.1 s).tendsto.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hs] with u hu using (ite_eq_left hu.2).symm
    · rw [show untilZero x s = 0 from ite_eq_right hs]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu using (ite_eq_right (not_lt.2 ((not_lt.1 hs).trans (le_of_lt hu)))).symm
  tendsto_nhdsLT s := by
    by_cases hs : s ≤ sInf {t | x t ≤ 0}
    · refine ⟨_, (hx.tendsto_nhdsLT_leftLim s).congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu using (ite_eq_left (lt_of_lt_of_le hu hs)).symm
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT (not_le.1 hs)] with u hu using (ite_eq_right (not_lt.2 hu.1.le)).symm

/-- `((v, a, d, V), (D)) ↦ (v, a, d, V, D)`. -/
def assoc (𝓓 : Type*) [MeasurableSpace 𝓓] : (ℝ≥0 × ℝ × ℝ × (ℝ≥0 → ℝ)) × (𝓓 × (ℕ → 𝓓)) ≃ᵐ ℝ≥0 × Rec 𝓓 where
  toFun z := (z.1.1, z.1.2.1, z.1.2.2.1, z.1.2.2.2, z.2.1, z.2.2)
  invFun z := ((z.1, z.2.1, z.2.2.1, z.2.2.2.1), z.2.2.2.2.1, z.2.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    show Measurable fun z : (ℝ≥0 × ℝ × ℝ × (ℝ≥0 → ℝ)) × (𝓓 × (ℕ → 𝓓)) => ((z.1.1, z.1.2.1, z.1.2.2.1, z.1.2.2.2, z.2.1, z.2.2) : ℝ≥0 × Rec 𝓓)
    fun_prop
  measurable_invFun := by
    show Measurable fun z : ℝ≥0 × Rec 𝓓 => (((z.1, z.2.1, z.2.2.1, z.2.2.2.1), z.2.2.2.2.1, z.2.2.2.2.2) :
      (ℝ≥0 × ℝ × ℝ × (ℝ≥0 → ℝ)) × (𝓓 × (ℕ → 𝓓)))
    fun_prop

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {p : ℝ} {Y : ℝ≥0 → Ω → ℝ}

/-- **The intensity with marks** is the intensity without marks, times the kernel of the marks. -/
theorem lintegral_assoc (hY : ∀ᵐ ω ∂P, IsCadlag (path Y ω)) {M : Measure (ℝ≥0 × ℝ × ℝ × (ℝ≥0 → ℝ))} [SigmaFinite M]
    (hM : ∀ f, Measurable f → ∫⁻ x, f x ∂M = plainInt p Y P f) {f : ℝ≥0 × Rec 𝓓 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(M ⊗ₘ mk K).map (assoc 𝓓) = ladderInt p K Y P f := by
  have hf' : Measurable fun z => f (assoc 𝓓 z) := hf.comp (assoc 𝓓).measurable
  rw [lintegral_map hf (assoc 𝓓).measurable, Measure.lintegral_compProd hf', hM _ hf'.lintegral_kernel_prod_right']
  refine lintegral_congr fun v => lintegral_congr fun a => lintegral_congr fun d => ?_
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hY] with ω hω
  have hV : IsCadlag (untilZero fun t => a - Y t ω) := untilZero_cadlag (x := fun t => a - Y t ω)
    (hω.continuous_comp (g := fun x : ℝ => a - x) (by fun_prop))
  dsimp only
  rw [mk_apply, mkLaw]
  refine (lintegral_prod _ (hf'.comp measurable_prodMk_left).aemeasurable).trans ?_
  simp only [size_eq hV]
  rfl

end MoT.S32LM
