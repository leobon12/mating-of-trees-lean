import MoT.Sk27Def

/-!
# 27.U3, part A: two general facts

* `factor`: let `A = G(C)` and `C = D(A,B)`, and let the law of `B` given `C` depend on `A` only. Then `C`, read in a standard Borel space, is a
  function of `A`. (`B` and `C` are independent given `A`, so the conditional probability of `C ∈ T` given `A` is its indicator.)
* `resc`: a forested line read in another clock, `v ↦ c v`. It is Borel, and it carries `halfPair` with one constant to `halfPair` with another.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UD

/-! ## The factorization -/

section Factor

variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Ω} [IsFiniteMeasure P]
  {A : Ω → X} {B : Ω → Y} {C : Ω → Z} {G : Z → X}

omit [IsFiniteMeasure P] in
theorem setLIntegral_read (hC : AEMeasurable C P) (hG : Measurable G) (hAG : ∀ᵐ x ∂P, A x = G (C x)) {k : X → ℝ≥0∞} (hk : Measurable k) {S : Set Z}
    (hS : MeasurableSet S) : ∫⁻ x in C ⁻¹' S, k (A x) ∂P = ∫⁻ z in S, k (G z) ∂P.map C := by
  have h : AEMeasurable (fun z => k (G z)) ((P.restrict (C ⁻¹' S)).map C) := (hk.comp hG).aemeasurable
  rw [Measure.restrict_map_of_aemeasurable hC hS, lintegral_map' h hC.restrict]
  exact lintegral_congr_ae (ae_restrict_of_ae (hAG.mono fun x hx => by simp only [hx]))

/-- The hypothesis on `B` holds for all events of `(A,B)`. -/
theorem kernel_pair (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P) (hG : Measurable G) (hAG : ∀ᵐ x ∂P, A x = G (C x))
    (hk : ∀ f : Y → ℝ≥0∞, Measurable f → ∃ k : X → ℝ≥0∞, Measurable k ∧
      ∀ S, MeasurableSet S → ∫⁻ x in C ⁻¹' S, f (B x) ∂P = ∫⁻ x in C ⁻¹' S, k (A x) ∂P)
    (W : Set (X × Y)) (hW : MeasurableSet W) : ∃ k : X → ℝ≥0∞, Measurable k ∧
      ∀ S, MeasurableSet S → (P.map fun x => ((A x, B x), C x)) (W ×ˢ S) = ∫⁻ z in S, k (G z) ∂P.map C := by
  have hm : AEMeasurable (fun x => ((A x, B x), C x)) P := (hA.prodMk hB).prodMk hC
  set M := P.map fun x => ((A x, B x), C x) with hM
  have hfst : ∀ S, MeasurableSet S → M (univ ×ˢ S) = P.map C S := fun S hS => by
    rw [hM, Measure.map_apply_of_aemeasurable hm (MeasurableSet.univ.prod hS), Measure.map_apply_of_aemeasurable hC hS]
    congr 1; ext x; simp
  induction W, hW using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => exact ⟨0, measurable_zero, fun S _ => by simp⟩
  | basic W hW =>
    obtain ⟨U, hU, V, hV, rfl⟩ := hW
    obtain ⟨k, hkm, hk⟩ := hk (V.indicator 1) (measurable_one.indicator hV)
    refine ⟨U.indicator k, hkm.indicator hU, fun S hS => ?_⟩
    have hT : MeasurableSet (G ⁻¹' U ∩ S) := (hG hU).inter hS
    have e1 : (fun z => U.indicator k (G z)) = (G ⁻¹' U).indicator fun z => k (G z) := rfl
    have e2 : (fun x => V.indicator (1 : Y → ℝ≥0∞) (B x)) = (B ⁻¹' V).indicator 1 := rfl
    rw [e1, setLIntegral_indicator (hG hU), ← setLIntegral_read hC hG hAG hkm hT, ← hk _ hT, e2,
      lintegral_indicator_one₀ (hB.restrict.nullMeasurableSet_preimage hV),
      Measure.restrict_apply₀ (hB.restrict.nullMeasurableSet_preimage hV), hM, Measure.map_apply_of_aemeasurable hm ((hU.prod hV).prod hS)]
    refine measure_congr (hAG.mono fun x hx => propext ?_)
    show ((A x ∈ U ∧ B x ∈ V) ∧ C x ∈ S) ↔ B x ∈ V ∧ G (C x) ∈ U ∧ C x ∈ S
    rw [hx]; tauto
  | compl W hW ih =>
    obtain ⟨k, hkm, hk⟩ := ih
    have h1 : ∀ᵐ z ∂P.map C, k (G z) ≤ 1 := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (hkm.comp hG) fun S hS _ => ?_
      show ∫⁻ z in S, k (G z) ∂P.map C ≤ _
      rw [← hk S hS, setLIntegral_one, ← hfst S hS]
      exact measure_mono (prod_mono_left (subset_univ _))
    refine ⟨fun x => 1 - k x, measurable_const.sub hkm, fun S hS => ?_⟩
    have h2 : ∫⁻ z in S, k (G z) ∂P.map C ≠ ⊤ := by rw [← hk S hS]; exact measure_ne_top _ _
    have h3 : Measurable fun z => k (G z) := hkm.comp hG
    show _ = ∫⁻ z in S, (1 - k (G z)) ∂P.map C
    rw [lintegral_sub h3 h2 (ae_restrict_of_ae h1), setLIntegral_one, ← hk S hS, ← hfst S hS,
      ← measure_sdiff (prod_mono_left (subset_univ _)) (hW.prod hS).nullMeasurableSet (measure_ne_top _ _)]
    congr 1; ext ⟨a, b⟩
    show a ∉ W ∧ b ∈ S ↔ (True ∧ b ∈ S) ∧ ¬ (a ∈ W ∧ b ∈ S)
    tauto
  | iUnion f hd hf ih =>
    choose k hkm hk using ih
    refine ⟨fun x => ∑' i, k i x, Measurable.tsum hkm, fun S hS => ?_⟩
    have h3 : ∀ i, Measurable fun z => k i (G z) := fun i => (hkm i).comp hG
    show _ = ∫⁻ z in S, ∑' i, k i (G z) ∂P.map C
    rw [lintegral_tsum fun i => (h3 i).aemeasurable, iUnion_prod_const, measure_iUnion ?_ fun i => (hf i).prod hS]
    · exact tsum_congr fun i => hk i S hS
    · exact fun i j hij => Set.disjoint_prod.2 (.inl (hd hij))

/-- **The factorization.** -/
theorem factor {F : Type*} [MeasurableSpace F] [StandardBorelSpace F] [Nonempty F] {D : X × Y → Z} {J : Z → F}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P) (hG : Measurable G) (hAG : ∀ᵐ x ∂P, A x = G (C x))
    (hD : Measurable D) (hCD : ∀ᵐ x ∂P, C x = D (A x, B x)) (hJ : Measurable J)
    (hk : ∀ f : Y → ℝ≥0∞, Measurable f → ∃ k : X → ℝ≥0∞, Measurable k ∧
      ∀ S, MeasurableSet S → ∫⁻ x in C ⁻¹' S, f (B x) ∂P = ∫⁻ x in C ⁻¹' S, k (A x) ∂P) :
    ∃ R : X → F, Measurable R ∧ ∀ᵐ x ∂P, R (A x) = J (C x) := by
  have hm : AEMeasurable (fun x => ((A x, B x), C x)) P := (hA.prodMk hB).prodMk hC
  have he := measurableEmbedding_embeddingReal F
  -- one event of `C`
  have h1 : ∀ T : Set Z, MeasurableSet T → ∃ k : X → ℝ≥0∞, Measurable k ∧ ∀ᵐ x ∂P, k (A x) = 1 ↔ C x ∈ T := by
    intro T hT
    obtain ⟨k, hkm, h2⟩ := kernel_pair hA hB hC hG hAG hk _ (hD hT)
    refine ⟨k, hkm, ?_⟩
    have h3 : (fun z => k (G z)) =ᵐ[P.map C] T.indicator 1 := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hkm.comp hG) (measurable_one.indicator hT) fun S hS _ => ?_
      show ∫⁻ z in S, k (G z) ∂P.map C = _
      rw [← h2 S hS, lintegral_indicator_one hT, Measure.restrict_apply hT, Measure.map_apply_of_aemeasurable hm ((hD hT).prod hS),
        Measure.map_apply_of_aemeasurable hC (hT.inter hS)]
      refine measure_congr (hCD.mono fun x hx => propext ?_)
      show (D (A x, B x) ∈ T ∧ C x ∈ S) ↔ C x ∈ T ∧ C x ∈ S
      rw [← hx]
    filter_upwards [hAG, ae_of_ae_map hC h3] with x h4 h5
    rw [h4, h5]
    by_cases h : C x ∈ T <;> simp [h]
  have hT : ∀ q : ℚ, MeasurableSet {z | embeddingReal F (J z) ≤ q} := fun q => measurableSet_le (he.measurable.comp hJ) measurable_const
  choose k hkm h2 using fun q : ℚ => h1 _ (hT q)
  let ρ : X → EReal := fun a => ⨅ q : ℚ, if k q a = 1 then ((q : ℝ) : EReal) else ⊤
  have hρ : Measurable ρ := Measurable.iInf fun q => Measurable.ite (hkm q (measurableSet_singleton 1)) measurable_const measurable_const
  refine ⟨fun a => he.invFun (ρ a).toReal, he.measurable_invFun.comp hρ.ereal_toReal, ?_⟩
  filter_upwards [ae_all_iff.2 h2] with x hx
  have h3 : ρ (A x) = ((embeddingReal F (J (C x)) : ℝ) : EReal) := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_) (le_iInf fun q => ?_)
    · obtain ⟨q, h4, h5⟩ := EReal.exists_rat_btwn_of_lt hc
      refine (iInf_le _ q).trans ?_
      rw [ite_eq_left ((hx q).2 (EReal.coe_lt_coe_iff.1 h4).le)]
      exact h5.le
    · split_ifs with h
      · exact EReal.coe_le_coe_iff.2 ((hx q).1 h)
      · exact le_top
  show he.invFun (ρ (A x)).toReal = _
  rw [h3, EReal.toReal_coe, he.leftInverse_invFun]

end Factor

/-! ## Another clock -/

section Clock

variable {γ : ℝ} {s : Side}

/-- `v ↦ c v`. -/
def mulIso {c : ℝ≥0} (hc : 0 < c) : ℝ≥0 ≃o ℝ≥0 := OrderIso.mulLeft₀ c hc

theorem mulIso_apply {c : ℝ≥0} (hc : 0 < c) (v : ℝ≥0) : mulIso hc v = c * v := rfl

theorem map_left (e : ℝ≥0 ≃o ℝ≥0) (v : ℝ≥0) : map e (𝓝[<] v) = 𝓝[<] (e v) := by
  refine (e.toHomeomorph.isEmbedding.map_nhdsWithin_eq (Iio v) v).trans ?_
  exact congrArg (nhdsWithin (e v)) (e.image_Iio v)

theorem map_right (e : ℝ≥0 ≃o ℝ≥0) (v : ℝ≥0) : map e (𝓝[>] v) = 𝓝[>] (e v) := by
  refine (e.toHomeomorph.isEmbedding.map_nhdsWithin_eq (Ioi v) v).trans ?_
  exact congrArg (nhdsWithin (e v)) (e.image_Ioi v)

theorem leftLim_iso (x : ℝ≥0 → ℝ) (e : ℝ≥0 ≃o ℝ≥0) (v : ℝ≥0) : Function.leftLim (x ∘ e) v = Function.leftLim x (e v) := by
  have h1 : ∀ y, Tendsto (x ∘ e) (𝓝[<] v) (𝓝 y) ↔ Tendsto x (𝓝[<] (e v)) (𝓝 y) := fun y => by rw [← map_left, tendsto_map'_iff]
  have h2 : 𝓝[<] v = ⊥ ↔ 𝓝[<] (e v) = ⊥ := by rw [← map_left, Filter.map_eq_bot_iff]
  by_cases h3 : 𝓝[<] v = ⊥
  · rw [leftLim_eq_of_eq_bot _ h3, leftLim_eq_of_eq_bot _ (h2.1 h3)]; rfl
  by_cases h : ∃ y, Tendsto (x ∘ e) (𝓝[<] v) (𝓝 y)
  · obtain ⟨y, h4⟩ := h
    have : (𝓝[<] v).NeBot := ⟨h3⟩
    have : (𝓝[<] (e v)).NeBot := ⟨fun k => h3 (h2.2 k)⟩
    rw [leftLim_eq_of_tendsto h4, leftLim_eq_of_tendsto ((h1 y).1 h4)]
  · rw [leftLim_eq_of_not_tendsto _ h, leftLim_eq_of_not_tendsto _ (by simpa only [h1] using h)]; rfl

theorem jumps_iso (x : ℝ≥0 → ℝ) (e : ℝ≥0 ≃o ℝ≥0) : Lev.jumps (x ∘ e) = e ⁻¹' Lev.jumps x := by
  ext v
  show 0 < x (e v) - Function.leftLim (x ∘ e) v ↔ 0 < x (e v) - Function.leftLim x (e v)
  rw [leftLim_iso]

theorem cadlag_iso {x : ℝ≥0 → ℝ} (h : IsCadlag x) (e : ℝ≥0 ≃o ℝ≥0) : IsCadlag (x ∘ e) where
  isRightContinuous v := by
    have h1 : Tendsto x (𝓝[>] (e v)) (𝓝 (x (e v))) := h.isRightContinuous (e v)
    rw [← map_right] at h1
    exact tendsto_map'_iff.1 h1
  tendsto_nhdsLT v := by
    obtain ⟨l, hl⟩ := h.tendsto_nhdsLT (e v)
    rw [← map_left] at hl
    exact ⟨l, tendsto_map'_iff.1 hl⟩

theorem cadlag_iso_iff {x : ℝ≥0 → ℝ} (e : ℝ≥0 ≃o ℝ≥0) : IsCadlag (x ∘ e) ↔ IsCadlag x := by
  refine ⟨fun h => ?_, fun h => cadlag_iso h e⟩
  have h1 := cadlag_iso h e.symm
  have h2 : (x ∘ e) ∘ e.symm = x := by funext v; simp
  rwa [h2] at h1

theorem marks_iso {S : Type*} [MeasurableSpace S] (J : Set ℝ≥0) (d : ℝ≥0 → S) (e : ℝ≥0 ≃o ℝ≥0) :
    Lev.markMeasure (e ⁻¹' J) (d ∘ e) = (Lev.markMeasure J d).map (Prod.map e.symm id) := by
  have hm : Measurable (Prod.map e.symm id : ℝ≥0 × S → ℝ≥0 × S) := e.symm.continuous.measurable.prodMap measurable_id
  let E : (e ⁻¹' J) ≃ J := e.toEquiv.subtypeEquiv fun _ => Iff.rfl
  ext B hB
  rw [Measure.map_apply hm hB]
  unfold Lev.markMeasure
  rw [Measure.sum_apply _ hB, Measure.sum_apply _ (hm hB), ← E.tsum_eq]
  refine tsum_congr fun v => ?_
  rw [Measure.dirac_apply' _ hB, Measure.dirac_apply' _ (hm hB)]
  have : Prod.map e.symm id ((E v : ℝ≥0), d (E v)) = ((v : ℝ≥0), (d ∘ e) v) := Prod.ext (e.symm_apply_apply v) rfl
  simp only [indicator, mem_preimage, this]
  rfl

/-- The forested line `F` read in the clock `v ↦ e v`. -/
def resc (e : ℝ≥0 ≃o ℝ≥0) (F : For.Forest γ s) : For.Forest γ s where
  path := F.path ∘ e
  disk := F.disk ∘ e
  off v hv := F.off _ fun h => hv (by rw [jumps_iso]; exact h)

theorem measurable_resc (e : ℝ≥0 ≃o ℝ≥0) : Measurable (resc e : For.Forest γ s → For.Forest γ s) := by
  have h0 : Measurable fun F : For.Forest γ s => ((F.path, Lev.markMeasure (Lev.jumps F.path) F.disk), IsCadlag F.path) := comap_measurable _
  refine measurable_comap_iff.2 ?_
  have h1 : Measurable fun q : ((ℝ≥0 → ℝ) × Measure (ℝ≥0 × For.RDisk γ)) × Prop => ((q.1.1 ∘ e, q.1.2.map (Prod.map e.symm id)), q.2) :=
    ((measurable_pi_iff.2 fun v => (measurable_pi_apply (e v)).comp measurable_fst.fst).prodMk
      ((Measure.measurable_map _ (e.symm.continuous.measurable.prodMap measurable_id)).comp measurable_fst.snd)).prodMk measurable_snd
  refine (congrArg Measurable (funext fun F => ?_)).mp (h1.comp h0)
  refine Prod.ext (Prod.ext rfl ?_) (propext (cadlag_iso_iff e).symm)
  show (Lev.markMeasure (Lev.jumps F.path) F.disk).map (Prod.map e.symm id) = Lev.markMeasure (Lev.jumps (F.path ∘ e)) (F.disk ∘ e)
  rw [jumps_iso, marks_iso]

theorem forest_ext {F F' : For.Forest γ s} (h1 : F.path = F'.path) (h2 : F.disk = F'.disk) : F = F' := by
  cases F; cases F'; cases h1; cases h2; rfl

/-- The forests of the half in two clocks. -/
theorem halfForest_slow {κ κ' : ℝ≥0} (hκ : 0 < κ) (hκ' : 0 < κ') (h : PlaneField) (η : Contour) (ℓ : ℝ≥0 → ℝ≥0) :
    Sk27.halfForest γ h η (Sk27.slow κ' ℓ) s = resc (mulIso (div_pos hκ' hκ)) (Sk27.halfForest γ h η (Sk27.slow κ ℓ) s) := by
  have hc : ∀ v : ℝ≥0, κ' * v = κ * (κ' / κ * v) := fun v => by rw [← mul_assoc, mul_div_cancel₀ _ hκ.ne']
  have hR : ∀ v, Lev.invR (Sk27.slow κ' ℓ) v = Lev.invR (Sk27.slow κ ℓ) (κ' / κ * v) := fun v => by
    rw [Sk27.invR_slow hκ', Sk27.invR_slow hκ, hc]
  have hL : ∀ v, Lev.invL (Sk27.slow κ' ℓ) v = Lev.invL (Sk27.slow κ ℓ) (κ' / κ * v) := fun v => by
    rw [Sk27.invL_slow hκ', Sk27.invL_slow hκ, hc]
  have hp : Sec27G1.recPath (Sk27.sidePath (Sk26.futPath γ h η)) (Sk27.slow κ' ℓ) s =
      Sec27G1.recPath (Sk27.sidePath (Sk26.futPath γ h η)) (Sk27.slow κ ℓ) s ∘ mulIso (div_pos hκ' hκ) := funext fun v => by
    show Sk27.sidePath _ s _ = Sk27.sidePath _ s _
    rw [hR]; rfl
  refine forest_ext hp (funext fun v => ?_)
  show (if v ∈ Lev.jumps (Sec27G1.recPath _ (Sk27.slow κ' ℓ) s) then (Sk27.gapDisk γ h η (Sk27.slow κ' ℓ) v).disk γ else default) =
    if κ' / κ * v ∈ Lev.jumps (Sec27G1.recPath _ (Sk27.slow κ ℓ) s) then (Sk27.gapDisk γ h η (Sk27.slow κ ℓ) (κ' / κ * v)).disk γ else default
  have hg : Sk27.gapDisk γ h η (Sk27.slow κ' ℓ) v = Sk27.gapDisk γ h η (Sk27.slow κ ℓ) (κ' / κ * v) := by
    unfold Sk27.gapDisk; rw [hR, hL]
  rw [hg, hp, jumps_iso]
  rfl

theorem halfPair_slow {κ κ' : ℝ≥0} (hκ : 0 < κ) (hκ' : 0 < κ') (h : PlaneField) (η : Contour) (ℓ : ℝ≥0 → ℝ≥0) :
    Sk27.halfPair γ κ' h η ℓ = Prod.map (resc (mulIso (div_pos hκ' hκ))) (resc (mulIso (div_pos hκ' hκ))) (Sk27.halfPair γ κ h η ℓ) :=
  Prod.ext (halfForest_slow hκ hκ' h η ℓ) (halfForest_slow hκ hκ' h η ℓ)

end Clock

end MoT.S27UD
