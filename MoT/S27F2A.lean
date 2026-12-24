import MoT.POIAE

/-!
# 27.F2, part A: compensation for a general Poisson process

`N` is a Poisson process on `ℝ≥0 × S` with intensity `M`, and for every `t` the points after `t` are independent of `𝓕 t`. Then
`E ∫ F(t, ω, z) N(dt, dz) = E ∫ F(t, ω, z) M(dt, dz)` for every `F ≥ 0` which is predictable in `(t, ω)`.
The equality is checked on the rectangles `(i,∞) × A × C`, `A ∈ 𝓕 i`, and extended by the π-λ theorem.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S27F2

open MoT.Lev

variable {Ω S T : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T] {P : Measure Ω}

/-- The predictable σ-algebra is contained in the product σ-algebra. -/
lemma predictable_le (𝓕 : Filtration ℝ≥0 mΩ) : 𝓕.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) :=
  measurableSpace_le_predictable_of_measurableSet (fun _ hA => (measurableSet_singleton _).prod (𝓕.le _ _ hA))
    (fun _ _ hA => measurableSet_Ioi.prod (𝓕.le _ _ hA))

/-- A measurable family of finite measures is an s-finite kernel. -/
lemma isSFiniteKernel_of_finite (κ : Kernel Ω T) (h : ∀ ω, κ ω univ ≠ ⊤) : IsSFiniteKernel κ := by
  classical
  set s : ℕ → Set Ω := fun k => {ω | ⌊(κ ω univ).toNNReal⌋₊ = k} with hs
  have hsm : ∀ k, MeasurableSet (s k) := fun k =>
    (Nat.measurable_floor.comp (Kernel.measurable_coe κ .univ).ennreal_toNNReal) (measurableSet_singleton k)
  have h1 : κ = Kernel.sum fun k => Kernel.piecewise (hsm k) κ 0 := by
    refine Kernel.ext fun ω => ?_
    rw [Kernel.sum_apply]
    refine Measure.ext fun A hA => ?_
    rw [Measure.sum_apply _ hA, tsum_eq_single ⌊(κ ω univ).toNNReal⌋₊]
    · rw [Kernel.piecewise_apply, ite_eq_left (show ω ∈ s _ from rfl)]
    · intro k hk
      rw [Kernel.piecewise_apply, ite_eq_right (show ω ∉ s k from fun h => hk h.symm)]
      simp
  rw [h1]
  refine Kernel.isSFiniteKernel_sum (hκs := fun k => ?_)
  have : IsFiniteKernel (Kernel.piecewise (hsm k) κ 0) := by
    refine ⟨⟨((k + 1 : ℕ) : ℝ≥0∞), ENNReal.natCast_lt_top _, fun ω => ?_⟩⟩
    rw [Kernel.piecewise_apply]
    split_ifs with hω
    · rw [← ENNReal.coe_toNNReal (h ω)]
      have h2 := (Nat.lt_floor_add_one (κ ω univ).toNNReal).le
      rw [show ⌊(κ ω univ).toNNReal⌋₊ = k from hω] at h2
      exact_mod_cast h2
    · simp
  infer_instance

/-- The generating rectangles. -/
def gen (𝓕 : Filtration ℝ≥0 mΩ) : Set (Set (ℝ≥0 × Ω)) :=
  {s | ∃ A, MeasurableSet[𝓕 ⊥] A ∧ s = {⊥} ×ˢ A} ∪ {s | ∃ i A, MeasurableSet[𝓕 i] A ∧ s = Ioi i ×ˢ A}

lemma isPiSystem_gen (𝓕 : Filtration ℝ≥0 mΩ) : IsPiSystem (gen 𝓕) := by
  rintro _ (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩) _ (⟨B, hB, rfl⟩ | ⟨j, B, hB, rfl⟩) -
  · exact .inl ⟨A ∩ B, @MeasurableSet.inter _ (𝓕 ⊥) _ _ hA hB, by rw [prod_inter_prod, inter_self]⟩
  · refine .inl ⟨∅, @MeasurableSet.empty _ (𝓕 ⊥), ?_⟩
    ext ⟨t, ω⟩
    simp only [mem_inter_iff, mem_prod, mem_singleton_iff, mem_Ioi, mem_empty_iff_false, and_false, iff_false, not_and]
    rintro ⟨rfl, -⟩ h
    exact absurd h not_lt_bot
  · refine .inl ⟨∅, @MeasurableSet.empty _ (𝓕 ⊥), ?_⟩
    ext ⟨t, ω⟩
    simp only [mem_inter_iff, mem_prod, mem_singleton_iff, mem_Ioi, mem_empty_iff_false, and_false, iff_false, not_and]
    rintro ⟨h, -⟩ rfl
    exact absurd h not_lt_bot
  · refine .inr ⟨i ⊔ j, A ∩ B, @MeasurableSet.inter _ (𝓕 (i ⊔ j)) _ _ (𝓕.mono le_sup_left _ hA) (𝓕.mono le_sup_right _ hB), ?_⟩
    rw [prod_inter_prod, Ioi_inter_Ioi]

lemma spanning_gen (𝓕 : Filtration ℝ≥0 mΩ) : IsCountablySpanning (gen 𝓕) := by
  refine ⟨fun n => if n = 0 then {⊥} ×ˢ univ else Ioi 0 ×ˢ univ, fun n => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact .inl ⟨univ, @MeasurableSet.univ _ (𝓕 ⊥), rfl⟩
    · exact .inr ⟨0, univ, @MeasurableSet.univ _ (𝓕 0), rfl⟩
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    rcases eq_or_ne x.1 0 with h | h
    · exact ⟨0, by rw [ite_eq_left rfl]; exact ⟨h, mem_univ _⟩⟩
    · exact ⟨1, by rw [ite_eq_right one_ne_zero]; exact ⟨pos_iff_ne_zero.2 h, mem_univ _⟩⟩

variable [IsProbabilityMeasure P] {N : Ω → Measure (ℝ≥0 × S)} {M : Measure (ℝ≥0 × S)}

/-- One piece of finite intensity: from a generating π-system of sets of (time, chance) to all tests. -/
lemma comp_piece {Q : Type*} [mQ : MeasurableSpace Q] (hN : IsPoisson N M P) (hNm : AEMeasurable N P) {j : Ω × ℝ≥0 → Q}
    (hj : Measurable j) {𝒞 : Set (Set Q)} (h𝒞 : mQ = MeasurableSpace.generateFrom 𝒞) (hpi : IsPiSystem 𝒞)
    (hsp : IsCountablySpanning 𝒞) {B₀ : Set (ℝ≥0 × S)} (hB₀ : MeasurableSet B₀) (hM : M B₀ ≠ ⊤)
    (h : ∀ D ∈ 𝒞, ∀ C : Set S, MeasurableSet C → ∫⁻ ω, N ω ({q | j (ω, q.1) ∈ D ∧ q.2 ∈ C} ∩ B₀) ∂P =
      ∫⁻ ω, M ({q | j (ω, q.1) ∈ D ∧ q.2 ∈ C} ∩ B₀) ∂P)
    {F : Q × S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, ∫⁻ q in B₀, F (j (ω, q.1), q.2) ∂N ω ∂P = ∫⁻ ω, ∫⁻ q in B₀, F (j (ω, q.1), q.2) ∂M ∂P ∧
      AEMeasurable (fun ω => ∫⁻ q in B₀, F (j (ω, q.1), q.2) ∂N ω) P := by
  classical
  -- a kernel version of the restricted process
  set N' := hNm.mk N with hN'
  have hN'm : Measurable N' := hNm.measurable_mk
  have hNN' : ∀ᵐ ω ∂P, N ω = N' ω := hNm.ae_eq_mk
  set G : Set Ω := {ω | N' ω B₀ ≠ ⊤} with hG
  have hGm : MeasurableSet G := ((Measure.measurable_coe hB₀).comp hN'm) (measurableSet_singleton ⊤).compl
  have hmean : ∫⁻ ω, N ω B₀ ∂P = M B₀ := MoT.POIA.mean_set hN hB₀ hM
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    have h1 : AEMeasurable (fun ω => N ω B₀) P := (Measure.measurable_coe hB₀).comp_aemeasurable hNm
    have h2 := ae_lt_top' h1 (by rw [hmean]; exact hM)
    filter_upwards [h2, hNN'] with ω h3 h4
    show N' ω B₀ ≠ ⊤
    rw [← h4]; exact h3.ne
  set κ : Kernel Ω (ℝ≥0 × S) := Kernel.piecewise hGm ⟨fun ω => (N' ω).restrict B₀, (MoT.POIA.measurable_restr hB₀).comp hN'm⟩ 0
    with hκ
  have hκae : ∀ᵐ ω ∂P, κ ω = (N ω).restrict B₀ := by
    filter_upwards [hNN', hGae] with ω h1 h2
    rw [hκ, Kernel.piecewise_apply, ite_eq_left h2, h1]
    rfl
  have : IsSFiniteKernel κ := isSFiniteKernel_of_finite κ fun ω => by
    rw [hκ, Kernel.piecewise_apply]
    split_ifs with h
    · show (N' ω).restrict B₀ univ ≠ ⊤
      rw [Measure.restrict_apply_univ]; exact h
    · simp
  have : IsFiniteMeasure (M.restrict B₀) := ⟨by rw [Measure.restrict_apply_univ]; exact hM.lt_top⟩
  -- the two measures
  set ι : Ω × (ℝ≥0 × S) → Q × S := fun x => (j (x.1, x.2.1), x.2.2) with hι
  have hιm : Measurable ι := (hj.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd
  have hL : ∀ E, MeasurableSet E → (P ⊗ₘ κ) (ι ⁻¹' E) = ∫⁻ ω, N ω ({q | (j (ω, q.1), q.2) ∈ E} ∩ B₀) ∂P := by
    intro E hE
    rw [Measure.compProd_apply (hιm hE)]
    refine lintegral_congr_ae (hκae.mono fun ω h => ?_)
    dsimp only
    rw [h, Measure.restrict_apply (measurable_prodMk_left (hιm hE))]
    rfl
  have hR : ∀ E, MeasurableSet E → (P.prod (M.restrict B₀)) (ι ⁻¹' E) = ∫⁻ ω, M ({q | (j (ω, q.1), q.2) ∈ E} ∩ B₀) ∂P := by
    intro E hE
    rw [Measure.prod_apply (hιm hE)]
    refine lintegral_congr fun ω => ?_
    rw [Measure.restrict_apply (measurable_prodMk_left (hιm hE))]
    rfl
  have huniv : (P ⊗ₘ κ) univ = M B₀ := by
    have := hL univ .univ
    simpa only [preimage_univ, mem_univ, ofPred_true, univ_inter, hmean] using this
  have hf1 : IsFiniteMeasure ((P ⊗ₘ κ).map ι) := ⟨by
    rw [Measure.map_apply hιm .univ, preimage_univ, huniv]; exact hM.lt_top⟩
  have key : (P ⊗ₘ κ).map ι = (P.prod (M.restrict B₀)).map ι := by
    refine ext_of_generate_finite (image2 (· ×ˢ ·) 𝒞 {C : Set S | MeasurableSet C})
      (generateFrom_eq_prod h𝒞.symm MeasurableSpace.generateFrom_measurableSet hsp
        ⟨fun _ => univ, fun _ => .univ, iUnion_const _⟩).symm
      (hpi.prod MeasurableSpace.isPiSystem_measurableSet) ?_ ?_
    · rintro _ ⟨D, hD, C, hC, rfl⟩
      have hE : MeasurableSet (D ×ˢ C) := (h𝒞 ▸ MeasurableSpace.measurableSet_generateFrom hD : MeasurableSet D).prod hC
      rw [Measure.map_apply hιm hE, Measure.map_apply hιm hE, hL _ hE, hR _ hE]
      exact h D hD C hC
    · rw [Measure.map_apply hιm .univ, Measure.map_apply hιm .univ, preimage_univ, huniv, ← univ_prod_univ, Measure.prod_prod,
        measure_univ, one_mul, Measure.restrict_apply_univ]
  have hFι : Measurable fun x => F (ι x) := hF.comp hιm
  have hLHS : ∀ᵐ ω ∂P, ∫⁻ q, F (ι (ω, q)) ∂κ ω = ∫⁻ q in B₀, F (j (ω, q.1), q.2) ∂N ω := hκae.mono fun ω h => by rw [h]
  constructor
  · have h1 : ∫⁻ x, F x ∂(P ⊗ₘ κ).map ι = ∫⁻ x, F x ∂(P.prod (M.restrict B₀)).map ι := by rw [key]
    rw [lintegral_map hF hιm, lintegral_map hF hιm, Measure.lintegral_compProd hFι, lintegral_prod _ hFι.aemeasurable,
      lintegral_congr_ae hLHS] at h1
    exact h1
  · exact ⟨_, hFι.lintegral_kernel_prod_right', hLHS.mono fun ω h => h.symm⟩

variable {𝓕 : Filtration ℝ≥0 mΩ}

omit [IsProbabilityMeasure P] in
/-- The two sides agree on the generating rectangles. -/
lemma comp_gen (hN : IsPoisson N M P) (h0 : M ({0} ×ˢ univ) = 0)
    (hind : ∀ t A, MeasurableSet[𝓕 t] A → ∀ B, MeasurableSet B → B ⊆ Ioi t ×ˢ univ → M B ≠ ⊤ →
      ∫⁻ ω in A, N ω B ∂P = P A * M B)
    {B₀ : Set (ℝ≥0 × S)} (hB₀ : MeasurableSet B₀) (hM : M B₀ ≠ ⊤) (D : Set (ℝ≥0 × Ω)) (hD : D ∈ gen 𝓕) (C : Set S)
    (hC : MeasurableSet C) : ∫⁻ ω, N ω ({q | (q.1, ω) ∈ D ∧ q.2 ∈ C} ∩ B₀) ∂P =
      ∫⁻ ω, M ({q | (q.1, ω) ∈ D ∧ q.2 ∈ C} ∩ B₀) ∂P := by
  classical
  have key : ∀ (I : Set ℝ≥0) (A : Set Ω) (ν : Ω → Measure (ℝ≥0 × S)), MeasurableSet A →
      ∫⁻ ω, ν ω ({q | (q.1, ω) ∈ I ×ˢ A ∧ q.2 ∈ C} ∩ B₀) ∂P = ∫⁻ ω in A, ν ω ((I ×ˢ C) ∩ B₀) ∂P := by
    intro I A ν hA
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      congr 2
      ext q
      simp [hω]
    · rw [indicator_of_notMem hω, show {q : ℝ≥0 × S | (q.1, ω) ∈ I ×ˢ A ∧ q.2 ∈ C} = ∅ by ext q; simp [hω]]
      simp
  have hfin : ∀ B : Set (ℝ≥0 × S), M (B ∩ B₀) ≠ ⊤ := fun B => ne_top_of_le_ne_top hM (measure_mono inter_subset_right)
  rcases hD with ⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩
  · rw [key _ _ _ (𝓕.le _ _ hA), key _ _ _ (𝓕.le _ _ hA)]
    have hz : M ((({⊥} : Set ℝ≥0) ×ˢ C) ∩ B₀) = 0 :=
      measure_mono_null (inter_subset_left.trans (prod_mono le_rfl (subset_univ _))) h0
    rw [hz, lintegral_zero]
    refine nonpos_iff_eq_zero.1 ((setLIntegral_le_lintegral _ _).trans ?_)
    rw [MoT.POIA.mean_set hN (((measurableSet_singleton _).prod hC).inter hB₀) (hfin _), hz]
  · rw [key _ _ _ (𝓕.le _ _ hA), key _ _ _ (𝓕.le _ _ hA), hind i A hA _ ((measurableSet_Ioi.prod hC).inter hB₀)
      (inter_subset_left.trans (prod_mono le_rfl (subset_univ _))) (hfin _), setLIntegral_const, mul_comm]

/-- **Compensation** for a Poisson process with independent future, and predictable tests, with the measurability. -/
theorem compensation_aux [SigmaFinite M] (hN : IsPoisson N M P) (hNm : AEMeasurable N P) (h0 : M ({0} ×ˢ univ) = 0)
    (hind : ∀ t A, MeasurableSet[𝓕 t] A → ∀ B, MeasurableSet B → B ⊆ Ioi t ×ˢ univ → M B ≠ ⊤ →
      ∫⁻ ω in A, N ω B ∂P = P A * M B)
    {F : (ℝ≥0 × Ω) × S → ℝ≥0∞} (hF : Measurable[MeasurableSpace.prod 𝓕.predictable (inferInstance : MeasurableSpace S)] F) :
    ∫⁻ ω, ∫⁻ q, F ((q.1, ω), q.2) ∂N ω ∂P = ∫⁻ ω, ∫⁻ q, F ((q.1, ω), q.2) ∂M ∂P ∧
      AEMeasurable (fun ω => ∫⁻ q, F ((q.1, ω), q.2) ∂N ω) P := by
  set D : ℕ → Set (ℝ≥0 × S) := disjointed (spanningSets M) with hD
  have hDm : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed (measurableSet_spanningSets _)
  have hDM : ∀ n, M (D n) ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top (measure_spanningSets_lt_top M n).ne (measure_mono (disjointed_subset _ _))
  have hs : ∀ (ν : Measure (ℝ≥0 × S)) (f : ℝ≥0 × S → ℝ≥0∞), ∫⁻ q, f q ∂ν = ∑' n, ∫⁻ q in D n, f q ∂ν := fun ν f => by
    conv_lhs => rw [← sum_restrict_disjointed_spanningSets ν M]
    exact lintegral_sum_measure _ _
  have hswap : Measurable fun x : Ω × ℝ≥0 => (x.2, x.1) := by fun_prop
  have hj : Measurable[_, 𝓕.predictable] fun x : Ω × ℝ≥0 => (x.2, x.1) := fun s hs' => hswap (predictable_le 𝓕 s hs')
  have hp := fun n => comp_piece (mQ := 𝓕.predictable) hN hNm hj rfl (isPiSystem_gen 𝓕) (spanning_gen 𝓕) (hDm n) (hDM n)
    (comp_gen hN h0 hind (hDm n) (hDM n)) hF
  have hF1 : Measurable F := fun s hs' => (sup_le_sup (MeasurableSpace.comap_mono (predictable_le 𝓕)) le_rfl) _ (hF hs')
  have hF2 : Measurable fun x : Ω × (ℝ≥0 × S) => F ((x.2.1, x.1), x.2.2) := hF1.comp (by fun_prop)
  refine ⟨?_, (AEMeasurable.tsum fun n => (hp n).2).congr (.of_forall fun ω => (hs (N ω) fun q => F ((q.1, ω), q.2)).symm)⟩
  rw [lintegral_congr fun ω => hs (N ω) fun q => F ((q.1, ω), q.2), lintegral_congr (μ := P) fun ω => hs M fun q => F ((q.1, ω), q.2)]
  rw [lintegral_tsum fun n => (hp n).2, lintegral_tsum fun n => ?_]
  · exact tsum_congr fun n => (hp n).1
  · exact hF2.lintegral_prod_right'.aemeasurable

/-- **Compensation** for a Poisson process with independent future, and predictable tests. -/
theorem compensation [SigmaFinite M] (hN : IsPoisson N M P) (hNm : AEMeasurable N P) (h0 : M ({0} ×ˢ univ) = 0)
    (hind : ∀ t A, MeasurableSet[𝓕 t] A → ∀ B, MeasurableSet B → B ⊆ Ioi t ×ˢ univ → M B ≠ ⊤ →
      ∫⁻ ω in A, N ω B ∂P = P A * M B)
    {F : (ℝ≥0 × Ω) × S → ℝ≥0∞} (hF : Measurable[MeasurableSpace.prod 𝓕.predictable (inferInstance : MeasurableSpace S)] F) :
    ∫⁻ ω, ∫⁻ q, F ((q.1, ω), q.2) ∂N ω ∂P = ∫⁻ ω, ∫⁻ q, F ((q.1, ω), q.2) ∂M ∂P :=
  (compensation_aux hN hNm h0 hind hF).1

end MoT.S27F2
