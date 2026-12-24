import MoT.Sk24Def

/-!
# 24.N5b, part A: tools

* `tv_pieces`, `aem_pieces`: if on each of finitely many disjoint parts, each a condition on some data `E c`, the data `D` are a measurable function of
  `E c`, then `D` is measurable and the total variation error of `D` is at most the sum of the errors of the `E c`.
* `sub_window`: the path on a smaller window is a measurable function of the path on the larger one, for a path which is continuous.
* `recPot_ae`: what holds for almost every `ω` holds almost everywhere for `recPot` (the proof is that of `Sk24JoinA`, a join file which is not imported).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S24N5B

open MoT.Lev MoT.Sk24
open QuantumZipper.TV (tvDist le_tvDist le_tvDist')

/-! ## Total variation on finitely many parts -/

section Pieces

variable {Ω Ω' α β J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β] [Fintype J]
  {μ : Measure Ω} {ν : Measure Ω'} {D : Ω → β} {E : J → Ω → α} {q : Ω → J} {D' : Ω' → β} {E' : J → Ω' → α} {q' : Ω' → J}
  {S : J → Set α} {F : J → α → β}

/-- The parts are `{q = c} = {E c ∈ S c}`, and on such a part `D = F c (E c)`. -/
def Pieces (μ : Measure Ω) (D : Ω → β) (E : J → Ω → α) (q : Ω → J) (S : J → Set α) (F : J → α → β) : Prop :=
  ∀ᵐ ω ∂μ, ∀ c, (E c ω ∈ S c ↔ q ω = c) ∧ (q ω = c → D ω = F c (E c ω))

theorem aem_pieces (h : Pieces μ D E q S F) (hE : ∀ c, AEMeasurable (E c) μ) (hS : ∀ c, MeasurableSet (S c)) (hF : ∀ c, Measurable (F c)) :
    AEMeasurable D μ := by
  have hu : μ.restrict (⋃ c, E c ⁻¹' S c) = μ := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [h] with ω hω
    exact mem_iUnion.2 ⟨q ω, (hω (q ω)).1.2 rfl⟩
  rw [← hu, aemeasurable_iUnion_iff]
  intro c
  refine ((hF c).comp_aemeasurable (hE c).restrict).congr ?_
  refine (ae_restrict_iff'₀ ((hE c).nullMeasurableSet_preimage (hS c))).2 ?_
  filter_upwards [h] with ω hω hc
  exact ((hω c).2 ((hω c).1.1 hc)).symm

theorem map_pieces (h : Pieces μ D E q S F) (hE : ∀ c, AEMeasurable (E c) μ) (hS : ∀ c, MeasurableSet (S c)) (hF : ∀ c, Measurable (F c))
    {A : Set β} (hA : MeasurableSet A) : μ.map D A = ∑ c, μ.map (E c) (S c ∩ F c ⁻¹' A) := by
  have hm : ∀ c, MeasurableSet (S c ∩ F c ⁻¹' A) := fun c => (hS c).inter (hF c hA)
  rw [Measure.map_apply_of_aemeasurable (aem_pieces h hE hS hF) hA]
  have e : (D ⁻¹' A : Set Ω) =ᵐ[μ] ⋃ c, E c ⁻¹' (S c ∩ F c ⁻¹' A) := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [h] with ω hω
    simp only [mem_iUnion, mem_preimage, mem_inter_iff]
    constructor
    · intro hD; exact ⟨q ω, (hω _).1.2 rfl, (hω _).2 rfl ▸ hD⟩
    · rintro ⟨c, h1, h2⟩; rw [(hω c).2 ((hω c).1.1 h1)]; exact h2
  rw [measure_congr e, measure_iUnion₀ ?_ fun c => (hE c).nullMeasurableSet_preimage (hm c), tsum_fintype]
  · exact Finset.sum_congr rfl fun c _ => (Measure.map_apply_of_aemeasurable (hE c) (hm c)).symm
  · intro c d hcd
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h] with ω hω h'
    exact hcd (((hω c).1.1 h'.1.1).symm.trans ((hω d).1.1 h'.2.1))

/-- The total variation error of `D` is at most the sum of the errors of the `E c`. -/
theorem tv_pieces (h : Pieces μ D E q S F) (h' : Pieces ν D' E' q' S F) (hE : ∀ c, AEMeasurable (E c) μ) (hE' : ∀ c, AEMeasurable (E' c) ν)
    (hS : ∀ c, MeasurableSet (S c)) (hF : ∀ c, Measurable (F c)) :
    tvDist (μ.map D) (ν.map D') ≤ ∑ c, tvDist (μ.map (E c)) (ν.map (E' c)) := by
  refine iSup_le fun A => iSup_le fun hA => ?_
  have hm : ∀ c, MeasurableSet (S c ∩ F c ⁻¹' A) := fun c => (hS c).inter (hF c hA)
  rw [map_pieces h hE hS hF hA, map_pieces h' hE' hS hF hA]
  refine sup_le ?_ ?_ <;> rw [tsub_le_iff_left, ← Finset.sum_add_distrib] <;> refine Finset.sum_le_sum fun c _ => tsub_le_iff_left.1 ?_
  · exact le_tvDist (hm c)
  · exact le_tvDist' (hm c)

end Pieces

/-! ## Windows -/

theorem window_apply {e : ℝ≥0 → ℂ} (he : Continuous e) (s t u : ℝ≥0) : window e s t u = e (s + min u t) := by
  have h : Continuous fun u => e (s + min u t) := he.comp (by fun_prop)
  simp only [window, toC, h, dite_true, ContinuousMap.coe_mk]

/-- The path on `[a,b] ⊆ [u,v]` is seen from the path on `[u,v]`. -/
theorem sub_window {e : ℝ≥0 → ℂ} (he : Continuous e) {u v a b : ℝ≥0} (hu : u ≤ a) (hab : a ≤ b) (hv : b ≤ v) :
    window e a (b - a) = window (window e u (v - u)) (a - u) (b - a) := by
  ext t
  rw [window_apply he, window_apply (window e u (v - u)).continuous, window_apply he]
  have h : a - u + min t (b - a) ≤ v - u := by
    calc a - u + min t (b - a) ≤ a - u + (b - a) := by gcongr; exact min_le_right _ _
      _ = b - u := by rw [add_comm]; exact tsub_add_tsub_cancel hab hu
      _ ≤ v - u := tsub_le_tsub_right hv u
  rw [min_eq_left h, ← add_assoc, add_tsub_cancel_of_le hu]

theorem measurable_window (s t : ℝ≥0) : Measurable fun w : C(ℝ≥0, ℂ) => window w s t := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  simp only [window_apply (ContinuousMap.continuous _)]
  exact ContinuousMap.measurable_eval _

/-! ## Null sets of the record potential -/

section Pot

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {𝓕 : Filtration ℝ≥0 mΩ}
  {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E} {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

theorem invR_lt {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} (h : IsClock F ℓ) (s q : ℝ≥0) : invR ℓ s < q ↔ s < ℓ q := by
  constructor
  · intro h1
    obtain ⟨t, ht, h2⟩ := exists_lt_of_csInf_lt (h.top.eventually_gt_atTop s).exists h1
    exact lt_of_lt_of_le ht (h.mono h2.le)
  · intro h1
    have h2 : {t | s < ℓ t} ∈ 𝓝 q := (isOpen_lt continuous_const h.cont).mem_nhds h1
    have hq : 0 < q := pos_iff_ne_zero.2 fun e => by rw [e, h.zero] at h1; exact not_lt_zero h1
    obtain ⟨l, hl, h3⟩ := exists_Ioc_subset_of_mem_nhds h2 ⟨0, hq⟩
    obtain ⟨m, h4, h5⟩ := exists_between hl
    exact (csInf_le (OrderBot.bddBelow _) (h3 ⟨h4, h5.le⟩)).trans_lt h5

theorem sFinite_leb : SFinite leb := by unfold leb; infer_instance

/-- `(ω, v) ↦ (ω, T_v)` is measurable up to null sets. -/
theorem aem_pair [IsProbabilityMeasure P] (hℓ : IsLocalTime 𝓕 F X β ℓ P) :
    AEMeasurable (fun q : Ω × ℝ≥0 => (q.1, invR (path ℓ q.1) q.2)) (P.prod leb) := by
  have := sFinite_leb
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hℓ.clock)
  have hclk : ∀ ω ∉ N, IsClock (F ω) (path ℓ ω) := fun ω h => not_not.1 fun h' => h (hN h')
  classical
  let T : Ω × ℝ≥0 → ℝ≥0 := fun q => if q.1 ∈ N then 0 else invR (path ℓ q.1) q.2
  have hT : Measurable T := measurable_of_Iio fun s => by
    have hN' : MeasurableSet {q : Ω × ℝ≥0 | q.1 ∈ N} := measurable_fst hNm
    have hs : MeasurableSet {q : Ω × ℝ≥0 | q.2 < ℓ s q.1} :=
      measurableSet_lt measurable_snd (((hℓ.adapted s).mono (𝓕.le s) le_rfl).comp measurable_fst)
    rcases eq_or_ne s 0 with rfl | h0
    · convert MeasurableSet.empty; ext q; simp
    · have e : T ⁻¹' Iio s = {q | q.1 ∈ N} ∪ ({q | q.1 ∈ N}ᶜ ∩ {q | q.2 < ℓ s q.1}) := by
        ext q
        by_cases h : q.1 ∈ N
        · simp [T, h, pos_iff_ne_zero.2 h0]
        · simp only [T, h, ite_false, mem_preimage, mem_Iio, mem_union, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_false_eq_true, true_and, false_or]
          exact invR_lt (hclk _ h) q.2 s
      rw [e]; exact hN'.union (hN'.compl.inter hs)
  refine ⟨fun q => (q.1, T q), measurable_fst.prodMk hT, ?_⟩
  have h : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with q hq
  simp [T, hq]

/-- What holds for almost every `ω` holds almost everywhere for `recPot`. -/
theorem recPot_ae [IsProbabilityMeasure P] (hℓ : IsLocalTime 𝓕 F X β ℓ P) {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ q ∂recPot P ℓ, p q.1 := by
  have := sFinite_leb
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 : ∀ᵐ q ∂recPot P ℓ, q.1 ∉ N := by
    refine (ae_map_iff (p := fun q : Ω × ℝ≥0 => q.1 ∉ N) (aem_pair hℓ) (measurable_fst hNm).compl).2 ?_
    exact Measure.quasiMeasurePreserving_fst.ae (measure_eq_zero_iff_ae_notMem.1 hN0)
  exact h1.mono fun q hq => not_not.1 fun h' => hq (hN h')

end Pot

end MoT.S24N5B
