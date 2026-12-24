import MoT.Sk24Def
import MoT.S32LMC
import MoT.S33M1B
import MoT.Pf.S02_C5

/-!
# 24.N6b2, part B: the record potential

* `good_time`: for almost every pair `(ω,T)` of the record potential, `T` is the only time with the local time `ℓ_T`; so `ℓ_T` is not the label of a bead.
* `aem_end`: the endpoint `Z_T` is measurable up to null sets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N6D

open MoT.Lev MoT.Sk24
open MoT.S32LM (le_invR invR_mem clock_const invL_le)
open MoT.S32L6C (clock_inv)

/-! ## The record potential -/

section Pot

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E} {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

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

omit [IsProbabilityMeasure P] in
/-- A measurable null set outside of which `ℓ` is a clock, and a measurable version of `(ω,v) ↦ (ω,T_v)`. -/
theorem version (hℓ : IsLocalTime 𝓕 F X β ℓ P) : ∃ (N : Set Ω) (T : Ω × ℝ≥0 → ℝ≥0), MeasurableSet N ∧ P N = 0 ∧ (∀ ω ∉ N, IsClock (F ω) (path ℓ ω)) ∧
    Measurable T ∧ ∀ q, q.1 ∉ N → T q = invR (path ℓ q.1) q.2 := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hℓ.clock)
  have hclk : ∀ ω ∉ N, IsClock (F ω) (path ℓ ω) := fun ω h => not_not.1 fun h' => h (hN h')
  let T : Ω × ℝ≥0 → ℝ≥0 := fun q => if q.1 ∈ N then 0 else invR (path ℓ q.1) q.2
  refine ⟨N, T, hNm, hN0, hclk, measurable_of_Iio fun s => ?_, fun q hq => by simp [T, hq]⟩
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

omit [IsProbabilityMeasure P] in
/-- What holds on a measurable set of pairs, for every good `ω` and almost every label, holds almost everywhere for `recPot`. -/
theorem recPot_of (hℓ : IsLocalTime 𝓕 F X β ℓ P) {G : Set (Ω × ℝ≥0)} (hG : MeasurableSet G)
    (h : ∀ᵐ ω ∂P, ∀ᵐ v ∂leb, (ω, invR (path ℓ ω) v) ∈ G) : ∀ᵐ q ∂recPot P ℓ, q ∈ G := by
  obtain ⟨N, T, hN, hN0, hc, hT, he⟩ := version hℓ
  have hn : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  have hm : Measurable fun q : Ω × ℝ≥0 => (q.1, T q) := measurable_fst.prodMk hT
  have hf : (fun q : Ω × ℝ≥0 => (q.1, invR (path ℓ q.1) q.2)) =ᵐ[P.prod leb] fun q => (q.1, T q) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hn] with q hq
    rw [he q hq]
  rw [recPot, Measure.map_congr hf]
  refine (ae_map_iff hm.aemeasurable hG).2 ((Measure.ae_prod_iff_ae_ae (hm hG)).2 ?_)
  filter_upwards [h, hn] with ω h1 h2
  filter_upwards [h1] with v h3
  show (ω, T (ω, v)) ∈ G
  rwa [he (ω, v) h2]

omit [IsProbabilityMeasure P] in
theorem recPot_fst (hℓ : IsLocalTime 𝓕 F X β ℓ P) {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ q ∂recPot P ℓ, p q.1 := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 := recPot_of hℓ (G := {q | q.1 ∉ N}) (measurable_fst hNm).compl
    ((measure_eq_zero_iff_ae_notMem.1 hN0).mono fun ω h => .of_forall fun _ => h)
  exact h1.mono fun q hq => not_not.1 fun h' => hq (hN h')

omit [IsProbabilityMeasure P] in
/-- `T` is the end of the interval of its label, and this label carries no gap. -/
theorem good_time (hℓ : IsLocalTime 𝓕 F X β ℓ P) :
    ∀ᵐ q ∂recPot P ℓ, invR (path ℓ q.1) (ℓ q.2 q.1) = q.2 ∧ ℓ q.2 q.1 ∉ gapLabels (path ℓ q.1) := by
  obtain ⟨N, -, hN, hN0, hc, -, -⟩ := version hℓ
  have hn : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  let l : ℝ≥0 → Ω → ℝ≥0 := fun t ω => if ω ∈ N then 0 else ℓ t ω
  have hl : Measurable (Function.uncurry l) := by
    refine measurable_uncurry_of_continuous_of_measurable (u := l) (fun ω => ?_) fun t => ?_
    · by_cases h : ω ∈ N
      · simpa [l, h] using continuous_const
      · have h1 : Continuous fun t => ℓ t ω := (hc ω h).cont
        simpa [l, h] using h1
    · exact Measurable.ite hN measurable_const ((hℓ.adapted t).mono (𝓕.le t) le_rfl)
  set d := TopologicalSpace.denseSeq ℝ≥0
  let G : Set (Ω × ℝ≥0) := {q | ∀ n, l (d n) q.1 = l q.2 q.1 → d n = q.2}
  have hG : MeasurableSet G := by
    have e : G = ⋂ n, ({q | l (d n) q.1 = l q.2 q.1}ᶜ ∪ {q | d n = q.2}) := by
      ext q; simp only [G, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
    rw [e]
    refine MeasurableSet.iInter fun n => .union (.compl ?_) (measurableSet_eq_fun measurable_const measurable_snd)
    exact measurableSet_eq_fun (hl.comp (measurable_const.prodMk measurable_fst)) (hl.comp measurable_swap)
  have hGae := recPot_of hℓ hG (by
    filter_upwards [hn] with ω hω
    have h1 := hc ω hω
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (S33M1.leb_countable (S32L5.countable_labels h1))] with v hv n hd
    simp only [l, hω, ite_false] at hd
    have h2 : path ℓ ω (d n) = v := hd.trans (clock_inv h1 v)
    have h3 : d n ≤ invR (path ℓ ω) v := h2 ▸ le_invR h1 (d n)
    have h4 : invL (path ℓ ω) v ≤ d n := invL_le _ _ h2.ge
    exact le_antisymm h3 ((not_lt.1 hv).trans h4))
  filter_upwards [hGae, recPot_fst hℓ hn] with q hq hω
  have h1 := hc _ hω
  have hq' : ∀ n, path ℓ q.1 (d n) = path ℓ q.1 q.2 → d n = q.2 := fun n hn => hq n (by
    have hn : ℓ (d n) q.1 = ℓ q.2 q.1 := hn
    simpa [l, hω] using hn)
  have h2 : q.2 ≤ invR (path ℓ q.1) (ℓ q.2 q.1) := le_invR h1 q.2
  have h3 : invL (path ℓ q.1) (ℓ q.2 q.1) ≤ q.2 := invL_le _ _ le_rfl
  have dn : ∀ a b : ℝ≥0, a < b → ∃ n, d n ∈ Ioo a b := fun a b hab =>
    (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hab)
  have h4 : invR (path ℓ q.1) (ℓ q.2 q.1) = q.2 := by
    refine le_antisymm (not_lt.1 fun h => ?_) h2
    obtain ⟨n, hn⟩ := dn _ _ h
    exact hn.1.ne' (hq' n (clock_const h1 (h3.trans hn.1.le) hn.2.le))
  refine ⟨h4, fun h => ?_⟩
  have h : invL (path ℓ q.1) (ℓ q.2 q.1) < invR (path ℓ q.1) (ℓ q.2 q.1) := h
  obtain ⟨n, hn⟩ := dn _ _ h
  exact (h4 ▸ hn.2).ne (hq' n (clock_const h1 hn.1.le hn.2.le))

variable {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}

omit [IsProbabilityMeasure P] in
/-- `(ω, T) ↦ Z_T(ω)` is measurable up to null sets. -/
theorem aem_end (hℓ : IsLocalTime 𝓕 F X β ℓ P) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) :
    AEMeasurable (fun q : Ω × ℝ≥0 => Z q.2 q.1) (recPot P ℓ) := by
  obtain ⟨W, -, hW, hWc, hae⟩ := Pf.S02_C5.exists_good_version hZ h𝓕
  have hm : Measurable (Function.uncurry fun (ω : Ω) (t : ℝ≥0) => W t ω) :=
    (measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ≥0) (ω : Ω) => W t ω) hWc
      fun t => (hW.adapted t).mono (𝓕.le t) le_rfl).comp measurable_swap
  refine ⟨_, hm, ?_⟩
  filter_upwards [recPot_fst hℓ hae] with q hq
  exact congrFun hq q.2

omit [IsProbabilityMeasure P] in
theorem tagLaw_ac : tagLaw P ℓ Z ≪ recPot P ℓ := by
  unfold tagLaw
  exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

end Pot

end MoT.S24N6D
