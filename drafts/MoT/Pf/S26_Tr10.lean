import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Topology.MetricSpace.Polish

/-!
# 26.Tr10: subsequences in good sets

Abstract form of the compactness step of 26.1. `good_events`: data `Z n` converging in law to `lam`, a tight part `Y n` and a
set `G` of good limits of full measure give events of probability at least `1 - ε` on which every subsequence has a further one
which converges, with limit of `Z` in `G`. `tendstoInMeasure_of_good_events`: if on such events every subsequence has a further one
with `W n → Wl`, then `W n → Wl` in probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace MoT.Pf.S26_Tr10

universe u v w

theorem good_events {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E]
    [BorelSpace E] {E' : Type w} [TopologicalSpace E'] [PolishSpace E'] [MeasurableSpace E'] [BorelSpace E']
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → E) (Y : ℕ → Ω → E') (hZ : ∀ n, Measurable (Z n))
    (hY : ∀ n, Measurable (Y n)) (lam : Measure E) [IsProbabilityMeasure lam]
    (hlaw : TendstoInDistribution Z atTop id (fun _ => P) lam)
    (htight : IsTightMeasureSet (range fun n => P.map (Y n)))
    (G : Set E) (hG : MeasurableSet G) (hfull : lam Gᶜ = 0) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) ∧ (∀ n, P (A n)ᶜ ≤ ε) ∧
      ∀ ω, ∀ s : ℕ → ℕ, StrictMono s → (∀ k, ω ∈ A (s k)) →
        ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ y : E', ∃ z ∈ G,
          Tendsto (fun k => Y (s (t k)) ω) atTop (𝓝 y) ∧ Tendsto (fun k => Z (s (t k)) ω) atTop (𝓝 z) := by
  classical
  let := TopologicalSpace.upgradeIsCompletelyMetrizable E
  let := TopologicalSpace.upgradeIsCompletelyMetrizable E'
  set η : ℝ≥0∞ := min ε 1 / 4 with hη
  have hη0 : η ≠ 0 := (ENNReal.div_pos (lt_min hε one_pos).ne' (by norm_num)).ne'
  have h4 : η * 4 = min ε 1 := ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  have h3 : η + 2 * η ≤ ε := by
    calc η + 2 * η = η * 3 := by ring
      _ ≤ η * 4 := mul_le_mul_right (by norm_num) _
      _ ≤ ε := h4.le.trans (min_le_left _ _)
  have h2 : η + η ≤ 1 := by
    calc η + η = η * 2 := by ring
      _ ≤ η * 4 := mul_le_mul_right (by norm_num) _
      _ ≤ 1 := h4.le.trans (min_le_right _ _)
  have hηtop : η ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans h2)
  have hη1 : η < 1 := (ENNReal.lt_add_right hηtop hη0).trans_le h2
  -- compact part of the good set
  obtain ⟨C, hCG, hC, hCm⟩ := hG.exists_isCompact_sdiff_lt (measure_ne_top lam G) hη0
  have hCc : lam Cᶜ ≤ η := by
    have hsub : Cᶜ ⊆ Gᶜ ∪ (G \ C) := fun x hx => by
      by_cases h : x ∈ G
      · exact Or.inr ⟨h, hx⟩
      · exact Or.inl h
    calc lam Cᶜ ≤ lam Gᶜ + lam (G \ C) := (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ η := by rw [hfull, zero_add]; exact hCm.le
  have hC1 : 1 - η ≤ lam C := by
    refine tsub_le_iff_right.2 ?_
    calc (1 : ℝ≥0∞) = lam C + lam Cᶜ := by rw [measure_add_measure_compl hC.measurableSet, measure_univ]
      _ ≤ lam C + η := add_le_add le_rfl hCc
  -- compact part for the tight variables
  obtain ⟨K, hK, hKm⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 htight η (pos_iff_ne_zero.2 hη0)
  have hYK : ∀ n, P (Y n ⁻¹' Kᶜ) ≤ η := fun n => by
    rw [← Measure.map_apply (hY n) hK.measurableSet.compl]
    exact hKm _ (mem_range_self n)
  -- neighbourhoods of the compact set
  set U : ℕ → Set E := fun m => Metric.thickening (1 / (m + 1 : ℝ)) C with hU
  have hUo : ∀ m, IsOpen (U m) := fun m => Metric.isOpen_thickening
  have hN : ∀ m, ∃ N, ∀ n, N ≤ n → P (Z n ⁻¹' (U m)ᶜ) ≤ 2 * η := by
    intro m
    have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlaw.tendsto (hUo m)
    simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hport
    have hlt : 1 - (η + η) < 1 - η :=
      (ENNReal.cancel_of_ne (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)).tsub_lt_tsub_left_of_le h2
        (ENNReal.lt_add_right hηtop hη0)
    have hlim : 1 - (η + η) < liminf (fun n => (P.map (Z n)) (U m)) atTop :=
      hlt.trans_le (hC1.trans ((measure_mono (Metric.self_subset_thickening (by positivity) C)).trans hport))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hlim)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := (hN n hn).le
    rw [Measure.map_apply (hZ n) (hUo m).measurableSet] at h1
    rw [preimage_compl, prob_compl_eq_one_sub ((hZ n) (hUo m).measurableSet), two_mul]
    refine tsub_le_iff_right.2 ?_
    exact tsub_le_iff_left.1 h1
  choose N hN using hN
  -- radii decreasing slowly
  set l : ℕ → ℕ := fun n => Nat.findGreatest (fun m => N m ≤ n) n with hl
  have hlN : ∀ n, N 0 ≤ n → N (l n) ≤ n := fun n hn =>
    Nat.findGreatest_spec (P := fun m => N m ≤ n) (Nat.zero_le n) hn
  have hltop : Tendsto l atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (N m)] with n h1 h2
    exact Nat.le_findGreatest h1 h2
  set A : ℕ → Set Ω := fun n => if N 0 ≤ n then Y n ⁻¹' K ∩ Z n ⁻¹' U (l n) else univ with hA
  refine ⟨A, fun n => ?_, fun n => ?_, fun ω s hs hmem => ?_⟩
  · simp only [hA]
    split_ifs
    · exact ((hY n) hK.measurableSet).inter ((hZ n) (hUo _).measurableSet)
    · exact MeasurableSet.univ
  · simp only [hA]
    split_ifs with h
    · rw [compl_inter, ← preimage_compl, ← preimage_compl]
      exact (measure_union_le _ _).trans ((add_le_add (hYK n) (hN _ n (hlN n h))).trans h3)
    · simp
  have hmem' : ∀ k, Y (s (k + N 0)) ω ∈ K ∧ Z (s (k + N 0)) ω ∈ U (l (s (k + N 0))) := by
    intro k
    have h : N 0 ≤ s (k + N 0) := (Nat.le_add_left _ _).trans (hs.id_le _)
    have := hmem (k + N 0)
    simp only [hA, h, ↓reduceIte] at this
    exact this
  have hc : ∀ k, ∃ c ∈ C, dist (Z (s (k + N 0)) ω) c < 1 / ((l (s (k + N 0)) : ℝ) + 1) := fun k =>
    Metric.mem_thickening_iff.1 (hmem' k).2
  choose c hcC hcd using hc
  obtain ⟨⟨y, z⟩, hyz, φ, hφ, hlim⟩ := (hK.prod hC).tendsto_subseq
    (x := fun k => (Y (s (k + N 0)) ω, c k)) fun k => ⟨(hmem' k).1, hcC k⟩
  have hφk : StrictMono fun k => φ k + N 0 := fun a b hab => Nat.add_lt_add_right (hφ hab) _
  refine ⟨fun k => φ k + N 0, hφk, y, z, hCG hyz.2, hlim.fst_nhds, ?_⟩
  refine tendsto_of_tendsto_of_dist hlim.snd_nhds ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hltop.comp (hs.comp hφk).tendsto_atTop))
  rw [dist_comm]
  exact (hcd (φ k)).le

theorem tendstoInMeasure_of_good_events {Ω : Type u} [MeasurableSpace Ω] {F : Type v} [MetricSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℕ → Ω → F) (Wl : Ω → F) (hW : ∀ n, AEStronglyMeasurable (W n) P)
    (hWl : AEStronglyMeasurable Wl P)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) ∧ (∀ n, P (A n)ᶜ ≤ ε) ∧
      ∀ᵐ ω ∂P, ∀ s : ℕ → ℕ, StrictMono s → (∀ k, ω ∈ A (s k)) →
        ∃ t : ℕ → ℕ, StrictMono t ∧ Tendsto (fun k => W (s (t k)) ω) atTop (𝓝 (Wl ω))) :
    TendstoInMeasure P W atTop Wl := by
  refine tendstoInMeasure_iff_dist.2 fun θ hθ => ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨A, hAm, hAP, hAs⟩ := h (η / 2) (ENNReal.half_pos hη.ne')
  set B : ℕ → Set Ω := fun n => {ω | θ ≤ dist (W n ω) (Wl ω)} with hB
  have hBm : ∀ n, NullMeasurableSet (B n) P := fun n =>
    nullMeasurableSet_le aemeasurable_const ((hW n).dist hWl).aemeasurable
  set B' : ℕ → Set Ω := fun n => toMeasurable P (B n) with hB'
  have hBB' : ∀ᵐ ω ∂P, ∀ n, (ω ∈ B' n ↔ ω ∈ B n) :=
    ae_all_iff.2 fun n => (hBm n).toMeasurable_ae_eq.mem_iff
  have h0 : Tendsto (fun n => P (A n ∩ B' n)) atTop (𝓝 (P ∅)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
      (fun n => (hAm n).inter (measurableSet_toMeasurable _ _)) ?_
    filter_upwards [hAs, hBB'] with ω hω hω'
    have : ∀ᶠ n in atTop, ¬ (ω ∈ A n ∧ ω ∈ B n) := by
      by_contra hf
      obtain ⟨s, hs, hsmem⟩ := extraction_of_frequently_atTop (not_eventually.1 hf)
      obtain ⟨t, -, ht⟩ := hω s hs fun k => not_not.1 (hsmem k) |>.1
      obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.1 ht θ hθ).exists
      exact absurd (not_not.1 (hsmem (t k))).2 (not_le.2 hk)
    refine this.mono fun n hn => ?_
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, hω' n]
    exact hn
  rw [measure_empty] at h0
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 h0) (η / 2) (ENNReal.half_pos hη.ne')] with n hn
  have hle : P (B n) ≤ P ((A n)ᶜ) + P (A n ∩ B' n) := by
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_cases ha : ω ∈ A n
    · exact Or.inr ⟨ha, subset_toMeasurable P (B n) hω⟩
    · exact Or.inl ha
  exact hle.trans ((add_le_add (hAP n) hn).trans_eq (ENNReal.add_halves η))

end MoT.Pf.S26_Tr10
