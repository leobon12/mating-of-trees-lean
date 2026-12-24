import MoT.Pf.S02_B6b
import MoT.Pf.S02_B3b

/-!
# 2.C9, part D: a regenerative set of index `β < 1` rarely comes near a given time

`nearP F P s = P(F meets [1-s,1])`. By scaling `P(F meets [t-δ,t]) = nearP (δ/t)`, and `nearP s → 0` as `s ↓ 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal

namespace MoT.S02C9

lemma next_le_iff {F : Set ℝ≥0} (hF : IsClosed F) (hu : ¬ BddAbove F) (s t : ℝ≥0) :
    next F s ≤ t ↔ (F ∩ Icc s t).Nonempty := by
  have hne : (F ∩ Ici s).Nonempty := by
    obtain ⟨x, hx, hsx⟩ := not_bddAbove_iff.1 hu s
    exact ⟨x, hx, hsx.le⟩
  have hm := (hF.inter isClosed_Ici).csInf_mem hne (OrderBot.bddBelow _)
  exact ⟨fun h => ⟨_, hm.1, hm.2, h⟩, fun ⟨x, h1, h2, h3⟩ =>
    (csInf_le (OrderBot.bddBelow (F ∩ Ici s)) (show x ∈ F ∩ Ici s from ⟨h1, h2⟩)).trans h3⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The probability that `F` meets `[1-s,1]`. -/
def nearP (F : Ω → Set ℝ≥0) (P : Measure Ω) (s : ℝ≥0) : ℝ≥0∞ := P {ω | (F ω ∩ Icc (1 - s) 1).Nonempty}

lemma nearP_mono (F : Ω → Set ℝ≥0) : Monotone (nearP F P) := fun _ _ h => measure_mono fun _ hω =>
  hω.mono (inter_subset_inter_right _ (Icc_subset_Icc_left (tsub_le_tsub_left h 1)))

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E}

theorem near_eq (h : IsRegen 𝓕 F X P) {t : ℝ≥0} (ht : 0 < t) (δ : ℝ≥0) :
    P {ω | (F ω ∩ Icc (t - δ) t).Nonempty} = nearP F P (δ / t) := by
  have h1 := (h.dilation t ht).measure_mem_eq (s := {f : ℝ≥0 → ℝ≥0 | f (t - δ) ≤ t})
    (measurableSet_le (measurable_pi_apply _) measurable_const)
  have h2 : P {ω | (F ω ∩ Icc (t - δ) t).Nonempty} = P {ω | next (F ω) (t - δ) ≤ t} := by
    refine measure_congr ?_
    filter_upwards [h.closed, h.unbdd] with ω a1 a2
    exact propext (next_le_iff a1 a2 _ _).symm
  rw [h2]
  refine h1.symm.trans (measure_congr ?_)
  filter_upwards [h.closed, h.unbdd] with ω a1 a2
  refine propext ?_
  have b1 : IsClosed ((fun x => t * x) '' F ω) := (Homeomorph.mulLeft₀ t ht.ne').isClosedMap _ a1
  have b2 : ¬ BddAbove ((fun x => t * x) '' F ω) := by
    refine not_bddAbove_iff.2 fun x => ?_
    obtain ⟨y, hy, hxy⟩ := not_bddAbove_iff.1 a2 (x / t)
    exact ⟨t * y, ⟨y, hy, rfl⟩, by rwa [div_lt_iff₀' ht] at hxy⟩
  refine (next_le_iff b1 b2 _ _).trans ⟨?_, ?_⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, h3, h4⟩
    refine ⟨y, hy, ?_, ?_⟩
    · rw [← div_self ht.ne', ← NNReal.sub_div]
      exact (div_le_iff₀' ht).2 h3
    · exact le_of_mul_le_mul_left (by simpa using h4) ht
  · rintro ⟨y, hy, h3, h4⟩
    refine ⟨t * y, ⟨y, hy, rfl⟩, ?_, ?_⟩
    · rw [← div_self ht.ne', ← NNReal.sub_div] at h3
      exact (div_le_iff₀' ht).1 h3
    · simpa using mul_le_mul_of_nonneg_left h4 (zero_le (a := t))

theorem ae_one_notMem [IsProbabilityMeasure P] {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {ℓ : ℝ≥0 → Ω → ℝ≥0}
    (hℓ : IsLocalTime 𝓕 F X β ℓ P) : ∀ᵐ ω ∂P, (1 : ℝ≥0) ∉ F ω := by
  obtain ⟨Ω', mΩ', P', N', hP', -, hN⟩ := MoT.Pf.S02_B3.exists_subordinator β
  obtain ⟨T, hT, -⟩ := MoT.Pf.S02_B3b.bridge ⟨h0, h1⟩ hN
  have h2 := (Pf.S02_B6b.localTime_law h0 h1.le hℓ hT.stable).measure_mem_eq
    (s := {f : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → ℝ≥0) | f.1 1 ≤ 1})
    (measurableSet_le ((measurable_pi_apply _).comp measurable_fst) measurable_const)
  have h3 : P' {ω | next (closure (range fun v => T v ω)) 1 ≤ 1} = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hT.good, MoT.Pf.S02_B3b.notMem hT ⟨h0, h1⟩ one_pos] with ω a1 a2 a3
    have hu : ¬ BddAbove (closure (range fun v => T v ω)) := fun hb => by
      obtain ⟨M, hM⟩ := hb
      obtain ⟨v, hv⟩ := (a1.2.eventually_gt_atTop M).exists
      exact not_le.2 hv (hM (subset_closure ⟨v, rfl⟩))
    obtain ⟨x, hx, h5, h6⟩ := (next_le_iff isClosed_closure hu 1 1).1 a3
    exact a2 (le_antisymm h6 h5 ▸ hx)
  have h4 : P {ω | next (F ω) 1 ≤ 1} = 0 := h2.trans h3
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h4] with ω hω h1F
  exact hω (csInf_le (OrderBot.bddBelow _) ⟨h1F, mem_Ici.2 le_rfl⟩)

theorem tendsto_nearP [IsProbabilityMeasure P] (h : IsRegen 𝓕 F X P) {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {ℓ : ℝ≥0 → Ω → ℝ≥0}
    (hℓ : IsLocalTime 𝓕 F X β ℓ P) : Tendsto (nearP F P) (𝓝[>] 0) (𝓝 0) := by
  have hm : ∀ s : ℝ≥0, NullMeasurableSet {ω | (F ω ∩ Icc (1 - s) 1).Nonempty} P := fun s => by
    obtain ⟨A, hA, hAe⟩ := h.observed (1 - s) 1 tsub_le_self
    exact ((𝓕.le _ _ hA).nullMeasurableSet).congr hAe.symm
  have h2 := tendsto_measure_biInter_gt (μ := P) (a := (0 : ℝ≥0)) (s := fun s => {ω | (F ω ∩ Icc (1 - s) 1).Nonempty})
    (fun s _ => hm s) (fun s t _ hst ω hω => hω.mono (inter_subset_inter_right _ (Icc_subset_Icc_left (tsub_le_tsub_left hst 1))))
    ⟨1, one_pos, measure_ne_top _ _⟩
  have h3 : P (⋂ r > (0 : ℝ≥0), {ω | (F ω ∩ Icc (1 - r) 1).Nonempty}) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h.closed, ae_one_notMem h0 h1 hℓ] with ω a1 a2 a3
    refine a2 (a1.closure_eq ▸ Metric.mem_closure_iff.2 fun ε hε => ?_)
    simp only [mem_iInter] at a3
    obtain ⟨x, hx, h5, h6⟩ := a3 (ε / 2).toNNReal (Real.toNNReal_pos.2 (half_pos hε))
    refine ⟨x, hx, ?_⟩
    have h7 : (1 : ℝ) ≤ x + ε / 2 := by
      have := NNReal.coe_le_coe.2 (tsub_le_iff_right.1 h5)
      rwa [NNReal.coe_add, Real.coe_toNNReal _ (half_pos hε).le] at this
    have h8 : (x : ℝ) ≤ 1 := h6
    rw [NNReal.dist_eq, NNReal.coe_one, abs_of_nonneg (by linarith)]
    linarith
  rw [h3] at h2
  exact h2

end MoT.S02C9
