import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.Lib.N9_3_OneLaunch
import LQGMetric.Papers.DFGPS.L2_1Cont

/-!
# 33.P1, part E: the quantile function of a finite measure on the line

For a finite measure `ρ` of mass `l`, the image of Lebesgue measure on `(0,l)` under `z ↦ inf {s | z ≤ ρ(-∞,s]}` is `ρ`; without atoms the
measure of `(-∞, q(z))` is `z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S33P1

variable {ρ : Measure ℝ} {l z s : ℝ}

/-- The quantile function. -/
def quant (ρ : Measure ℝ) (z : ℝ) : ℝ := sInf {s : ℝ | ENNReal.ofReal z ≤ ρ (Iic s)}

theorem quant_nonempty (h : ENNReal.ofReal z < ρ univ) : {s : ℝ | ENNReal.ofReal z ≤ ρ (Iic s)}.Nonempty := by
  have h1 := tendsto_measure_Iic_atTop ρ
  obtain ⟨s, hs⟩ := (h1.eventually (lt_mem_nhds h)).exists
  exact ⟨s, hs.le⟩

theorem quant_bdd [IsFiniteMeasure ρ] (hz : 0 < z) : BddBelow {s : ℝ | ENNReal.ofReal z ≤ ρ (Iic s)} := by
  have h1 : Tendsto (fun s : ℝ => ρ (Iic s)) atBot (𝓝 0) := by
    have h2 := tendsto_measure_iInter_atBot (μ := ρ) (s := fun s : ℝ => Iic s) (fun s => measurableSet_Iic.nullMeasurableSet)
      (fun _ _ h => Iic_subset_Iic.2 h) ⟨0, measure_ne_top _ _⟩
    rwa [show ⋂ s : ℝ, Iic s = ∅ by
      ext x; simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false, not_forall, not_le]; exact exists_lt x, measure_empty] at h2
  obtain ⟨s, hs⟩ := (h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hz))).exists
  exact ⟨s, fun t ht => le_of_not_gt fun h => (ht.trans (measure_mono (Iic_subset_Iic.2 h.le))).not_gt hs⟩

/-- The quantile and the distribution function. -/
theorem quant_le [IsFiniteMeasure ρ] (hz : 0 < z) (h : ENNReal.ofReal z < ρ univ) : quant ρ z ≤ s ↔ ENNReal.ofReal z ≤ ρ (Iic s) := by
  refine ⟨fun H => ?_, fun H => csInf_le (quant_bdd hz) H⟩
  have h1 : ∀ t, s < t → ENNReal.ofReal z ≤ ρ (Iic t) := fun t ht => by
    obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt (quant_nonempty h) (H.trans_lt ht)
    exact le_trans hu (measure_mono (Iic_subset_Iic.2 hut.le))
  have h2 : Tendsto (fun t => ρ (Iic t)) (𝓝[>] s) (𝓝 (ρ (Iic s))) := by
    have h3 := tendsto_measure_biInter_gt (μ := ρ) (s := fun t : ℝ => Iic t) (a := s) (fun r _ => measurableSet_Iic.nullMeasurableSet)
      (fun i j _ hij => Iic_subset_Iic.2 hij) ⟨s + 1, by linarith, measure_ne_top _ _⟩
    have h4 : ⋂ r > s, Iic r = Iic s := by
      ext x
      simp only [mem_iInter, mem_Iic]
      exact ⟨fun hx => le_of_forall_gt_imp_ge_of_dense hx, fun hx r hr => hx.trans (le_of_lt hr)⟩
    rwa [h4] at h3
  exact ge_of_tendsto h2 (eventually_nhdsWithin_of_forall h1)

theorem quant_iio [IsFiniteMeasure ρ] (h0 : ∀ x, ρ {x} = 0) (hz : 0 < z) (h : ENNReal.ofReal z < ρ univ) :
    ρ (Iio (quant ρ z)) = ENNReal.ofReal z := by
  apply le_antisymm
  · have h1 : Iio (quant ρ z) = ⋃ n : ℕ, Iic (quant ρ z - 1 / (n + 1)) := by
      ext x
      simp only [mem_Iio, mem_iUnion, mem_Iic]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / (n + 1) := by positivity
        linarith
    have hm : Monotone fun n : ℕ => Iic (quant ρ z - 1 / ((n : ℝ) + 1)) := fun m n hmn =>
      Iic_subset_Iic.2 (by have := Nat.one_div_le_one_div (α := ℝ) hmn; linarith)
    rw [h1, hm.measure_iUnion]
    refine iSup_le fun n => ?_
    by_contra hn
    have h2 := (quant_le hz h).2 (not_le.1 hn).le
    have : (0 : ℝ) < 1 / (n + 1) := by positivity
    linarith
  · have h1 := (quant_le hz h).1 le_rfl
    have h2 : ρ (Iic (quant ρ z)) = ρ (Iio (quant ρ z)) := by
      rw [← Iio_union_right]
      exact le_antisymm ((measure_union_le _ _).trans (by rw [h0, add_zero])) (measure_mono subset_union_left)
    rwa [h2] at h1

theorem quant_mono [IsFiniteMeasure ρ] {w : ℝ} (hz : 0 < z) (hzw : z ≤ w) (h : ENNReal.ofReal w < ρ univ) : quant ρ z ≤ quant ρ w :=
  (quant_le hz ((ENNReal.ofReal_le_ofReal hzw).trans_lt h)).2
    ((ENNReal.ofReal_le_ofReal hzw).trans ((quant_le (hz.trans_le hzw) h).1 le_rfl))

/-- **The quantile function carries Lebesgue measure to `ρ`.** -/
theorem quant_map (hl : ρ univ = ENNReal.ofReal l) : AEMeasurable (quant ρ) (volume.restrict (Ioo 0 l)) ∧
    (volume.restrict (Ioo 0 l)).map (quant ρ) = ρ := by
  have : IsFiniteMeasure ρ := ⟨by rw [hl]; exact ENNReal.ofReal_lt_top⟩
  have hlt : ∀ z ∈ Ioo 0 l, ENNReal.ofReal z < ρ univ := fun z hz => by
    rw [hl]; exact (ENNReal.ofReal_lt_ofReal_iff (hz.1.trans hz.2)).2 hz.2
  have hm : AEMeasurable (quant ρ) (volume.restrict (Ioo 0 l)) :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioo fun z hz w hw hzw => quant_mono hz.1 hzw (hlt w hw)
  refine ⟨hm, ?_⟩
  refine Measure.ext_of_Iic _ _ fun s => ?_
  rw [Measure.map_apply_of_aemeasurable hm measurableSet_Iic, Measure.restrict_apply' measurableSet_Ioo]
  have e : quant ρ ⁻¹' Iic s ∩ Ioo 0 l = Ioc 0 (ρ (Iic s)).toReal ∩ Ioo 0 l := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_Iic, and_congr_left_iff]
    intro hz
    rw [quant_le hz.1 (hlt z hz), ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact ⟨fun h => ⟨hz.1, h⟩, fun h => h.2⟩
  have hle : (ρ (Iic s)).toReal ≤ l ∨ l ≤ 0 := by
    rcases le_total l 0 with h | h
    · exact Or.inr h
    · left
      have : ρ (Iic s) ≤ ENNReal.ofReal l := hl ▸ measure_mono (subset_univ _)
      exact ENNReal.toReal_le_of_le_ofReal h this
  rw [e]
  rcases hle with h | h
  · refine Eq.trans ?_ (ENNReal.ofReal_toReal (measure_ne_top ρ (Iic s)))
    refine le_antisymm ((measure_mono inter_subset_left).trans (by rw [Real.volume_Ioc, sub_zero])) ?_
    calc ENNReal.ofReal (ρ (Iic s)).toReal = volume (Ioo 0 (ρ (Iic s)).toReal) := by rw [Real.volume_Ioo, sub_zero]
      _ ≤ _ := measure_mono fun z (hz : z ∈ Ioo 0 _) => (⟨⟨hz.1, hz.2.le⟩, hz.1, hz.2.trans_le h⟩ : z ∈ Ioc 0 _ ∩ Ioo 0 l)
  · have h1 : ρ (Iic s) = 0 := le_antisymm ((measure_mono (subset_univ _)).trans (by rw [hl, ENNReal.ofReal_of_nonpos h])) bot_le
    rw [h1]
    simp

end MoT.S33P1
