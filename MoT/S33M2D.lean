import MoT.S33M2C

/-!
# 33.M2, part D: one step of the rearrangement, values and jumps

`stp N h z σ` is the path `z` in which the first `N` pieces of depth `h` after the time `σ` are put in the opposite order; `tmap N h z σ`
is the map of the times. Both keep everything before `σ`, at `σ`, and after the passage of the depth `N h`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M2

open MoT.Lev MoT.Pf.S27_F1

/-- The increments after `σ`. -/
def aft (z : ℝ≥0 → ℝ) (σ : ℝ≥0) (u : ℝ≥0) : ℝ := ev z (σ + u) - ev z σ

/-- One step: the path. -/
def stp (N : ℕ) (h : ℝ) (z : ℝ≥0 → ℝ) (σ : ℝ≥0) (t : ℝ≥0) : ℝ :=
  if t < σ then z t else ev z σ + Ro N h (aft z σ) (t - σ)

/-- One step: the times. -/
def tmap (N : ℕ) (h : ℝ) (z : ℝ≥0 → ℝ) (σ : ℝ≥0) (t : ℝ≥0) : ℝ≥0 :=
  if t < σ then t else σ + swp (tk h (aft z σ)) N (t - σ)

/-- If two paths are translates of each other just before and at two times, the jumps there are equal. -/
theorem jump_translate {z z' : ℝ≥0 → ℝ} (hz : IsCadlag z) {t t' c : ℝ≥0} (hc : 0 < c) (h1 : c ≤ t) (h2 : c ≤ t') {C : ℝ}
    (h : ∀ s < c, z' (t' - s) = z (t - s) + C) : jump z' t' = jump z t := by
  have hn : (𝓝[<] t').NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hc.trans_le h2⟩
  have hc1 : Continuous fun u : ℝ≥0 => t - (t' - u) := by fun_prop
  have hl : Tendsto (fun u : ℝ≥0 => t - (t' - u)) (𝓝[<] t') (𝓝[<] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hc1.tendsto t'
      rw [tsub_self, tsub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact tsub_lt_self (hc.trans_le h1) (tsub_pos_of_lt hu)
  have h3 : Tendsto z' (𝓝[<] t') (𝓝 (Function.leftLim z t + C)) := by
    refine (((tendsto_left hz t).comp hl).add_const C).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (tsub_lt_self (hc.trans_le h2) hc)] with u hu
    have h4 : t' - u < c := by
      rw [tsub_lt_iff_right hu.2.le]
      have := (tsub_lt_iff_right h2).1 hu.1
      rwa [add_comm]
    have := h _ h4
    rw [tsub_tsub_cancel_of_le hu.2.le] at this
    exact this.symm
  have h5 := h 0 hc
  rw [tsub_zero, tsub_zero] at h5
  rw [jump, jump, leftLim_eq_of_tendsto h3, h5]
  ring

section

variable {N : ℕ} {h : ℝ} {z : ℝ≥0 → ℝ} {σ : ℝ≥0}

theorem aft_eq (hz : IsCadlag z) (σ u : ℝ≥0) : aft z σ u = z (σ + u) - z σ := by simp only [aft, ev_cad hz]

theorem stp_before {t : ℝ≥0} (ht : t < σ) : stp N h z σ t = z t := ite_eq_left ht
theorem tmap_before {t : ℝ≥0} (ht : t < σ) : tmap N h z σ t = t := ite_eq_left ht

theorem stp_add (hz : IsCadlag z) (u : ℝ≥0) : stp N h z σ (σ + u) = z σ + Ro N h (aft z σ) u := by
  rw [stp, ite_eq_right (not_lt.2 le_self_add), ev_cad hz, add_tsub_cancel_left]

theorem tmap_add (u : ℝ≥0) : tmap N h z σ (σ + u) = σ + swp (tk h (aft z σ)) N u := by
  rw [tmap, ite_eq_right (not_lt.2 le_self_add), add_tsub_cancel_left]

theorem stp_self (hz : IsCadlag z) : stp N h z σ σ = z σ := by
  have := stp_add (N := N) (h := h) hz (σ := σ) 0
  rwa [add_zero, Ro_zero, add_zero] at this

theorem tmap_self : tmap N h z σ σ = σ := by
  have := tmap_add (N := N) (h := h) (z := z) (σ := σ) 0
  rwa [add_zero, swp_zero, add_zero] at this

variable (hz : IsCadlag z) (hw : Reg (aft z σ)) (hh : 0 < h)
include hz hw hh

theorem stp_blk {k : ℕ} (hk : k < N) {u : ℝ≥0} (h1 : tk h (aft z σ) k < u) (h2 : u ≤ tk h (aft z σ) (k + 1)) :
    stp N h z σ (tmap N h z σ (σ + u)) = z (σ + u) + (2 * k + 1 - N) * h := by
  rw [tmap_add, stp_add hz, Ro_blk hw hh hk h1 h2, aft_eq hz]
  ring

theorem stp_after (hN : 1 ≤ N) {u : ℝ≥0} (h1 : tk h (aft z σ) N ≤ u) : stp N h z σ (σ + u) = z (σ + u) := by
  rw [stp_add hz, Ro_after hw hh hN h1, aft_eq hz]
  ring

omit hz in
theorem tmap_after {u : ℝ≥0} (h1 : tk h (aft z σ) N < u) : tmap N h z σ (σ + u) = σ + u := by
  rw [tmap_add, swp_after (tk_strict hw hh).monotone (tk_zero hw) h1]

omit hz in
/-- Inside a block the time map is a translation. -/
theorem tmap_rigid {k : ℕ} (hk : k < N) {u v : ℝ≥0} (h1 : tk h (aft z σ) k < v) (h2 : v ≤ u) (h3 : u ≤ tk h (aft z σ) (k + 1)) :
    tmap N h z σ (σ + u) = tmap N h z σ (σ + v) + (u - v) := by
  have hm := (tk_strict hw hh).monotone
  rw [tmap_add, tmap_add, swp_blk hm hk (h1.trans_le h2) h3, swp_blk hm hk h1 (h2.trans h3), add_assoc, add_assoc]
  congr 2
  rw [add_comm, tsub_add_tsub_cancel h2 h1.le]

/-- **The jumps are kept.** -/
theorem jump_stp (hN : 1 ≤ N) (t : ℝ≥0) : jump (stp N h z σ) (tmap N h z σ t) = jump z t := by
  have hsmall : ∀ t ≤ σ, jump (stp N h z σ) t = jump z t := by
    intro t ht
    rcases eq_zero_or_pos t with rfl | h0
    · rw [jump_zero, jump_zero]
    · refine jump_translate hz h0 le_rfl le_rfl (C := 0) fun s hs => ?_
      rw [add_zero]
      rcases (tsub_le_self.trans ht : t - s ≤ σ).eq_or_lt with h1 | h1
      · rw [h1, stp_self hz]
      · exact stp_before h1
  rcases lt_or_ge t σ with h1 | h1
  · rw [tmap_before h1]; exact hsmall t h1.le
  obtain ⟨u, rfl⟩ := exists_add_of_le h1
  rcases eq_zero_or_pos u with rfl | hu
  · rw [add_zero, tmap_self]; exact hsmall σ le_rfl
  rcases lt_or_ge (tk h (aft z σ) N) u with h2 | h2
  · rw [tmap_after hw hh h2]
    refine jump_translate hz (tsub_pos_of_lt h2) (tsub_le_self.trans le_add_self) (tsub_le_self.trans le_add_self) (C := 0) fun s hs => ?_
    have h3 : s ≤ u := hs.le.trans tsub_le_self
    rw [add_zero, add_tsub_assoc_of_le h3]
    exact stp_after hz hw hh hN (lt_tsub_comm.1 hs).le
  · obtain ⟨k, hk, h3, h4⟩ := exists_blk (tk_zero hw) hu h2
    have hc : ∀ s < u - tk h (aft z σ) k, tmap N h z σ (σ + u) - s = tmap N h z σ (σ + (u - s)) := by
      intro s hs
      have h5 : s ≤ u := hs.le.trans tsub_le_self
      rw [tmap_rigid hw hh hk (v := u - s) (lt_tsub_comm.1 hs) tsub_le_self h4, tsub_tsub_cancel_of_le h5, add_tsub_cancel_right]
    refine jump_translate hz (tsub_pos_of_lt h3) (tsub_le_self.trans le_add_self) ?_ (C := (2 * k + 1 - N) * h) fun s hs => ?_
    · rw [tmap_add, swp_blk (tk_strict hw hh).monotone hk h3 h4]
      exact le_add_self.trans le_add_self
    · rw [hc s hs, add_tsub_assoc_of_le (hs.le.trans tsub_le_self)]
      exact stp_blk hz hw hh hk (lt_tsub_comm.1 hs) (tsub_le_self.trans h4)

omit hz in
theorem tmap_injective : Function.Injective (tmap N h z σ) := by
  have hj := swp_injective (N := N) (tk_strict hw hh).monotone (tk_zero hw)
  have key : ∀ s t, s < σ → σ ≤ t → tmap N h z σ s ≠ tmap N h z σ t := fun s t h1 h2 => by
    obtain ⟨u, rfl⟩ := exists_add_of_le h2
    rw [tmap_before h1, tmap_add]
    exact (h1.trans_le le_self_add).ne
  intro s t e
  rcases lt_or_ge s σ with h1 | h1 <;> rcases lt_or_ge t σ with h2 | h2
  · rwa [tmap_before h1, tmap_before h2] at e
  · exact absurd e (key s t h1 h2)
  · exact absurd e.symm (key t s h2 h1)
  · obtain ⟨u, rfl⟩ := exists_add_of_le h1
    obtain ⟨v, rfl⟩ := exists_add_of_le h2
    rw [tmap_add, tmap_add] at e
    rw [hj (add_left_cancel e)]

omit hz in
theorem tmap_surjective : Function.Surjective (tmap N h z σ) := by
  intro t
  rcases lt_or_ge t σ with h1 | h1
  · exact ⟨t, tmap_before h1⟩
  · obtain ⟨u, rfl⟩ := exists_add_of_le h1
    obtain ⟨v, hv⟩ := swp_surjective (N := N) (tk_strict hw hh).monotone (tk_zero hw) u
    exact ⟨σ + v, by rw [tmap_add, hv]⟩

omit hz hw hh in
theorem measurable_tmap (N : ℕ) (h : ℝ) (z : ℝ≥0 → ℝ) (σ : ℝ≥0) : Measurable (tmap N h z σ) :=
  Measurable.ite measurableSet_Iio measurable_id (((measurable_swp _ N).comp (measurable_id.sub_const σ)).const_add σ)

omit hz in
theorem tmap_measurePreserving : MeasurePreserving (tmap N h z σ) leb leb := by
  refine ⟨measurable_tmap N h z σ, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply (measurable_tmap N h z σ) hA]
  have hsplit : ∀ B : Set ℝ≥0, MeasurableSet B → leb B = leb (Iic σ ∩ B) + leb (Ioi σ ∩ B) := fun B hB => by
    rw [inter_comm, inter_comm (Ioi σ), ← compl_Iic]
    exact (measure_inter_add_sdiff B measurableSet_Iic).symm
  rw [hsplit _ (measurable_tmap N h z σ hA), hsplit A hA]
  congr 1
  · congr 1
    ext t
    simp only [mem_inter_iff, mem_Iic, mem_preimage]
    refine and_congr_right fun ht => ?_
    rcases ht.eq_or_lt with rfl | ht
    · rw [tmap_self]
    · rw [tmap_before ht]
  · have hB : MeasurableSet ((fun u => σ + u) ⁻¹' A) := (measurable_const_add σ) hA
    have h1 := (swp_measurePreserving (N := N) (tk_strict hw hh).monotone (tk_zero hw)).measure_preimage hB.nullMeasurableSet
    rw [← leb_shift_set σ (measurable_swp _ N hB), ← leb_shift_set σ hB] at h1
    convert h1 using 2
    · ext t
      simp only [mem_inter_iff, mem_Ioi, mem_preimage]
      refine and_congr_right fun ht => ?_
      rw [tmap, ite_eq_right (not_lt.2 ht.le)]
    · ext t
      simp only [mem_inter_iff, mem_Ioi, mem_preimage]
      exact and_congr_right fun ht => by rw [add_tsub_cancel_of_le ht.le]

end

end MoT.S33M2
