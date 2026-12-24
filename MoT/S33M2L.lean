import MoT.S33M2E

/-!
# 33.M2, part L: the path after one step is right continuous with left limits
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M2

open MoT.Lev MoT.Pf.S27_F1

/-- The increments of a path with left and right limits have them too. -/
theorem aft_cadlag {z : ℝ≥0 → ℝ} (hz : IsCadlag z) (σ : ℝ≥0) : IsCadlag (aft z σ) := by
  have e : aft z σ = fun u => z (σ + u) - z σ := funext fun u => aft_eq hz σ u
  rw [e]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · refine ContinuousWithinAt.sub ?_ continuousWithinAt_const
    have hc : ContinuousWithinAt (fun u : ℝ≥0 => σ + u) (Ioi t) t := by fun_prop
    exact (hz.1 (σ + t)).comp hc fun v (hv : t < v) => add_lt_add_right hv σ
  · obtain ⟨l, hl⟩ := hz.2 (σ + t)
    have hc : Tendsto (fun u : ℝ≥0 => σ + u) (𝓝[<] t) (𝓝[<] (σ + t)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun u : ℝ≥0 => σ + u := by fun_prop
        exact (this.tendsto t).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu using add_lt_add_right hu σ
    exact ⟨l - z σ, (hl.comp hc).sub_const _⟩

/-- Right continuity passes to a translated piece. -/
theorem right_translate {z z' : ℝ≥0 → ℝ} (hz : IsCadlag z) {t t' c : ℝ≥0} (hc : 0 < c) {C : ℝ}
    (h : ∀ s < c, z' (t' + s) = z (t + s) + C) : ContinuousWithinAt z' (Ioi t') t' := by
  have h0 := h 0 hc
  rw [add_zero, add_zero] at h0
  have hc1 : ContinuousWithinAt (fun u : ℝ≥0 => t + (u - t')) (Ioi t') t' := by fun_prop
  have h1 : ContinuousWithinAt z (Ici t) ((fun u : ℝ≥0 => t + (u - t')) t') := by
    simp only [tsub_self, add_zero]; exact cad_right hz t
  have h2 := (ContinuousWithinAt.comp (f := fun u : ℝ≥0 => t + (u - t')) (g := z) h1 hc1
    fun u _ => (le_self_add : t ≤ t + (u - t'))).add_const C
  refine h2.congr_of_eventuallyEq ?_ (by simp [h0])
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t' hc)] with u hu
  have h3 := h (u - t') ((tsub_lt_iff_left hu.1.le).2 hu.2)
  rw [add_tsub_cancel_of_le hu.1.le] at h3
  exact h3

/-- Left limits pass to a translated piece. -/
theorem left_translate {z z' : ℝ≥0 → ℝ} (hz : IsCadlag z) {t t' c : ℝ≥0} (hc : 0 < c) (h1 : c ≤ t) (h2 : c ≤ t') {C : ℝ}
    (h : ∀ s, 0 < s → s < c → z' (t' - s) = z (t - s) + C) : ∃ l, Tendsto z' (𝓝[<] t') (𝓝 l) := by
  have hc1 : Continuous fun u : ℝ≥0 => t - (t' - u) := by fun_prop
  have hl : Tendsto (fun u : ℝ≥0 => t - (t' - u)) (𝓝[<] t') (𝓝[<] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hc1.tendsto t'
      rw [tsub_self, tsub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact tsub_lt_self (hc.trans_le h1) (tsub_pos_of_lt hu)
  refine ⟨Function.leftLim z t + C, (((tendsto_left hz t).comp hl).add_const C).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (tsub_lt_self (hc.trans_le h2) hc)] with u hu
  have h4 : t' - u < c := by
    rw [tsub_lt_iff_right hu.2.le]
    have := (tsub_lt_iff_right h2).1 hu.1
    rwa [add_comm]
  have := h _ (tsub_pos_of_lt hu.2) h4
  rw [tsub_tsub_cancel_of_le hu.2.le] at this
  exact this.symm

section

variable {N : ℕ} {h : ℝ} {z : ℝ≥0 → ℝ} {σ : ℝ≥0}
variable (hz : IsCadlag z) (hw : Reg (aft z σ)) (hh : 0 < h)
include hz hw hh

/-- The new path at the ends of the blocks. -/
theorem val_new {m : ℕ} (hm : m ≤ N) : stp N h z σ (σ + (tk h (aft z σ) N - tk h (aft z σ) m)) = z σ - (N - m) * h := by
  have hs := tk_strict hw hh
  rcases hm.eq_or_lt with rfl | hlt
  · rw [tsub_self, add_zero, stp_self hz]; ring
  · have h1 := stp_blk hz hw hh hlt (hs m.lt_succ_self) le_rfl
    rw [tmap_add, swp_blk hs.monotone hlt (hs m.lt_succ_self) le_rfl,
      tsub_add_tsub_cancel (hs.monotone (by omega)) (hs.monotone m.le_succ), val_blk hz hw hh] at h1
    rw [h1]; push_cast; ring

/-- **The new path is right continuous with left limits.** -/
theorem stp_cadlag (hN : 1 ≤ N) : IsCadlag (stp N h z σ) := by
  have hs := tk_strict hw hh
  constructor
  · intro t
    rcases lt_or_ge t σ with h1 | h1
    · refine right_translate hz (tsub_pos_of_lt h1) (t := t) (C := 0) fun s hs => ?_
      rw [add_zero]
      exact stp_before (by have := add_lt_add_right hs t; rwa [add_tsub_cancel_of_le h1.le] at this)
    obtain ⟨v, rfl⟩ := exists_add_of_le h1
    rcases lt_or_ge v (tk h (aft z σ) N) with h2 | h2
    · -- the block which contains `v`, closed on the left
      obtain ⟨k, hk, h3, h4⟩ : ∃ k < N, tk h (aft z σ) N - tk h (aft z σ) (k + 1) ≤ v ∧ v < tk h (aft z σ) N - tk h (aft z σ) k := by
        have hex : ∃ m, tk h (aft z σ) N - tk h (aft z σ) m ≤ v := ⟨N, by rw [tsub_self]; exact zero_le⟩
        obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_succ_of_ne_zero fun e => by
          have := Nat.find_spec hex
          rw [e, tk_zero hw, tsub_zero] at this
          exact absurd h2 (not_lt.2 this)
        have hle : Nat.find hex ≤ N := Nat.find_min' hex (by rw [tsub_self]; exact zero_le)
        exact ⟨k, by omega, hk ▸ Nat.find_spec hex, not_le.1 (Nat.find_min hex (by omega))⟩
      obtain ⟨x, rfl⟩ := exists_add_of_le h3
      have hkk : tk h (aft z σ) k < tk h (aft z σ) (k + 1) := hs k.lt_succ_self
      have e1 : tk h (aft z σ) N - tk h (aft z σ) (k + 1) + (tk h (aft z σ) (k + 1) - tk h (aft z σ) k) =
          tk h (aft z σ) N - tk h (aft z σ) k := tsub_add_tsub_cancel (hs.monotone (by omega)) hkk.le
      have hx : x < tk h (aft z σ) (k + 1) - tk h (aft z σ) k := by
        rw [← e1] at h4; exact lt_of_add_lt_add_left h4
      refine right_translate hz (tsub_pos_of_lt hx) (t := σ + (tk h (aft z σ) k + x)) (C := (2 * k + 1 - N) * h) fun s hsx => ?_
      have hxs : x + s < tk h (aft z σ) (k + 1) - tk h (aft z σ) k := by
        have := add_lt_add_right hsx x
        rwa [add_tsub_cancel_of_le hx.le] at this
      rcases eq_zero_or_pos (x + s) with h0 | h0
      · have hx0 : x = 0 := (add_eq_zero.1 h0).1
        have hs0 : s = 0 := (add_eq_zero.1 h0).2
        subst hx0 hs0
        simp only [add_zero]
        rw [val_new hz hw hh (by omega), val_blk hz hw hh]
        push_cast; ring
      · have h5 : tk h (aft z σ) k < tk h (aft z σ) k + (x + s) := lt_add_of_pos_right _ h0
        have h6 : tk h (aft z σ) k + (x + s) ≤ tk h (aft z σ) (k + 1) := by
          have := add_le_add_right hxs.le (tk h (aft z σ) k)
          rwa [add_tsub_cancel_of_le hkk.le] at this
        have h7 := stp_blk hz hw hh hk h5 h6
        rw [tmap_add, swp_blk hs.monotone hk h5 h6, add_tsub_cancel_left] at h7
        simp only [add_assoc] at h7 ⊢
        exact h7
    · refine right_translate hz one_pos (t := σ + v) (C := 0) fun s _ => ?_
      rw [add_zero, add_assoc]
      exact stp_after hz hw hh hN (h2.trans le_self_add)
  · intro t
    rcases eq_zero_or_pos t with rfl | h0
    · exact ⟨0, by simp⟩
    rcases le_or_gt t σ with h1 | h1
    · refine left_translate hz h0 le_rfl le_rfl (C := 0) fun s hs hst => ?_
      rw [add_zero]
      exact stp_before ((tsub_lt_self h0 hs).trans_le h1)
    obtain ⟨t₀, ht₀⟩ := tmap_surjective (N := N) hw hh t
    subst ht₀
    have hσ : σ < t₀ := by
      by_contra hle
      rcases (not_lt.1 hle).eq_or_lt with rfl | h2
      · rw [tmap_self] at h1; exact lt_irrefl _ h1
      · rw [tmap_before h2] at h1; exact lt_asymm h1 h2
    obtain ⟨u, rfl⟩ := exists_add_of_le hσ.le
    have hu : 0 < u := by simpa using hσ
    rcases lt_or_ge (tk h (aft z σ) N) u with h2 | h2
    · rw [tmap_after hw hh h2]
      refine left_translate hz (t := σ + u) (tsub_pos_of_lt h2) (tsub_le_self.trans le_add_self) (tsub_le_self.trans le_add_self) (C := 0) fun s _ hs => ?_
      have h3 : s ≤ u := hs.le.trans tsub_le_self
      rw [add_zero, add_tsub_assoc_of_le h3]
      exact stp_after hz hw hh hN (lt_tsub_comm.1 hs).le
    · obtain ⟨k, hk, h3, h4⟩ := exists_blk (tk_zero hw) hu h2
      refine left_translate hz (t := σ + u) (tsub_pos_of_lt h3) (tsub_le_self.trans le_add_self) ?_ (C := (2 * k + 1 - N) * h) fun s _ hs => ?_
      · rw [tmap_add, swp_blk (tk_strict hw hh).monotone hk h3 h4]
        exact le_add_self.trans le_add_self
      · have h5 : s ≤ u := hs.le.trans tsub_le_self
        have h6 : tmap N h z σ (σ + u) - s = tmap N h z σ (σ + (u - s)) := by
          rw [tmap_rigid hw hh hk (v := u - s) (lt_tsub_comm.1 hs) tsub_le_self h4, tsub_tsub_cancel_of_le h5, add_tsub_cancel_right]
        rw [h6, add_tsub_assoc_of_le h5]
        exact stp_blk hz hw hh hk (lt_tsub_comm.1 hs) (tsub_le_self.trans h4)

end

theorem aft_zero {x : ℝ≥0 → ℝ} (hx : Reg x) : aft x 0 = x := by
  funext u; rw [aft_eq hx.cad, zero_add, hx.zero, sub_zero]

/-- The step at time zero is `Ro`. -/
theorem stp_zero {x : ℝ≥0 → ℝ} (hx : Reg x) (N : ℕ) (h : ℝ) : stp N h x 0 = Ro N h x := by
  funext u
  have := stp_add (N := N) (h := h) hx.cad (σ := 0) u
  rwa [zero_add, hx.zero, zero_add, aft_zero hx] at this

theorem Ro_cadlag {x : ℝ≥0 → ℝ} (hx : Reg x) {N : ℕ} (hN : 1 ≤ N) {h : ℝ} (hh : 0 < h) : IsCadlag (Ro N h x) := by
  rw [← stp_zero hx]
  exact stp_cadlag hx.cad (by rw [aft_zero hx]; exact hx) hh hN

end MoT.S33M2
