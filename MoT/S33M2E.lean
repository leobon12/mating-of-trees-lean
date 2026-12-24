import MoT.S33M2D

/-!
# 33.M2, part E: one step of the rearrangement, passages and order

At `σ` the passages are read backwards (`pass_new`); a passage which begins before `σ` stays (`pass_old`); a passage from a time after `σ`
is translated together with its interval (`pass_rigid`). Two times change their order iff they lie in different blocks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M2

open MoT.Lev MoT.Pf.S27_F1

variable {N : ℕ} {h : ℝ} {z : ℝ≥0 → ℝ} {σ : ℝ≥0}
variable (hz : IsCadlag z) (hw : Reg (aft z σ)) (hh : 0 < h)
include hz hw hh

theorem low_blk {k : ℕ} {u : ℝ≥0} (hu : u ≤ tk h (aft z σ) k) : z σ - k * h ≤ z (σ + u) := by
  have h1 : -(k * h) ≤ aft z σ u := by
    rcases hu.eq_or_lt with rfl | hlt
    · exact (tk_val hw hh k).ge
    · exact (tk_pass hw k).low u zero_le hlt
  rw [aft_eq hz] at h1
  linarith

theorem val_blk (k : ℕ) : z (σ + tk h (aft z σ) k) = z σ - k * h := by
  have h1 := tk_val hw hh k
  rw [aft_eq hz] at h1
  linarith

omit hh in
/-- The path goes below the level `k h` at once after its passage. -/
theorem dip_old (k : ℕ) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ u, tk h (aft z σ) k ≤ u ∧ u < tk h (aft z σ) k + δ ∧ z (σ + u) < z σ - k * h := by
  obtain ⟨u, h1, h2, h3⟩ := (tk_pass hw k).dips δ hδ
  rw [aft_eq hz] at h3
  exact ⟨u, h1, h2, by linarith⟩

/-- The new path has the same lower bound on the whole interval. -/
theorem low_new {k : ℕ} (hk : k ≤ N) {t : ℝ≥0} (h1 : σ ≤ t) (h2 : t < σ + (tk h (aft z σ) N - tk h (aft z σ) k)) :
    z σ - (N - k) * h ≤ stp N h z σ t := by
  have hm := (tk_strict hw hh).monotone
  have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk
  obtain ⟨v, rfl⟩ := exists_add_of_le h1
  have h3 : v < tk h (aft z σ) N - tk h (aft z σ) k := lt_of_add_lt_add_left h2
  rcases eq_zero_or_pos v with rfl | hv
  · rw [add_zero, stp_self hz]
    have : 0 ≤ ((N : ℝ) - k) * h := mul_nonneg (by linarith) hh.le
    linarith
  · obtain ⟨j, hj, u, h4, h5, rfl⟩ := exists_preimage hm (tk_zero hw) hv (h3.le.trans tsub_le_self)
    have h6 : k ≤ j := by
      by_contra hkj
      have h7 := (swp_mem hm hj h4 h5).1
      exact absurd (h7.trans h3) (not_lt.2 (tsub_le_tsub_left (hm (by omega : j + 1 ≤ k)) _))
    have h7 := stp_blk hz hw hh hj h4 h5
    rw [tmap_add] at h7
    have h8 := low_blk hz hw hh h5
    have h9 : ((k : ℝ)) * h ≤ j * h := mul_le_mul_of_nonneg_right (by exact_mod_cast h6) hh.le
    rw [h7]
    push_cast at h8
    nlinarith

/-- The new path goes below its levels at once after the ends of the blocks. -/
theorem dip_new (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    Dips (stp N h z σ) (σ + (tk h (aft z σ) N - tk h (aft z σ) k)) (z σ - (N - k) * h) := by
  have hs := tk_strict hw hh
  intro δ hδ
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · obtain ⟨u, h1, h2, h3⟩ := dip_old hz hw (h := h) N hδ
    refine ⟨σ + u, ?_, ?_, ?_⟩
    · rw [tk_zero hw, tsub_zero]; gcongr
    · rw [tk_zero hw, tsub_zero, add_assoc]; gcongr
    · rw [stp_after hz hw hh hN h1]; simpa using h3
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hlt : tk h (aft z σ) j < tk h (aft z σ) (j + 1) := hs j.lt_succ_self
    have h0 : 0 < min δ (tk h (aft z σ) (j + 1) - tk h (aft z σ) j) := lt_min hδ (tsub_pos_of_lt hlt)
    obtain ⟨u, h1, h2, h3⟩ := dip_old hz hw (h := h) j h0
    have h4 : tk h (aft z σ) j < u := h1.lt_of_ne (by
      rintro rfl
      rw [val_blk hz hw hh] at h3
      exact lt_irrefl _ h3)
    have h5 : u ≤ tk h (aft z σ) (j + 1) := h2.le.trans (by
      calc _ ≤ tk h (aft z σ) j + (tk h (aft z σ) (j + 1) - tk h (aft z σ) j) := by gcongr; exact min_le_right _ _
        _ = _ := add_tsub_cancel_of_le hlt.le)
    have h6 : u - tk h (aft z σ) j < δ := by
      rw [tsub_lt_iff_left h4.le]
      exact h2.trans_le (by gcongr; exact min_le_left _ _)
    refine ⟨tmap N h z σ (σ + u), ?_, ?_, ?_⟩
    · rw [tmap_add, swp_blk hs.monotone (by omega) h4 h5]
      gcongr
      exact le_self_add
    · rw [tmap_add, swp_blk hs.monotone (by omega) h4 h5, add_assoc]
      gcongr
    · rw [stp_blk hz hw hh (by omega) h4 h5]
      push_cast
      nlinarith

/-- **At `σ` the passages are the old ones read backwards.** -/
theorem pass_new (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    IsPass (stp N h z σ) σ (z σ - (N - k) * h) (σ + (tk h (aft z σ) N - tk h (aft z σ) k)) :=
  ⟨le_self_add, fun _ h1 h2 => low_new hz hw hh hk h1 h2, dip_new hz hw hh hN hk⟩

/-- **Passages which begin before `σ` stay**, if `σ` is a jump of size `N h`. -/
theorem pass_old (hN : 1 ≤ N) (hj : N * h = jump z σ) {ρ τ : ℝ≥0} {v : ℝ} (hρ : ρ < σ) (H : IsPass z ρ v τ) :
    IsPass (stp N h z σ) ρ v τ := by
  rcases lt_or_ge τ σ with h1 | h1
  · exact H.congr (fun t ht => stp_before ht) h1
  have h2 : v ≤ z σ - N * h := by
    have := le_leftLim hz hρ fun s hs hs' => H.low s hs (hs'.trans_le h1)
    rw [hj, jump]; linarith
  have h3 : σ + tk h (aft z σ) N ≤ τ := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨t, h4, h5, h6⟩ := H.dips _ (tsub_pos_of_lt hlt)
    rw [add_tsub_cancel_of_le hlt.le] at h5
    obtain ⟨u, rfl⟩ := exists_add_of_le (h1.trans h4)
    have := low_blk hz hw hh (lt_of_add_lt_add_left h5).le
    linarith
  have h4 : ∀ t, σ + tk h (aft z σ) N ≤ t → stp N h z σ t = z t := fun t ht => by
    obtain ⟨u, rfl⟩ := exists_add_of_le (le_self_add.trans ht)
    exact stp_after hz hw hh hN (le_of_add_le_add_left ht)
  refine ⟨H.le, fun t h5 h6 => ?_, fun δ hδ => ?_⟩
  · rcases lt_or_ge t σ with h7 | h7
    · rw [stp_before h7]; exact H.low t h5 h6
    rcases lt_or_ge t (σ + tk h (aft z σ) N) with h8 | h8
    · have := low_new hz hw hh (N := N) (k := 0) (Nat.zero_le _) h7 (by rwa [tk_zero hw, tsub_zero])
      simp only [Nat.cast_zero, sub_zero] at this
      exact h2.trans this
    · rw [h4 t h8]; exact H.low t h5 h6
  · obtain ⟨t, h5, h6, h7⟩ := H.dips δ hδ
    exact ⟨t, h5, h6, by rwa [h4 t (h3.trans h5)]⟩

/-- **A passage from a time after `σ` is translated**, together with the whole interval, if its level is at least the infimum before. -/
theorem pass_rigid (hN : 1 ≤ N) (hup : ∀ t, 0 ≤ jump z t) {ρ τ : ℝ≥0} {v : ℝ} (hρ : σ < ρ) (H : IsPass z ρ v τ) (hv : v ≤ z ρ)
    (hl : ∀ m : ℝ, (∀ t, σ ≤ t → t < ρ → m ≤ z t) → m ≤ v) :
    (∀ u, ρ ≤ u → u ≤ τ → tmap N h z σ u = tmap N h z σ ρ + (u - ρ) ∧
      stp N h z σ (tmap N h z σ u) = z u + (stp N h z σ (tmap N h z σ ρ) - z ρ)) ∧
    IsPass (stp N h z σ) (tmap N h z σ ρ) (v + (stp N h z σ (tmap N h z σ ρ) - z ρ)) (tmap N h z σ ρ + (τ - ρ)) := by
  have hs := tk_strict hw hh
  obtain ⟨r, rfl⟩ := exists_add_of_le hρ.le
  have hr : 0 < r := by simpa using hρ
  obtain ⟨c, rfl⟩ := exists_add_of_le H.le
  have hcs : σ + r + c - (σ + r) = c := add_tsub_cancel_left _ _
  rcases lt_or_ge (tk h (aft z σ) N) r with h1 | h1
  · -- after the last block
    have e1 : ∀ x, tmap N h z σ (σ + r + x) = σ + r + x := fun x => by
      rw [add_assoc]; exact tmap_after hw hh (h1.trans_le le_self_add)
    have e2 : ∀ x, stp N h z σ (σ + r + x) = z (σ + r + x) := fun x => by
      rw [add_assoc]; exact stp_after hz hw hh hN (h1.le.trans le_self_add)
    have e3 := e1 0
    have e4 := e2 0
    rw [add_zero] at e3 e4
    rw [e3, e4, hcs, sub_self, add_zero]
    refine ⟨fun u h2 _ => ?_, H.le, fun t h2 h3 => ?_, fun δ hδ => ?_⟩
    · obtain ⟨x, rfl⟩ := exists_add_of_le h2
      rw [e1, e2, add_tsub_cancel_left, add_zero]
      exact ⟨rfl, rfl⟩
    · obtain ⟨x, rfl⟩ := exists_add_of_le h2
      rw [e2]; exact H.low _ h2 h3
    · obtain ⟨t, h2, h3, h4⟩ := H.dips δ hδ
      obtain ⟨x, rfl⟩ := exists_add_of_le (H.le.trans h2)
      exact ⟨_, h2, h3, by rwa [e2]⟩
  · obtain ⟨k, hk, h2, h3⟩ := exists_blk (tk_zero hw) hr h1
    have hvk : z σ - (k + 1 : ℕ) * h ≤ v := hl _ fun t h4 h5 => by
      obtain ⟨u, rfl⟩ := exists_add_of_le h4
      exact low_blk hz hw hh ((lt_of_add_lt_add_left h5).le.trans h3)
    -- the passage lies in the same block
    have h4 : r + c ≤ tk h (aft z σ) (k + 1) := by
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨u, h5, h6, h7⟩ := dip_old hz hw (h := h) (k + 1) (tsub_pos_of_lt hlt)
      rw [add_tsub_cancel_of_le hlt.le] at h6
      have := H.low (σ + u) (by gcongr; exact h3.trans h5) (by rw [add_assoc]; gcongr)
      linarith
    have e1 : ∀ x, r + x ≤ tk h (aft z σ) (k + 1) → tmap N h z σ (σ + r + x) = tmap N h z σ (σ + r) + x := fun x hx => by
      rw [add_assoc, tmap_rigid hw hh hk h2 le_self_add hx, add_tsub_cancel_left]
    have e0 : stp N h z σ (tmap N h z σ (σ + r)) - z (σ + r) = (2 * k + 1 - N) * h := by
      rw [stp_blk hz hw hh hk h2 h3]; ring
    have e2 : ∀ x, r + x ≤ tk h (aft z σ) (k + 1) →
        stp N h z σ (tmap N h z σ (σ + r) + x) = z (σ + r + x) + (2 * k + 1 - N) * h := fun x hx => by
      rw [← e1 x hx, add_assoc]
      exact stp_blk hz hw hh hk (h2.trans_le le_self_add) hx
    rw [e0, hcs]
    refine ⟨fun u h5 h6 => ?_, le_self_add, fun t h5 h6 => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := exists_add_of_le h5
      have hx : r + x ≤ tk h (aft z σ) (k + 1) := (by gcongr; exact le_of_add_le_add_left h6 : r + x ≤ r + c).trans h4
      rw [e1 x hx, e2 x hx, add_tsub_cancel_left]
      exact ⟨rfl, rfl⟩
    · obtain ⟨x, rfl⟩ := exists_add_of_le h5
      have hx : x < c := lt_of_add_lt_add_left h6
      rw [e2 x ((by gcongr : r + x ≤ r + c).trans h4)]
      have := H.low (σ + r + x) le_self_add (by gcongr)
      linarith
    · rcases h4.eq_or_lt with h5 | h5
      · -- the passage is at the end of the block
        have h6 := H.val hz hup hv
        rw [add_assoc, h5, val_blk hz hw hh] at h6
        have h7 := dip_new hz hw hh hN (k := k) hk.le
        have h8 : tmap N h z σ (σ + r) + c = σ + (tk h (aft z σ) N - tk h (aft z σ) k) := by
          rw [← e1 c h4, add_assoc, h5, tmap_add, swp_blk hs.monotone hk (hs k.lt_succ_self) le_rfl]
          congr 1
          exact tsub_add_tsub_cancel (hs.monotone (by omega)) (hs.monotone k.le_succ)
        rw [h8, ← h6]
        convert h7 using 1
        push_cast; ring
      · intro δ hδ
        obtain ⟨t, h6, h7, h8⟩ := H.dips (min δ (tk h (aft z σ) (k + 1) - (r + c))) (lt_min hδ (tsub_pos_of_lt h5))
        obtain ⟨x, rfl⟩ := exists_add_of_le h6
        have hx : x < min δ (tk h (aft z σ) (k + 1) - (r + c)) := lt_of_add_lt_add_left h7
        have hx' : r + (c + x) ≤ tk h (aft z σ) (k + 1) := by
          rw [← add_assoc]
          exact (add_le_add_right (hx.le.trans (min_le_right _ _)) _).trans (add_tsub_cancel_of_le h5.le).le
        refine ⟨tmap N h z σ (σ + r) + c + x, le_self_add, add_lt_add_right (hx.trans_le (min_le_left _ _)) _, ?_⟩
        rw [add_assoc (tmap N h z σ (σ + r)), e2 _ hx', ← add_assoc (σ + r)]
        linarith

/-! ## Order -/

omit hz in
theorem tmap_lt_of_blk {j k : ℕ} (hjk : j < k) (hk : k < N) {u v : ℝ≥0} (h1 : tk h (aft z σ) j < u) (h2 : u ≤ tk h (aft z σ) (j + 1))
    (h3 : tk h (aft z σ) k < v) (h4 : v ≤ tk h (aft z σ) (k + 1)) : tmap N h z σ (σ + v) < tmap N h z σ (σ + u) := by
  rw [tmap_add, tmap_add]
  exact add_lt_add_right (swp_lt_of_blk (tk_strict hw hh).monotone hjk hk h1 h2 h3 h4) _

omit hz in
theorem tmap_lt_of_same {k : ℕ} (hk : k < N) {u v : ℝ≥0} (h1 : tk h (aft z σ) k < u) (h2 : v ≤ tk h (aft z σ) (k + 1)) (huv : u < v) :
    tmap N h z σ (σ + u) < tmap N h z σ (σ + v) := by
  rw [tmap_add, tmap_add]
  exact add_lt_add_right (swp_lt_of_same (tk_strict hw hh).monotone hk h1 h2 huv) _

omit hz in
/-- Outside of the interval nothing changes its order. -/
theorem tmap_lt_of_out {s t : ℝ≥0} (hst : s < t) (ho : s ≤ σ ∨ σ + tk h (aft z σ) N < t) : tmap N h z σ s < tmap N h z σ t := by
  have hm := (tk_strict hw hh).monotone
  rcases lt_or_ge t σ with h1 | h1
  · rwa [tmap_before h1, tmap_before (hst.trans h1)]
  obtain ⟨v, rfl⟩ := exists_add_of_le h1
  rcases lt_or_ge s σ with h2 | h2
  · rw [tmap_before h2, tmap_add]; exact h2.trans_le le_self_add
  obtain ⟨u, rfl⟩ := exists_add_of_le h2
  have huv : u < v := lt_of_add_lt_add_left hst
  rcases ho with h3 | h3
  · have : u = 0 := by simpa using h3
    rw [this, tmap_add, tmap_add, swp_zero]
    exact add_lt_add_right (swp_pos hm (tk_zero hw) (zero_le.trans_lt huv)) _
  · have h4 : tk h (aft z σ) N < v := lt_of_add_lt_add_left h3
    rw [tmap_after hw hh h4, tmap_add]
    refine add_lt_add_right ?_ _
    rcases lt_or_ge (tk h (aft z σ) N) u with h5 | h5
    · rwa [swp_after hm (tk_zero hw) h5]
    · exact (swp_le hm (tk_zero hw) h5).trans_lt h4

end MoT.S33M2
