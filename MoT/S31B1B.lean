import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N9_3_OneLaunch
import MoT.LevConeDef
import MoT.Pf.S02_B6b

/-!
# Piece 31.B1, part B: records and ancestor-free times after a restart (deterministic)

`z` is a path, `after z s` the path `z(s + ·) - z(s)`. After a time `σ` which is a record seen from `s`, the ancestor-free times and the records seen
from `s` do not depend on `s` (`free_iff`, `record_iff`). So the gaps after `σ` are the same (`gap_iff`), and two gap clocks differ by a constant
(`clock_add`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace MoT.S31B1

open MoT.Lev

variable {z : ℝ≥0 → ℝ × ℝ}

/-- The increments of a path after the time `s`. -/
def after (z : ℝ≥0 → ℝ × ℝ) (s u : ℝ≥0) : ℝ × ℝ := z (s + u) - z s

theorem isAnc_after {s a b : ℝ≥0} : IsAnc (after z s) a b ↔ IsAnc z (s + a) (s + b) := by
  unfold IsAnc after
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by gcongr, fun r hr => ?_⟩
    have h3 : s + (r - s) = r := add_tsub_cancel_of_le (le_self_add.trans hr.1.le)
    have := h2 (r - s) ⟨lt_tsub_iff_left.2 hr.1, tsub_le_iff_left.2 hr.2⟩
    rw [h3] at this
    simpa using this
  · rintro ⟨h1, h2⟩
    refine ⟨lt_of_add_lt_add_left h1, fun r hr => ?_⟩
    have := h2 (s + r) ⟨by gcongr; exact hr.1, by gcongr; exact hr.2⟩
    simpa using this

/-- `t` has no ancestor from the time `σ` on. -/
def Free (z : ℝ≥0 → ℝ × ℝ) (σ t : ℝ≥0) : Prop := ∀ r, σ ≤ r → ¬ IsAnc z r t

/-- `t` is a simultaneous minimum from the time `σ` on. -/
def Low (z : ℝ≥0 → ℝ × ℝ) (σ t : ℝ≥0) : Prop := ∀ r, σ ≤ r → r ≤ t → (z t).1 ≤ (z r).1 ∧ (z t).2 ≤ (z r).2

/-- `σ` is a time of `z` at which every time from `s` on has been undercut: `Low z s σ`. Then the ancestor-free times after `σ`, seen from `s`. -/
theorem free_iff {s u v : ℝ≥0} (hu : u ∈ simMin (after z s)) (h0 : 0 < u) (huv : u ≤ v) :
    v ∈ ancFree (after z s) ↔ Free z (s + u) (s + v) := by
  constructor
  · intro h r hr ha
    have h2 : s + (r - s) = r := add_tsub_cancel_of_le (le_self_add.trans hr)
    refine h (r - s) (h0.trans_le (le_tsub_of_add_le_left hr)) (isAnc_after.2 (by rwa [h2]))
  · intro h r hr ha
    rcases le_or_gt u r with h1 | h1
    · exact h (s + r) (by gcongr) (isAnc_after.1 ha)
    · exact absurd (ha.2 u ⟨h1, huv⟩).1 (not_lt.2 (hu r h1.le).1)

theorem record_iff {s u v : ℝ≥0} (hu : u ∈ simMin (after z s)) (huv : u ≤ v) : v ∈ simMin (after z s) ↔ Low z (s + u) (s + v) := by
  constructor
  · intro h r hr hrt
    have h2 : s + (r - s) = r := add_tsub_cancel_of_le (le_self_add.trans hr)
    have := h (r - s) (tsub_le_iff_left.2 hrt)
    simpa [after, h2] using this
  · intro h r hr
    rcases le_or_gt u r with h1 | h1
    · have := h (s + r) (by gcongr) (by gcongr)
      simpa [after] using this
    · have h2 := h (s + u) le_rfl (by gcongr)
      have h3 := hu r h1.le
      simp only [after, Prod.fst_sub, Prod.snd_sub, sub_le_sub_iff_right] at h3 ⊢
      exact ⟨h2.1.trans h3.1, h2.2.trans h3.2⟩

/-- From an ancestor-free time `t₀` on, after a record `u` seen from `t₀`, also the ancestor-free times of `z` itself. -/
theorem free_iff_zero {s u v : ℝ≥0} (hs : s ∈ ancFree z) (hu : u ∈ simMin (after z s)) (h0 : 0 < u) (huv : u ≤ v) :
    s + v ∈ ancFree z ↔ Free z (s + u) (s + v) := by
  constructor
  · intro h r hr ha
    exact h r ((add_pos_of_nonneg_of_pos zero_le h0).trans_le hr) ha
  · intro h r hr ha
    rcases le_or_gt (s + u) r with h1 | h1
    · exact h r h1 ha
    rcases lt_or_ge r s with h2 | h2
    · exact hs r hr ⟨h2, fun q hq => ha.2 q ⟨hq.1, hq.2.trans le_self_add⟩⟩
    · have h3 : s + (r - s) = r := add_tsub_cancel_of_le h2
      have h4 := hu (r - s) (tsub_le_iff_left.2 h1.le)
      have h5 := ha.2 (s + u) ⟨h1, by gcongr⟩
      simp only [after, h3, Prod.fst_sub, Prod.snd_sub, sub_le_sub_iff_right] at h4
      exact absurd h5.1 (not_lt.2 h4.1)

/-! ## Two closed sets which agree after a common point -/

/-- `F` seen from `s` and `F'` seen from `s'` have the common point `σ`, and agree after it. -/
structure Agree (F F' : Set ℝ≥0) (s s' σ : ℝ≥0) : Prop where
  le : s ≤ σ
  le' : s' ≤ σ
  mem : σ - s ∈ F
  mem' : σ - s' ∈ F'
  iff : ∀ t, σ ≤ t → (t - s ∈ F ↔ t - s' ∈ F')

variable {F F' : Set ℝ≥0} {s s' σ : ℝ≥0}

theorem Agree.symm (h : Agree F F' s s' σ) : Agree F' F s' s σ := ⟨h.le', h.le, h.mem', h.mem, fun t ht => (h.iff t ht).symm⟩

/-- Gaps after the common point. -/
theorem Agree.gap (h : Agree F F' s s' σ) {a b : ℝ≥0} (ha : σ ≤ a) (hb : σ ≤ b) (H : IsGap F (a - s) (b - s)) : IsGap F' (a - s') (b - s') := by
  have h1 : a < b := lt_of_tsub_lt_tsub_right H.lt
  have ha' := h.le'.trans ha
  refine ⟨tsub_lt_tsub_right_of_le ha' h1, (h.iff a ha).1 H.left, (h.iff b hb).1 H.right, fun t ht h2 => ?_⟩
  have h3 : a < s' + t := by have := ht.1; rwa [tsub_lt_iff_left ha'] at this
  have h4 : s' + t < b := lt_tsub_iff_left.1 ht.2
  have h5 : s' + t - s' = t := add_tsub_cancel_left _ _
  refine H.empty (s' + t - s) ⟨tsub_lt_tsub_right_of_le (h.le.trans ha) h3, tsub_lt_tsub_right_of_le ((h.le.trans ha).trans h3.le) h4⟩ ?_
  exact (h.iff _ (ha.trans h3.le)).2 (by rwa [h5])

theorem Agree.shift (h : Agree F F' s s' σ) : shiftSet F (σ - s) = shiftSet F' (σ - s') := by
  ext t
  have h1 : σ + t - s = σ - s + t := tsub_add_eq_add_tsub h.le |>.symm
  have h2 : σ + t - s' = σ - s' + t := tsub_add_eq_add_tsub h.le' |>.symm
  have := h.iff (σ + t) le_self_add
  rwa [h1, h2] at this

/-! ## Clocks -/

variable {β : ℝ} {l l' : ℝ≥0 → ℝ≥0}

theorem gapClock_unique {G : Set ℝ≥0} (h : GapClock β G l) (h' : GapClock β G l') : l = l' := funext fun t =>
  NNReal.coe_injective (tendsto_nhds_unique (Pf.S02_B6b.GapClock.at h t) (Pf.S02_B6b.GapClock.at h' t))

/-- After the common point two gap clocks have the same increments. -/
theorem Agree.clock (A : Agree F F' s s' σ) (h : GapClock β F l) (hl : Monotone l) (h' : GapClock β F' l') (hl' : Monotone l') :
    (fun t => l (σ - s + t) - l (σ - s)) = fun t => l' (σ - s' + t) - l' (σ - s') := by
  have h1 := Pf.S02_B6b.gapClock_shift h hl A.mem
  have h2 := Pf.S02_B6b.gapClock_shift h' hl' A.mem'
  rw [← A.shift] at h2
  exact gapClock_unique h1 h2

/-- The inverse clock after a point `a`. -/
theorem invR_split (hl : Monotone l) (ht : Tendsto l atTop atTop) {a w : ℝ≥0} (hw : l a ≤ w) :
    invR l w = a + invR (fun t => l (a + t) - l a) (w - l a) := by
  have e : ∀ t, w - l a < l (a + t) - l a ↔ w < l (a + t) := fun t => tsub_lt_tsub_iff_right hw
  obtain ⟨q, hq⟩ := (ht.eventually_gt_atTop w).exists
  have hge : ∀ t, w < l t → a ≤ t := fun t h => (hl.reflect_lt (hw.trans_lt h)).le
  refine le_antisymm ?_ ?_
  · rw [← tsub_le_iff_left]
    refine le_csInf ⟨q - a, ?_⟩ fun t h => ?_
    · show w - l a < l (a + (q - a)) - l a
      rw [e, add_tsub_cancel_of_le (hge q hq)]; exact hq
    · rw [tsub_le_iff_left]; exact csInf_le (OrderBot.bddBelow _) ((e t).1 h)
  · refine le_csInf ⟨q, hq⟩ fun t h => ?_
    have h1 : a + (t - a) = t := add_tsub_cancel_of_le (hge t h)
    rw [← h1]
    gcongr
    refine csInf_le (OrderBot.bddBelow _) ((e _).2 ?_)
    rw [h1]; exact h

theorem invL_split (hl : Monotone l) (ht : Tendsto l atTop atTop) {a w : ℝ≥0} (hw : l a < w) :
    invL l w = a + invL (fun t => l (a + t) - l a) (w - l a) := by
  have e : ∀ t, w - l a ≤ l (a + t) - l a ↔ w ≤ l (a + t) := fun t =>
    ⟨fun h => by
      have := (lt_tsub_iff_right.1 ((tsub_pos_of_lt hw).trans_le h))
      rw [zero_add] at this
      exact (tsub_le_tsub_iff_right this.le).1 h, fun h => tsub_le_tsub_right h _⟩
  obtain ⟨q, hq⟩ := (ht.eventually_ge_atTop w).exists
  have hge : ∀ t, w ≤ l t → a ≤ t := fun t h => (hl.reflect_lt (hw.trans_le h)).le
  refine le_antisymm ?_ ?_
  · rw [← tsub_le_iff_left]
    refine le_csInf ⟨q - a, ?_⟩ fun t h => ?_
    · show w - l a ≤ l (a + (q - a)) - l a
      rw [e, add_tsub_cancel_of_le (hge q hq)]; exact hq
    · rw [tsub_le_iff_left]; exact csInf_le (OrderBot.bddBelow _) ((e t).1 h)
  · refine le_csInf ⟨q, hq⟩ fun t h => ?_
    have h1 : a + (t - a) = t := add_tsub_cancel_of_le (hge t h)
    rw [← h1]
    gcongr
    refine csInf_le (OrderBot.bddBelow _) ((e _).2 ?_)
    rw [h1]; exact h

/-- **The inverse clocks after the common point**: the time `w` of the first is the time `w - l + l'` of the second. -/
theorem Agree.invR (A : Agree F F' s s' σ) (h : GapClock β F l) (hc : IsClock F l) (h' : GapClock β F' l') (hc' : IsClock F' l') {w : ℝ≥0}
    (hw : l (σ - s) ≤ w) : s + invR l w = s' + invR l' (w - l (σ - s) + l' (σ - s')) := by
  rw [invR_split hc.mono hc.top hw, invR_split hc'.mono hc'.top (le_add_self : l' (σ - s') ≤ _), add_tsub_cancel_right, ← add_assoc, ← add_assoc,
    add_tsub_cancel_of_le A.le, add_tsub_cancel_of_le A.le', A.clock h hc.mono h' hc'.mono]

theorem Agree.invL (A : Agree F F' s s' σ) (h : GapClock β F l) (hc : IsClock F l) (h' : GapClock β F' l') (hc' : IsClock F' l') {w : ℝ≥0}
    (hw : l (σ - s) < w) : s + invL l w = s' + invL l' (w - l (σ - s) + l' (σ - s')) := by
  rw [invL_split hc.mono hc.top hw, invL_split hc'.mono hc'.top (lt_add_of_pos_left _ (tsub_pos_of_lt hw)), add_tsub_cancel_right, ← add_assoc,
    ← add_assoc, add_tsub_cancel_of_le A.le, add_tsub_cancel_of_le A.le', A.clock h hc.mono h' hc'.mono]

/-- The record `u` seen from `s` makes the two seen paths agree, ancestor-free times. -/
theorem agree_free {s s' σ : ℝ≥0} (hs : s < σ) (hs' : s' < σ) (h : σ - s ∈ simMin (after z s)) (h' : σ - s' ∈ simMin (after z s')) :
    Agree (ancFree (after z s)) (ancFree (after z s')) s s' σ := by
  have key : ∀ {s : ℝ≥0}, s < σ → σ - s ∈ simMin (after z s) → ∀ t, σ ≤ t → (t - s ∈ ancFree (after z s) ↔ Free z σ t) := fun {s} hs h t ht => by
    have := free_iff h (tsub_pos_of_lt hs) (tsub_le_tsub_right ht s)
    rwa [add_tsub_cancel_of_le hs.le, add_tsub_cancel_of_le (hs.le.trans ht)] at this
  have hσ : Free z σ σ := fun r hr ha => absurd ha.1 (not_lt.2 hr)
  exact ⟨hs.le, hs'.le, (key hs h σ le_rfl).2 hσ, (key hs' h' σ le_rfl).2 hσ, fun t ht => (key hs h t ht).trans (key hs' h' t ht).symm⟩

theorem agree_record {s s' σ : ℝ≥0} (hs : s ≤ σ) (hs' : s' ≤ σ) (h : σ - s ∈ simMin (after z s)) (h' : σ - s' ∈ simMin (after z s')) :
    Agree (simMin (after z s)) (simMin (after z s')) s s' σ := by
  have key : ∀ {s : ℝ≥0}, s ≤ σ → σ - s ∈ simMin (after z s) → ∀ t, σ ≤ t → (t - s ∈ simMin (after z s) ↔ Low z σ t) := fun {s} hs h t ht => by
    have := record_iff h (tsub_le_tsub_right ht s)
    rwa [add_tsub_cancel_of_le hs, add_tsub_cancel_of_le (hs.trans ht)] at this
  exact ⟨hs, hs', h, h', fun t ht => (key hs h t ht).trans (key hs' h' t ht).symm⟩

/-- A record seen from `s` is one seen from any later time. -/
theorem record_later {s s' σ : ℝ≥0} (hs : s ≤ s') (hs' : s' ≤ σ) (h : σ - s ∈ simMin (after z s)) : σ - s' ∈ simMin (after z s') := by
  intro r hr
  have h1 : s + (s' + r - s) = s' + r := add_tsub_cancel_of_le (hs.trans le_self_add)
  have := h (s' + r - s) (tsub_le_tsub_right (by rw [← add_tsub_cancel_of_le hs']; gcongr) s)
  simpa [after, h1, add_tsub_cancel_of_le hs', add_tsub_cancel_of_le (hs.trans hs')] using this

/-- **The restart at an ancestor-free time** at which records accumulate. -/
theorem free_restart {s : ℝ≥0} (hs : s ∈ ancFree z) (hr : ∀ ε : ℝ≥0, 0 < ε → ∃ u ∈ simMin (after z s), 0 < u ∧ u < ε) :
    shiftSet (ancFree z) s = ancFree (after z s) := by
  ext t
  rcases (zero_le : 0 ≤ t).eq_or_lt with rfl | ht
  · refine iff_of_true (by show s + 0 ∈ ancFree z; rwa [add_zero]) fun r h0 (ha : IsAnc _ r 0) => absurd ha.1 (not_lt.2 h0.le)
  · obtain ⟨u, hu, h0, hut⟩ := hr t ht
    exact (free_iff_zero hs hu h0 hut.le).trans (free_iff hu h0 hut.le).symm

end MoT.S31B1
