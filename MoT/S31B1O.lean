import MoT.Pf.S02_C5
import MoT.S31B1M
import MoT.SGAP

/-!
# Piece 31.B1, part O: the jumps of the forests (deterministic)

`left_path`: the left limit of the path. `one_side`: over a gap of the ancestor-free set only one coordinate moves. `jump_inside`: at the time of the
jump of a disk of a bead the contour is strictly inside the bead, since no jump starts from the infimum. `Agree.shifted`: the times of two halves.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B1

open MoT.Sfc (coord)
open MoT.For MoT.Lev MoT.Sk28 MoT.Pf.S02_B6b

variable {γ : ℝ} {κ : ℝ≥0} {F : Set ℝ≥0} {l : ℝ≥0 → ℝ≥0} {z : ℝ≥0 → ℝ × ℝ} {m : RawChain (Dec hWin 1)} {φ : Side → Pos → Pos} {k : ℕ} {g d v : ℝ≥0}
  {s : Side}

theorem coord_cont (s : Side) : Continuous (coord s) := by
  cases s
  · exact continuous_fst
  · exact continuous_snd

theorem coord_sub (s : Side) (a b : ℝ × ℝ) : coord s (a - b) = coord s a - coord s b := by cases s <;> rfl

theorem tendsto_invR (hl : IsClock F l) (hκ : 0 < κ) : Tendsto (fun w => invR l (κ * w)) (𝓝[<] v) (𝓝 (invL l (κ * v))) := by
  have hc : Tendsto (fun w => κ * w) (𝓝[<] v) (𝓝 (κ * v)) := ((continuous_const_mul κ).tendsto v).mono_left nhdsWithin_le_nhds
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have h1 : l b < κ * v := not_le.1 fun h => not_lt.2 ((invL_le_iff hl _ _).2 h) hb
    filter_upwards [hc.eventually (lt_mem_nhds h1)] with w hw
    exact not_le.1 fun h => not_lt.2 (by have := hl.mono h; rwa [l_invR hl] at this) hw
  · filter_upwards [self_mem_nhdsWithin] with w hw
    refine lt_of_le_of_lt (csInf_le (OrderBot.bddBelow _) ?_) hb
    show κ * w < l (invL l (κ * v))
    rw [l_invL hl]; exact mul_lt_mul_of_pos_left hw hκ

theorem left_path (hz : Continuous z) (hl : IsClock F l) (hκ : 0 < κ) (hv : 0 < v) {x : ℝ≥0 → ℝ} (hx : ∀ v, x v = coord s (z (invR l (κ * v)))) :
    Function.leftLim x v = coord s (z (invL l (κ * v))) := by
  rw [show x = fun v => coord s (z (invR l (κ * v))) from funext hx]
  have : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hv⟩
  exact leftLim_eq_of_tendsto ((((coord_cont s).comp hz).tendsto _).comp (tendsto_invR hl hκ))

/-- A jump of the path is the increment of the coordinate over a gap. -/
theorem jump_gap (hz : Continuous z) (hl : IsClock (ancFree z) l) (hκ : 0 < κ) {x : ℝ≥0 → ℝ} (hx : ∀ v, x v = coord s (z (invR l (κ * v))))
    (hv : v ∈ Lev.jumps x) : coord s (z (invL l (κ * v))) < coord s (z (invR l (κ * v))) ∧ IsGap (ancFree z) (invL l (κ * v)) (invR l (κ * v)) ∧ 0 < v := by
  have hj : 0 < Lev.jump x v := hv
  have h0 : 0 < v := S32L6C.pos_of_jump hj.ne'
  have h1 : coord s (z (invL l (κ * v))) < coord s (z (invR l (κ * v))) := by
    unfold Lev.jump at hj
    rw [left_path hz hl hκ h0 hx, hx] at hj; linarith
  have h2 : invL l (κ * v) < invR l (κ * v) := lt_of_le_of_ne (invL_le_invR hl _) fun e => by rw [e] at h1; exact lt_irrefl _ h1
  exact ⟨h1, (MoT.SGAP.isGap_iff hl (fun r hr ha => absurd ha.1 (not_lt.2 zero_le)) _ _).2 ⟨by rw [l_invR hl]; exact h2, by rw [l_invR hl], by rw [l_invR hl]⟩, h0⟩

/-- Over a gap only one coordinate moves. -/
theorem one_side (hz : Continuous z) (hF : ¬ BddAbove (ancFree z)) {a b : ℝ≥0} (h : IsGap (ancFree z) a b) (ha : 0 < a) {s s' : Side}
    (h1 : coord s (z a) < coord s (z b)) (h2 : coord s' (z a) < coord s' (z b)) : s = s' := by
  obtain ⟨q, hq⟩ := exists_between h.lt
  obtain ⟨-, -, -, -, -, h3⟩ := Pf.S02_C5.gap_facts hz hF h ha hq
  cases s <;> cases s'
  · rfl
  · change (z a).1 < (z b).1 at h1; change (z a).2 < (z b).2 at h2
    rcases h3 with h3 | h3 <;> linarith
  · change (z a).2 < (z b).2 at h1; change (z a).1 < (z b).1 at h2
    rcases h3 with h3 | h3 <;> linarith
  · rfl

/-- **At the jump of one of its disks the contour is strictly inside the bead.** -/
theorem jump_inside (hκ : 0 < κ) (hz : Continuous z) (L : Laid γ κ z l m φ) (hP : ∀ s v, (forestsOf γ m s).path v = coord s (z (invR l (κ * v))))
    (hk : (m k).isSome) (b : BeadOf γ z (fun v => invR l (κ * v)) m φ k g d) {c : Curve} {θ : ℝ≥0 → ℝ}
    (H : Run (spot γ (forestsOf γ m) φ k) c θ) {U : Region} {G : SphereMap} (J : Jm γ m (forestsOf γ m) φ s v k U G) : θ v ∈ Ioo (0 : ℝ) 1 := by
  -- times just after `v` at which the contour is inside
  have hnear : ∀ t, v < t → ∃ w, v ≤ w ∧ w < t ∧ θ w ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    obtain ⟨x, hx, -, -, h1, h2, h3⟩ := good_height L.weld L.fair J ht J.jump
    have hx' : x ∈ Icc 0 (Lev.jump (forestsOf γ m s).path v) := ⟨hx.1.le, hx.2.le⟩
    rw [← J.spot hx'] at h2 h3
    exact ⟨_, (S33J1.pass (L.fair.core s) J.jump hx').le, h1, H.mem h2 h3⟩
  obtain ⟨w₁, h1, -, h2⟩ := hnear (v + 1) (lt_add_one v)
  refine ⟨not_le.1 fun hc => ?_, (H.mono h1).trans_lt h2.2⟩
  -- otherwise `v` is the start of the bead
  have e1 : κ * v = l g := by
    refine le_antisymm (not_lt.1 fun h3 => ?_) (le_of_forall_gt_imp_ge_of_dense fun t ht => ?_)
    · have h4 : l g / κ < v := by rwa [div_lt_iff₀ hκ, mul_comm]
      obtain ⟨w, h5, h6⟩ := start_near hκ L hk b H (tsub_pos_of_lt h4)
      rw [add_tsub_cancel_of_le h4.le] at h6
      exact not_le.2 h5.1 ((H.mono h6.le).trans hc)
    · obtain ⟨w, -, h4, h5⟩ := hnear (t / κ) (by rwa [lt_div_iff₀ hκ, mul_comm])
      exact (start_low L b H h5).trans (by rw [lt_div_iff₀ hκ, mul_comm] at h4; exact h4.le)
  obtain ⟨h3, h4, h0⟩ := jump_gap hz L.clock hκ (hP s) J.jump
  -- the record `g` is a point of the ancestor-free set
  have hgF : g ∈ ancFree z := fun r hr ha => by
    have := (b.gap.left r ha.1.le).1
    exact absurd (ha.2 g ⟨ha.1, le_rfl⟩).1 (not_lt.2 this)
  have h5 : invL l (κ * v) ≤ g := (invL_le_iff L.clock _ _).2 e1.le
  have h6 : g ≤ invR l (κ * v) := by
    refine le_csInf (L.clock.top.eventually_gt_atTop _).exists fun t ht => ?_
    exact (L.clock.mono.reflect_lt (show l g < l t from e1 ▸ ht)).le
  have h7 := (L.fair.good s).1.strict v J.jump 0 h0
  rw [left_path hz L.clock hκ h0 (hP s)] at h7
  have h8 : coord s (z g) ≤ sInf ((forestsOf γ m s).path '' Ico 0 v) := by
    refine le_csInf ⟨_, 0, ⟨le_rfl, h0⟩, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [hP]
    refine simMin_anti b.gap.left (csInf_le (OrderBot.bddBelow _) ?_) s
    show κ * w < l g
    rw [← e1]; exact mul_lt_mul_of_pos_left hw.2 hκ
  have h9 := h8.trans_lt h7
  rcases h5.eq_or_lt with h | h
  · rw [h] at h9; exact lt_irrefl _ h9
  · rcases h6.eq_or_lt with h' | h'
    · rw [← h'] at h3; exact lt_irrefl _ (h9.trans h3)
    · exact h4.empty g ⟨h, h'⟩ hgF

end MoT.S31B1
