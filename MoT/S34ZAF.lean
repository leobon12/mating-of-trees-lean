import IGBlueprint.Lib.N76_1FinRefl
import LQGMetric.Papers.DFGPS.L2_1Cont
import MoT.S35J3B

/-!
# Pieces 34.Z1'a, 34.Z1'c, part F: the clock of a dilated sample does not run faster

`x'' = dl γ s x'` has the same list as `x'`. A disk of `x'` which is disconnected at the natural time `r` is a disk of `x''`, with the same
perimeter, and is disconnected at a time `θ r`, `θ` increasing. So `θ` maps the jumps of the process to jumps of the same size, and the count of jumps
(27.F8, `S27F8.jumpClock`) gives `r ≤ θ r`. (That the count by perimeter itself does not depend on the chart would need more: `S34J1.Nice`.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S34ZA

open MoT.S29N0 MoT.S35J3 MoT.Zip
open Lib.N8_1Fin (Scaled)

variable {γ : ℝ} {x x' : HField × Curve} {e : Side} {s : ℝ≥0}

/-! ## Atoms of a list -/

theorem sum_ne {ι S : Type*} [MeasurableSpace S] {f : ι → S} {A : Set S} (hA : MeasurableSet A) :
    Measure.sum (fun i => Measure.dirac (f i)) A ≠ 0 ↔ ∃ i, f i ∈ A := by
  classical
  rw [Measure.sum_apply _ hA, Ne, ENNReal.tsum_eq_zero, not_forall]
  refine exists_congr fun i => ?_
  rw [Measure.dirac_apply' _ hA]
  by_cases h : f i ∈ A <;> simp [h]

/-- The entries at the time `r` with the perimeter `l`. -/
def slot (γ : ℝ) (r : ℝ≥0) (l : ℝ) : Set (ℝ≥0 × ℝ × For.RDisk γ) := {r} ×ˢ ({l} ×ˢ univ)

theorem slot_meas (r : ℝ≥0) (l : ℝ) : MeasurableSet (slot γ r l) :=
  (measurableSet_singleton r).prod ((measurableSet_singleton l).prod MeasurableSet.univ)

theorem list_slot (r : ℝ≥0) (l : ℝ) : cutList γ x e (slot γ r l) ≠ 0 ↔
    ∃ U : {U : Set ℂ // ∃ b, IsBubble (capOf x.2) e U b}, closeNat γ x U.1 = r ∧ perim γ (bubbleField γ x.1 U.2.choose) = l := by
  unfold cutList
  rw [sum_ne (slot_meas r l)]
  refine exists_congr fun U => ?_
  simp [slot, entry]

/-- The process of the list `N`: the jumps of `y` are the entries. -/
def Reads (γ : ℝ) (N : Measure (ℝ≥0 × ℝ × For.RDisk γ)) (y : ℝ≥0 → ℝ) : Prop :=
  ∃ m : ℝ≥0 → For.RDisk γ, N = Lev.markMeasure {u | Lev.jump y u < 0} fun u => (-Lev.jump y u, m u)

theorem Reads.slot {N : Measure (ℝ≥0 × ℝ × For.RDisk γ)} {y : ℝ≥0 → ℝ} (h : Reads γ N y) (r : ℝ≥0) (l : ℝ) :
    N (slot γ r l) ≠ 0 ↔ Lev.jump y r < 0 ∧ -Lev.jump y r = l := by
  obtain ⟨m, rfl⟩ := h
  unfold Lev.markMeasure
  rw [sum_ne (slot_meas r l)]
  constructor
  · rintro ⟨u, h1, h2, -⟩
    have h1' : (u : ℝ≥0) = r := h1
    exact ⟨h1' ▸ u.2, h1' ▸ h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨r, h1⟩, rfl, h2, mem_univ _⟩

/-! ## The jumps of the two clocks -/

/-- A jump at `r` for the clock of `x'` is a jump of the same size at `θ r` for the clock of the dilated surface. -/
theorem jump_theta (hx : x'.2 ∈ Chords) (hs : 0 < s) {y : ℝ≥0 → ℝ}
    (two : ∀ U b b', IsBubble (capOf x'.2) e U b → IsBubble (capOf x'.2) e U b' → perim γ (bubbleField γ x'.1 b) = perim γ (bubbleField γ x'.1 b'))
    (h1 : Reads γ (cutList γ x' e) y) (h2 : cutList γ (dl γ s x') e = cutList γ x' e)
    (hN : ∀ t, qnt γ x' (natClock γ x' t) = t) {r : ℝ≥0} (hr : Lev.jump y r < 0) :
    Lev.jump y (natClock γ (dl γ s x') (s ^ 2 * qnt γ x' r)) = Lev.jump y r := by
  have ha := capOf_spec hx
  have hsc := (scaled hs ha (capOf_spec (drives_dl hs ha))).1
  have hsc' : Scaled s (capOf x'.2) (capOf (dl γ s x').2) := hsc
  obtain ⟨⟨U, hU⟩, k1, k2⟩ := (list_slot r (-Lev.jump y r)).1 ((h1.slot r _).2 ⟨hr, rfl⟩)
  have hU' : ∃ b, IsBubble (capOf (dl γ s x').2) e (sc s U) b := ⟨_, S35J3.IsBubble.dl hs hsc' hU.choose_spec⟩
  have k3 : closeCap (capOf x'.2) U = qnt γ x' r := by
    have : natClock γ x' (closeCap (capOf x'.2) U) = r := k1
    rw [← this, hN]
  have k4 : closeNat γ (dl γ s x') (sc s U) = natClock γ (dl γ s x') (s ^ 2 * qnt γ x' r) := by
    unfold closeNat
    rw [closeCap_dl hs hsc', k3]
  have k5 : perim γ (bubbleField γ (dl γ s x').1 hU'.choose) = -Lev.jump y r := by
    have g1 := S35J3.IsBubble.dl (inv_pos.2 hs) (inv_scaled hs hsc') hU'.choose_spec
    rw [sc_sc hs] at g1
    have g2 := bubbleField_dl (γ := γ) (inv_pos.2 hs) hU'.choose_spec (dl γ s x')
    rw [dl_dl hs] at g2
    rw [← g2, two U _ _ g1 hU.choose_spec, k2]
  have k6 := (list_slot (γ := γ) (x := dl γ s x') (e := e) _ _).2 ⟨⟨sc s U, hU'⟩, k4, k5⟩
  rw [h2, h1.slot] at k6
  exact neg_injective k6.2

/-- Jumps which are mapped to jumps of the same size by an increasing `θ`: the time does not get smaller. -/
theorem le_theta {p C : ℝ} (hC : 0 ≤ C) {y : ℝ≥0 → ℝ} {θ : ℝ≥0 → ℝ≥0} (hθ : StrictMono θ)
    (hj : ∀ r, Lev.jump y r < 0 → Lev.jump y (θ r) = Lev.jump y r)
    (hc : ∀ t : ℝ≥0, Tendsto (fun δ : ℝ => C * δ ^ p * ({r | r ≤ t ∧ δ < -Lev.jump y r}.ncard : ℝ)) (𝓝[>] 0) (𝓝 (t : ℝ))) (w : ℝ≥0) :
    w ≤ θ w := by
  by_cases hf : ∀ δ : ℝ, 0 < δ → {r | r ≤ θ w ∧ δ < -Lev.jump y r}.Finite
  · refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto (hc w) (hc (θ w)) ?_)
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) (mul_nonneg hC (Real.rpow_nonneg hδ.le p))
    refine ncard_le_ncard_of_injOn θ (fun r hr => ⟨hθ.monotone hr.1, ?_⟩) hθ.injective.injOn (hf δ hδ)
    rw [hj r (by linarith [hr.2])]
    exact hr.2
  · push Not at hf
    obtain ⟨δ₀, h0, h1⟩ := hf
    have h2 : Tendsto (fun δ : ℝ => C * δ ^ p * ({r | r ≤ θ w ∧ δ < -Lev.jump y r}.ncard : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT h0] with δ hδ
      have : {r | r ≤ θ w ∧ δ < -Lev.jump y r}.Infinite := h1.mono fun r hr => ⟨hr.1, hδ.2.trans hr.2⟩
      rw [this.ncard]; simp
    have h3 : θ w = 0 := NNReal.coe_eq_zero.1 (tendsto_nhds_unique (hc _) h2)
    rcases eq_or_ne w 0 with rfl | hw
    · exact zero_le
    · exact absurd (hθ (pos_iff_ne_zero.2 hw)) (by rw [h3]; exact not_lt_bot)

/-- **The clocks**: `t''(w) ≤ s² t'(w)`. -/
theorem clock_dl_le (hT : Continuous (qnt γ x'))
    (hθ : ∀ w, w ≤ natClock γ (dl γ s x') (s ^ 2 * qnt γ x' w)) (w : ℝ≥0) :
    qnt γ (dl γ s x') w ≤ s ^ 2 * qnt γ x' w := by
  have h1 : Tendsto (fun w' => s ^ 2 * qnt γ x' w') (𝓝[>] w) (𝓝 (s ^ 2 * qnt γ x' w)) :=
    ((continuous_const.mul hT).tendsto w).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with w' (hw : w < w')
  exact csInf_le (OrderBot.bddBelow _) (hw.trans_le (hθ w') : w < natClock γ (dl γ s x') (s ^ 2 * qnt γ x' w'))

end MoT.S34ZA
