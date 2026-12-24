import MoT.S34ZAD
import MoT.S35J3A
import MoT.ZipSlideDef

/-!
# Pieces 34.Z1'a, 34.Z1'c, part E: the cut surface and a second sample which differs from it by a dilation

By 31.B5a the cut surface `x_v` at a fixed time is `S35J3.dl γ s x'` for a sample `x'` of the setting. What is known of the lengths of `x'` (the rule
3.A4 and the length removed, 33.P4) is carried over to `x_v`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S34ZA

open MoT.S29N0 MoT.Anc MoT.S35J3
open Lib.N8_1Fin (Scaled)

variable {γ : ℝ} {x x' : HField × Curve} {e : Side} {s : ℝ≥0}

/-- The rule and the lengths of a dilated surface. -/
theorem rule_dl (H : LenRule γ x'.1) (hs : 0 < s) : LenRule γ (dl γ s x').1 ∧
    ∀ e : Side, ∀ r : ℝ, bankLen γ (dl γ s x').1 e (Ioc 0 r) = bankLen γ x'.1 e (Ioc 0 ((s : ℝ)⁻¹ * r)) :=
  H.mul (inv_pos.2 (NNReal.coe_pos.2 hs))

/-- The outermost hits of a dilated chord. -/
theorem outer_dl {a b : Stage} {c c' : Curve} (ha : Zip.Drives a c) (hb : Zip.Drives b c') (hs : 0 < s) (h : Scaled s a b) (e : Side) (t : ℝ≥0) :
    Zip.outer b e (s ^ 2 * t) = s * Zip.outer a e t := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  refine le_antisymm ?_ ?_
  · obtain ⟨r, hr, h1⟩ := outer_mem hb e (s ^ 2 * t)
    have h2 : r = s ^ 2 * (s⁻¹ ^ 2 * r) := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs.ne', one_pow, one_mul]
    rw [h2, h.eta] at h1
    have h3 : s⁻¹ ^ 2 * r ≤ t := by
      have h4 : s⁻¹ ^ 2 * r ≤ s⁻¹ ^ 2 * (s ^ 2 * t) := mul_le_mul_of_nonneg_left hr.2 zero_le
      rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs.ne', one_pow, one_mul] at h4
    have h5 : ((e.sign * ((s : ℝ)⁻¹ * Zip.outer b e (s ^ 2 * t)) : ℝ) : ℂ) ∈ a.track t := by
      refine ⟨_, ⟨zero_le, h3⟩, ?_⟩
      have h6 : ((s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs'.ne'
      refine mul_left_cancel₀ h6 (h1.trans ?_)
      push_cast
      field_simp
    have h7 := le_outer ha e t (mul_nonneg (inv_nonneg.2 hs'.le) (outer_nonneg b e _)) h5
    rwa [inv_mul_le_iff₀ hs'] at h7
  · obtain ⟨r, hr, h1⟩ := outer_mem ha e t
    refine le_outer hb e _ (mul_nonneg hs'.le (outer_nonneg a e t)) ⟨s ^ 2 * r, ⟨zero_le, mul_le_mul_of_nonneg_left hr.2 zero_le⟩, ?_⟩
    rw [h.eta, h1]
    push_cast
    ring

/-- The clock of the cut surface, from 34.J1. -/
theorem qnt_cut {v : ℝ≥0} (hm : Monotone (Zip.qnt γ x))
    (hc : ∀ t, Zip.natClock γ x (Zip.qnt γ x v + t) = v + Zip.natClock γ (Zip.cutNat γ x v) t) (w : ℝ≥0) :
    Zip.qnt γ (Zip.cutNat γ x v) w = Zip.qnt γ x (v + w) - Zip.qnt γ x v := by
  set T := Zip.qnt γ x v
  set A : Set ℝ≥0 := {r | v + w < Zip.natClock γ x r} with hA
  have h1 : Zip.qnt γ x (v + w) = sInf A := rfl
  have h2 : Zip.qnt γ (Zip.cutNat γ x v) w = sInf {t | T + t ∈ A} := by
    show sInf {t | w < Zip.natClock γ (Zip.cutNat γ x v) t} = _
    congr 1
    ext t
    show _ ↔ v + w < Zip.natClock γ x (T + t)
    rw [hc]
    exact (add_lt_add_iff_left v).symm
  have h3 : T ≤ sInf A := h1 ▸ hm le_self_add
  have h4 : ∀ r ∈ A, T ≤ r := fun r hr => h3.trans (csInf_le (OrderBot.bddBelow _) hr)
  rw [h1, h2]
  rcases A.eq_empty_or_nonempty with h0 | ⟨r, hr⟩
  · simp [h0]
  have hB : {t | T + t ∈ A}.Nonempty := ⟨r - T, by show T + (r - T) ∈ A; rwa [add_tsub_cancel_of_le (h4 r hr)]⟩
  refine le_antisymm ?_ ?_
  · refine le_tsub_of_add_le_left ?_
    refine le_csInf ⟨r, hr⟩ fun q hq => ?_
    have : sInf {t | T + t ∈ A} ≤ q - T := csInf_le (OrderBot.bddBelow _) (by show T + (q - T) ∈ A; rwa [add_tsub_cancel_of_le (h4 q hq)])
    calc T + sInf {t | T + t ∈ A} ≤ T + (q - T) := by gcongr
      _ = q := add_tsub_cancel_of_le (h4 q hq)
  · refine le_csInf hB fun t ht => ?_
    rw [tsub_le_iff_left]
    exact csInf_le (OrderBot.bddBelow _) ht

/-- What is known of the second sample `x'` of the time `v`, and how the cut surface is related to it. -/
structure Second (γ : ℝ) (x x' : HField × Curve) (v s : ℝ≥0) : Prop where
  pos : 0 < s
  eq : Zip.cutNat γ x v = dl γ s x'
  chord : x'.2 ∈ Chords
  rule : LenRule γ x'.1
  /-- the clock of the cut surface (34.J1) does not run slower than that of `x'` (part F) -/
  clock : ∀ w, Zip.qnt γ x (v + w) - Zip.qnt γ x v ≤ s ^ 2 * Zip.qnt γ x' w
  path : ∀ e t, Zip.netPath γ x' e t = Zip.netPath γ x e (v + t) - Zip.netPath γ x e v
  removed : ∀ e u, bankLen γ x'.1 e (Ioc 0 (Zip.outer (Zip.capOf x'.2) e (Zip.qnt γ x' u))) =
    ENNReal.ofReal (-Lev.infOn (Zip.netPath γ x' e) 0 u)

/-- The length which is used between `v` and `T`. -/
theorem Second.used {v T : ℝ≥0} (H : Second γ x x' v s) (e : Side) (hT : v ≤ T) {m : ℝ}
    (hm : ∀ t ∈ Icc v T, m ≤ Zip.netPath γ x e t) :
    bankLen γ (Zip.cutNat γ x v).1 e (Ioc 0 (Zip.outer (Zip.capOf (Zip.cutNat γ x v).2) e (Zip.qnt γ x T - Zip.qnt γ x v))) ≤
      ENNReal.ofReal (Zip.netPath γ x e v - m) := by
  obtain ⟨w, rfl⟩ := exists_add_of_le hT
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 H.pos
  have ha := Zip.capOf_spec H.chord
  have hb := Zip.capOf_spec (drives_dl H.pos ha)
  have h1 := outer_dl ha hb H.pos (scaled H.pos ha hb).1 e (Zip.qnt γ x' w)
  rw [H.eq]
  refine (measure_mono (Ioc_subset_Ioc_right (outer_mono hb e (H.clock w)))).trans ?_
  rw [(rule_dl H.rule H.pos).2, h1, inv_mul_cancel_left₀ hs'.ne', H.removed]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : m - Zip.netPath γ x e v ≤ Lev.infOn (Zip.netPath γ x' e) 0 w := by
    refine le_csInf ((nonempty_Icc.2 zero_le).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [H.path]
    exact sub_le_sub_right (hm _ ⟨le_self_add, by gcongr; exact ht.2⟩) _
  linarith

/-- The data at a dense set of times, from second samples. -/
theorem ratData {D : Set ℝ≥0} (hx : x.2 ∈ Chords) (hc : Continuous (Zip.qnt γ x)) (hm : StrictMono (Zip.qnt γ x)) (hD : Dense D)
    (hr : ∀ u, Tendsto (Zip.netPath γ x e) (𝓝[>] u) (𝓝 (Zip.netPath γ x e u)))
    (hN : ∀ v ∈ D, ∀ y, Zip.outer (Zip.capOf x.2) e (Zip.qnt γ x v) < y → bankLen γ x.1 e (Ioc 0 y) < ⊤ ∧
      bankLen γ (Zip.cutNat γ x v).1 e (Ioc 0 (Zip.imgPos (Zip.capOf x.2) e (Zip.qnt γ x v) y)) < ⊤ ∧
      Zip.bankDiff γ x e (Zip.qnt γ x v) y = Zip.netPath γ x e v)
    (hS : ∀ v ∈ D, ∃ x' s, Second γ x x' v s) : RatData γ x e (Zip.qnt γ x) (Zip.netPath γ x e) D where
  chord := hx
  cont := hc
  mono := hm
  dense := hD
  right := hr
  rule v hv := by
    obtain ⟨x', s, H⟩ := hS v hv
    show LenRule γ (Zip.cutNat γ x v).1
    rw [H.eq]
    exact (rule_dl H.rule H.pos).1
  net v hv y hy := by
    obtain ⟨h1, h2, h3⟩ := hN v hv y hy
    have h4 : (bankLen γ (Zip.cutNat γ x v).1 e (Ioc 0 (Zip.imgPos (Zip.capOf x.2) e (Zip.qnt γ x v) y))).toReal =
        (bankLen γ x.1 e (Ioc 0 y)).toReal + Zip.netPath γ x e v := sub_eq_iff_eq_add'.1 h3
    refine ⟨h1, ?_, h4 ▸ ENNReal.toReal_nonneg⟩
    rw [← h4, ENNReal.ofReal_toReal h2.ne]
    rfl
  used v hv T _ hvT m h := by
    obtain ⟨x', s, H⟩ := hS v hv
    exact H.used e hvT.le h

end MoT.S34ZA
