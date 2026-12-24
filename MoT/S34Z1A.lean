import MoT.S34ZAD
import MoT.S33J1A

/-!
# Piece 34.Z1, part A: one sample

`Fixed γ x e τ Y u` is what is used of one sample at the fixed time `u`: the rule of the length before and after the cut, the length which is removed
from the bank (33.P4) before and after the cut, and that `Y` is unbounded below. `Fixed.net`: then the net change of the length is `Y_u`.

Proof (`48-bank.tex` 176 to 187): take `T` with `Y_T < inf_[0,u] Y`. The outermost hit `b` through `T` is beyond the one through `u`, and its place after
the cut is the outermost hit of the continuation. So the lengths up to `b` are `-inf_[0,T] Y` and `Y_u - inf_[u,T] Y`, with the same infimum. Between `b` and
any other point beyond the hits through `u` the length does not change.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S34Z1

open MoT.S29N0 MoT.Anc MoT.S34ZA

variable {γ : ℝ} {x : HField × Curve} {e : Side} {τ : ℝ≥0 → ℝ≥0} {Y : ℝ≥0 → ℝ} {u : ℝ≥0}

/-- What is used of one sample at the time `u`; `τ` is the capacity time, `Y` the process of the side `e`. -/
structure Fixed (γ : ℝ) (x : HField × Curve) (e : Side) (τ : ℝ≥0 → ℝ≥0) (Y : ℝ≥0 → ℝ) (u : ℝ≥0) : Prop where
  chord : x.2 ∈ Chords
  mono : StrictMono τ
  cadlag : IsCadlag Y
  zero : Y 0 = 0
  unb : ¬ BddBelow (range Y)
  rule : LenRule γ x.1
  rule_cut : LenRule γ (Zip.cutAt γ x (τ u)).1
  /-- 33.P4 -/
  removed : ∀ w, bankLen γ x.1 e (Ioc 0 (Zip.outer (Zip.capOf x.2) e (τ w))) = ENNReal.ofReal (-Lev.infOn Y 0 w)
  /-- 33.P4 for the cut surface -/
  removed_cut : ∀ w, bankLen γ (Zip.cutAt γ x (τ u)).1 e
    (Ioc 0 (Zip.outer (Zip.capOf (Zip.cutAt γ x (τ u)).2) e (τ (u + w) - τ u))) = ENNReal.ofReal (-Lev.infOn (fun t => Y (u + t) - Y u) 0 w)

/-- An interval beyond the hits is mapped onto an interval. -/
theorem image_Ioc' {a : Stage} {c : Curve} (h : Zip.Drives a c) (e : Side) (t : ℝ≥0) {y z : ℝ} (hy : Zip.outer a e t < y) (hyz : y ≤ z) :
    img a e t '' Ioc y z = Ioc (img a e t y) (img a e t z) := by
  obtain ⟨p, -, hp⟩ := img_image h t e
  have hm := img_mono h t e
  have hz : Zip.outer a e t < z := hy.trans_le hyz
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩
    have h1 : Zip.outer a e t < r := hy.trans hr.1
    exact ⟨hm hy h1 hr.1, hm.monotoneOn h1 hz hr.2⟩
  · rintro ⟨h1, h2⟩
    have h3 : q ∈ Ioi p := by
      have h4 : img a e t y ∈ Ioi p := hp ▸ mem_image_of_mem _ hy
      exact lt_trans h4 h1
    rw [← hp] at h3
    obtain ⟨r, hr, rfl⟩ := h3
    exact ⟨r, ⟨(hm.lt_iff_lt hy hr).1 h1, (hm.le_iff_le hr hz).1 h2⟩, rfl⟩

/-- A compact part of the open bank has finite length. -/
theorem bank_fin {f : HField} (H : LenRule γ f) (e : Side) {y z : ℝ} (hy : 0 < y) : bankLen γ f e (Ioc y z) < ⊤ := by
  rw [bank_apply f e (fun r hr => hy.trans hr.1) measurableSet_Ioc]
  have hs : e.sign ≠ 0 := by cases e <;> simp [Side.sign]
  refine (measure_mono (image_mono Ioc_subset_Icc_self)).trans_lt
    ((qLen_lim H).1.2.1 _ (isCompact_Icc.image (continuous_const_mul e.sign)) ?_)
  rintro _ ⟨r, hr, rfl⟩
  exact mul_ne_zero hs (hy.trans_le hr.1).ne'

theorem bank_add (f : HField) (e : Side) {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) :
    bankLen γ f e (Ioc 0 z) = bankLen γ f e (Ioc 0 y) + bankLen γ f e (Ioc y z) := by
  rw [← Ioc_union_Ioc_eq_Ioc hy hyz, measure_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]

namespace Fixed

/-- A later time at which `Y` is below all values before `u`. -/
theorem deep (H : Fixed γ x e τ Y u) : ∃ w, Lev.infOn Y 0 (u + w) < Lev.infOn Y 0 u ∧
    Lev.infOn (fun t => Y (u + t) - Y u) 0 w = Lev.infOn Y 0 (u + w) - Y u := by
  have h1 : ∃ T, Y T < Lev.infOn Y 0 u := by
    by_contra hn
    push Not at hn
    exact H.unb ⟨_, by rintro _ ⟨T, rfl⟩; exact hn T⟩
  obtain ⟨T, hT⟩ := h1
  have huT : u ≤ T := by
    by_contra hn
    exact absurd (S33J1.inf_le H.cadlag ⟨zero_le, (not_le.1 hn).le⟩) (not_le.2 hT)
  obtain ⟨w, rfl⟩ := exists_add_of_le huT
  have h2 : Lev.infOn Y 0 (u + w) < Lev.infOn Y 0 u := (S33J1.inf_le H.cadlag ⟨zero_le, le_rfl⟩).trans_lt hT
  have hb : BddBelow ((fun t => Y (u + t) - Y u) '' Icc 0 w) := by
    refine ⟨Lev.infOn Y 0 (u + w) - Y u, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact sub_le_sub_right (S33J1.inf_le H.cadlag ⟨zero_le, by gcongr; exact ht.2⟩) _
  refine ⟨w, h2, le_antisymm ?_ ?_⟩
  · rw [le_sub_iff_add_le]
    refine le_csInf ((nonempty_Icc.2 zero_le).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have key : ∀ s ≤ w, Lev.infOn (fun t => Y (u + t) - Y u) 0 w + Y u ≤ Y (u + s) := fun s hs => by
      have : Lev.infOn (fun t => Y (u + t) - Y u) 0 w ≤ Y (u + s) - Y u := csInf_le hb ⟨s, ⟨zero_le, hs⟩, rfl⟩
      linarith
    rcases le_total u t with h | h
    · obtain ⟨s, rfl⟩ := exists_add_of_le h
      exact key s (le_of_add_le_add_left ht.2)
    · exact (key w le_rfl).trans (hT.le.trans (S33J1.inf_le H.cadlag ⟨zero_le, h⟩))
  · refine le_csInf ((nonempty_Icc.2 zero_le).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact sub_le_sub_right (S33J1.inf_le H.cadlag ⟨zero_le, by gcongr; exact ht.2⟩) _

/-- **The outermost hit through a late time**: both lengths up to there. -/
theorem base (H : Fixed γ x e τ Y u) : ∃ b L : ℝ, Zip.outer (Zip.capOf x.2) e (τ u) < b ∧ 0 ≤ L ∧ 0 ≤ L + Y u ∧
    bankLen γ x.1 e (Ioc 0 b) = ENNReal.ofReal L ∧
    bankLen γ (Zip.cutAt γ x (τ u)).1 e (Ioc 0 (img (Zip.capOf x.2) e (τ u) b)) = ENNReal.ofReal (L + Y u) := by
  have hd := Zip.capOf_spec H.chord
  obtain ⟨w, h1, h2⟩ := H.deep
  set b := Zip.outer (Zip.capOf x.2) e (τ (u + w)) with hb
  have h0 : Lev.infOn Y 0 u ≤ 0 := H.zero ▸ S33J1.inf_le H.cadlag ⟨le_rfl, zero_le⟩
  have hL : 0 < -Lev.infOn Y 0 (u + w) := by linarith
  have hbu : Zip.outer (Zip.capOf x.2) e (τ u) < b := by
    by_contra hn
    have h7 : Ioc 0 b ⊆ Ioc 0 (Zip.outer (Zip.capOf x.2) e (τ u)) := Ioc_subset_Ioc_right (not_lt.1 hn)
    have h3 := measure_mono (μ := bankLen γ x.1 e) h7
    rw [hb, H.removed, H.removed, ENNReal.ofReal_le_ofReal_iff (by linarith)] at h3
    linarith
  have e1 : τ u + (τ (u + w) - τ u) = τ (u + w) := add_sub_nn (H.mono.monotone le_self_add)
  have h4 : ∀ y, Zip.outer (Zip.capOf x.2) e (τ u) < y →
      (b < y ↔ Zip.outer (Zip.capOf (Zip.cutAt γ x (τ u)).2) e (τ (u + w) - τ u) < img (Zip.capOf x.2) e (τ u) y) := fun y hy => by
    rw [← outer_cut (γ := γ) H.chord e (τ u) (τ (u + w) - τ u) hy, e1]
  have h5 : Zip.outer (Zip.capOf (Zip.cutAt γ x (τ u)).2) e (τ (u + w) - τ u) = img (Zip.capOf x.2) e (τ u) b := by
    refine le_antisymm ?_ (not_lt.1 fun h => lt_irrefl _ ((h4 b hbu).2 h))
    have h6 : Tendsto (img (Zip.capOf x.2) e (τ u)) (𝓝[>] b) (𝓝 (img (Zip.capOf x.2) e (τ u) b)) :=
      ((img_cont hd (τ u) e).continuousAt (Ioi_mem_nhds hbu)).tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h6 ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : b < y)
    exact ((h4 y (hbu.trans hy)).1 hy).le
  refine ⟨b, -Lev.infOn Y 0 (u + w), hbu, hL.le, ?_, H.removed _, ?_⟩
  · have := S33J1.inf_le H.cadlag (s := 0) (t := u + w) (q := u) ⟨zero_le, le_self_add⟩
    linarith
  · rw [← h5, H.removed_cut, h2]
    congr 1; ring

/-- **The net change at the time `u`.** -/
theorem net (H : Fixed γ x e τ Y u) {y : ℝ} (hy : Zip.outer (Zip.capOf x.2) e (τ u) < y) :
    bankLen γ x.1 e (Ioc 0 y) < ⊤ ∧ bankLen γ (Zip.cutAt γ x (τ u)).1 e (Ioc 0 (img (Zip.capOf x.2) e (τ u) y)) < ⊤ ∧
      (bankLen γ (Zip.cutAt γ x (τ u)).1 e (Ioc 0 (img (Zip.capOf x.2) e (τ u) y))).toReal - (bankLen γ x.1 e (Ioc 0 y)).toReal = Y u := by
  have hd := Zip.capOf_spec H.chord
  obtain ⟨b, L, hb, hL, hLY, h1, h2⟩ := H.base
  -- two points beyond the hits
  have key : ∀ y z, Zip.outer (Zip.capOf x.2) e (τ u) < y → y ≤ z → ∃ D < ⊤,
      bankLen γ x.1 e (Ioc 0 z) = bankLen γ x.1 e (Ioc 0 y) + D ∧
      bankLen γ (Zip.cutAt γ x (τ u)).1 e (Ioc 0 (img (Zip.capOf x.2) e (τ u) z)) =
        bankLen γ (Zip.cutAt γ x (τ u)).1 e (Ioc 0 (img (Zip.capOf x.2) e (τ u) y)) + D := fun y z hy hyz => by
    have hy0 := (outer_nonneg (Zip.capOf x.2) e (τ u)).trans_lt hy
    refine ⟨_, bank_fin H.rule e hy0, bank_add x.1 e hy0.le hyz, ?_⟩
    rw [cut_len H.chord (qLen_lim H.rule).1 H.rule_cut e (fun r hr => hy.trans hr.1) measurableSet_Ioc, image_Ioc' hd e (τ u) hy hyz]
    exact bank_add _ e (img_pos hd (τ u) e hy).le ((img_mono hd (τ u) e).monotoneOn hy (hy.trans_le hyz) hyz)
  rcases le_total y b with h | h
  · obtain ⟨D, hD, k1, k2⟩ := key y b hy h
    rw [h1] at k1
    rw [h2] at k2
    have f1 : bankLen γ x.1 e (Ioc 0 y) < ⊤ := (le_self_add.trans k1.symm.le).trans_lt ENNReal.ofReal_lt_top
    have f2 : bankLen γ (Zip.cutAt γ x (τ u)).1 e (Ioc 0 (img (Zip.capOf x.2) e (τ u) y)) < ⊤ :=
      (le_self_add.trans k2.symm.le).trans_lt ENNReal.ofReal_lt_top
    have g1 := congrArg ENNReal.toReal k1
    have g2 := congrArg ENNReal.toReal k2
    rw [ENNReal.toReal_add f1.ne hD.ne, ENNReal.toReal_ofReal hL] at g1
    rw [ENNReal.toReal_add f2.ne hD.ne, ENNReal.toReal_ofReal hLY] at g2
    exact ⟨f1, f2, by linarith⟩
  · obtain ⟨D, hD, k1, k2⟩ := key b y hb h
    rw [h1] at k1
    rw [h2] at k2
    refine ⟨by rw [k1]; exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hD⟩,
      by rw [k2]; exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hD⟩, ?_⟩
    rw [k1, k2, ENNReal.toReal_add ENNReal.ofReal_ne_top hD.ne, ENNReal.toReal_add ENNReal.ofReal_ne_top hD.ne,
      ENNReal.toReal_ofReal hL, ENNReal.toReal_ofReal hLY]
    ring

end Fixed

end MoT.S34Z1
