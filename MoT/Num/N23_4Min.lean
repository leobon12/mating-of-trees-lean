import MoT.Num.N23_4Pieces
import MoT.Num.N23_4_Clock
import MoT.Num.N23_4Stat
import MoT.Pf.S20_N20_4c
import MoT.Pf.S18_WalkTime
import MoT.Pf.S17_N7a
import MoT.SfcTest

/-!
# Proposition 23.4 (a): the tree relations are relations of the common minimiser

For a good field `h`, `Z^i` has its minimum over `[s,t]` at `s` exactly when a statement about the positions of the
mergers of the walks holds (`left_iff`), since the length on a walk has no atoms and full support. So the tree relation does
not depend on `h`. The landing times of the walks of marked points give one common minimiser for all good fields, and this
identifies the relation with that of `A_i(t) = ∫ arctan Z^i_{τ(t)}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23

open MoT MoT.Sfc

/-! ### Lengths with no atoms and full support -/

theorem exists_gt_iff_len {ι : Type} (ν : Measure ℝ) (hat : ∀ a, ν {a} = 0)
    (hfull : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → 0 < ν (Ioo a b)) (hfin : ∀ b < 1, ν (Iic b) < ⊤)
    (b : ℝ) (hb : b ∈ Ioo (0 : ℝ) 1) (p : ι → Prop) (a : ι → ℝ) (ha : ∀ k, p k → a k ∈ Ioo (0 : ℝ) 1)
    (hne : ∃ k, p k) :
    (∀ ε > (0 : ℝ), ∃ k, p k ∧ (ν (Icc 0 b)).toReal - ε < (ν (Icc 0 (a k))).toReal) ↔
      ∀ b' < b, ∃ k, p k ∧ b' < a k := by
  have fin : ∀ x < (1 : ℝ), ν (Icc 0 x) ≠ ⊤ := fun x hx =>
    (lt_of_le_of_lt (measure_mono Icc_subset_Iic_self) (hfin x hx)).ne
  constructor
  · intro H b' hb'
    rcases lt_or_ge b' 0 with h0 | h0
    · obtain ⟨k, hk⟩ := hne
      exact ⟨k, hk, h0.trans (ha k hk).1⟩
    have hpos : 0 < (ν (Ioo b' b)).toReal :=
      ENNReal.toReal_pos (hfull b' b h0 hb' hb.2.le).ne'
        (lt_of_le_of_lt (measure_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left h0))) (fin b hb.2).lt_top).ne
    obtain ⟨k, hk, hlt⟩ := H _ hpos
    refine ⟨k, hk, lt_of_not_ge fun hle => ?_⟩
    have hdisj : Disjoint (Icc 0 b') (Ioo b' b) :=
      disjoint_left.2 fun x hx hx' => (not_lt.2 hx.2) hx'.1
    have hsum : ν (Icc 0 b') + ν (Ioo b' b) ≤ ν (Icc 0 b) := by
      rw [← measure_union hdisj measurableSet_Ioo]
      exact measure_mono (union_subset (Icc_subset_Icc_right hb'.le)
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left h0)))
    have h1 := ENNReal.toReal_mono (fin b hb.2) hsum
    rw [ENNReal.toReal_add (fin b' (hb'.trans hb.2))
      (lt_of_le_of_lt (measure_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left h0))) (fin b hb.2).lt_top).ne] at h1
    have h2 := ENNReal.toReal_mono (fin b' (hb'.trans hb.2)) (measure_mono (μ := ν) (Icc_subset_Icc (le_refl (0 : ℝ)) hle))
    linarith
  · intro H ε hε
    have hIco : ν (Icc 0 b) = ν (Ico 0 b) := by
      refine le_antisymm ?_ (measure_mono Ico_subset_Icc_self)
      rw [← Ico_union_right hb.1.le]
      exact (measure_union_le _ _).trans (by rw [hat, add_zero])
    set u : ℕ → ℝ := fun n => b - b / (n + 1) with hu
    have humono : Monotone u := fun n m hnm => by
      have : b / ((m : ℝ) + 1) ≤ b / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_left hb.1.le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
      simp only [hu]; linarith
    have hult : ∀ n, u n < b := fun n => by
      have : 0 < b / ((n : ℝ) + 1) := div_pos hb.1 (by positivity)
      simp only [hu]; linarith
    have hulim : Tendsto u atTop (𝓝 b) := by
      have h0 : Tendsto (fun n : ℕ => b / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul b
        simpa [div_eq_mul_inv] using this
      simpa [hu] using tendsto_const_nhds.sub h0
    have hUn : ⋃ n, Icc 0 (u n) = Ico 0 b := by
      apply subset_antisymm
      · exact iUnion_subset fun n x hx => ⟨hx.1, hx.2.trans_lt (hult n)⟩
      · intro x hx
        obtain ⟨n, hn⟩ := (hulim.eventually (eventually_gt_nhds hx.2)).exists
        exact mem_iUnion.2 ⟨n, hx.1, hn.le⟩
    have hmono : Monotone fun n => Icc (0 : ℝ) (u n) := fun n m h => Icc_subset_Icc_right (humono h)
    have hlim : Tendsto (fun n => (ν (Icc 0 (u n))).toReal) atTop (𝓝 (ν (Icc 0 b)).toReal) := by
      have := tendsto_measure_iUnion_atTop (μ := ν) hmono
      rw [hUn, ← hIco] at this
      exact (ENNReal.tendsto_toReal (fin b hb.2)).comp this
    obtain ⟨n, hn⟩ := (hlim.eventually (eventually_gt_nhds (sub_lt_self _ hε))).exists
    obtain ⟨k, hk, hlt⟩ := H (u n) (hult n)
    exact ⟨k, hk, hn.trans_le (ENNReal.toReal_mono (fin _ (ha k hk).2) (measure_mono (Icc_subset_Icc_right hlt.le)))⟩

/-! ### What a good pair of field and curve satisfies -/

/-- The walk of colour `i` from the marked point `z n`. -/
def mwalk (γ : ℝ) (z : ℕ → ℂ) (i : Side) (c : Contour) (n : ℕ) : Curve := Pf.S18_WalkMeas.walkFrom (γ ^ 2) i (c, z n)

/-- The area time of the marked point `z n`. -/
def mark (z : ℕ → ℂ) (c : Contour) (n : ℕ) : ℝ := c.through (z n)

structure Nice (γ : ℝ) (z : ℕ → ℂ) (i : Side) (τ : ℕ → ℕ → Contour → ℝ) (h : PlaneField) (c : Contour) : Prop where
  cont : Continuous (lengthAt γ i h c)
  dense : ∀ a b : ℝ, a < b → ∃ n, mark z c n ∈ Ioo a b
  atoms : ∀ n a, wallLen γ h (mwalk γ z i c n) {a} = 0
  full : ∀ n a b, 0 ≤ a → a < b → b ≤ 1 → 0 < wallLen γ h (mwalk γ z i c n) (Ioo a b)
  fin : ∀ n, ∀ b < 1, wallLen γ h (mwalk γ z i c n) (Iic b) < ⊤
  land : ∀ n m, mark z c n < mark z c m →
    τ n m c ∈ Icc (mark z c n) (mark z c m) ∧
    (∀ u ∈ Icc (mark z c n) (mark z c m), lengthAt γ i h c (τ n m c) ≤ lengthAt γ i h c u) ∧
    (((mwalk γ z i c n).merger (mwalk γ z i c m)).1 ∈ Ioo (0 : ℝ) 1 ∧
      ((mwalk γ z i c n).merger (mwalk γ z i c m)).2 ∈ Ioo (0 : ℝ) 1) ∧
    lengthAt γ i h c (τ n m c) = lengthAt γ i h c (mark z c n) -
      (wallLen γ h (mwalk γ z i c n) (Icc 0 ((mwalk γ z i c n).merger (mwalk γ z i c m)).1)).toReal ∧
    lengthAt γ i h c (τ n m c) = lengthAt γ i h c (mark z c m) -
      (wallLen γ h (mwalk γ z i c m) (Icc 0 ((mwalk γ z i c n).merger (mwalk γ z i c m)).2)).toReal

/-- The walks from the marked points have the endpoints, the common length and the mergers of walks. -/
structure Walky (γ : ℝ) (z : ℕ → ℂ) (i : Side) (h : PlaneField) (c : Contour) : Prop where
  start : ∀ n, (mwalk γ z i c n).start ≠ pole
  finish : ∀ n, (mwalk γ z i c n).finish = pole
  common : ∀ n, IsCommonLength γ h (mwalk γ z i c n) (wallLen γ h (mwalk γ z i c n))
  merge : ∀ n m, mark z c n < mark z c m →
    IsLeast ((mwalk γ z i c n).tailPairs (mwalk γ z i c m)) ((mwalk γ z i c n).merger (mwalk γ z i c m))

/-! ### The tree relation does not depend on the field -/

/-- The minimum over `[s,t]` is at `s`, said with the mergers only. -/
def LeftW (γ : ℝ) (z : ℕ → ℂ) (i : Side) (c : Contour) (s t : ℝ) : Prop :=
  ∀ n m, s < mark z c n → mark z c n < mark z c m → mark z c m < t →
    ∀ b' < ((mwalk γ z i c n).merger (mwalk γ z i c m)).1,
      ∃ k, (s < mark z c k ∧ mark z c k < mark z c n) ∧ b' < ((mwalk γ z i c k).merger (mwalk γ z i c n)).2

def RightW (γ : ℝ) (z : ℕ → ℂ) (i : Side) (c : Contour) (s t : ℝ) : Prop :=
  ∀ n m, s < mark z c n → mark z c n < mark z c m → mark z c m < t →
    ∀ b' < ((mwalk γ z i c n).merger (mwalk γ z i c m)).2,
      ∃ k, (mark z c m < mark z c k ∧ mark z c k < t) ∧ b' < ((mwalk γ z i c m).merger (mwalk γ z i c k)).1

variable {γ : ℝ} {z : ℕ → ℂ} {i : Side} {τ : ℕ → ℕ → Contour → ℝ} {h h' : PlaneField} {c : Contour}

theorem left_iff (N : Nice γ z i τ h c) {s t : ℝ} :
    (∀ u ∈ Icc s t, lengthAt γ i h c s ≤ lengthAt γ i h c u) ↔ (s < t → LeftW γ z i c s t) := by
  set y := lengthAt γ i h c with hy
  have key : ∀ n m, s < mark z c n → mark z c n < mark z c m →
      ((∀ ε > (0 : ℝ), ∃ k, (s < mark z c k ∧ mark z c k < mark z c n) ∧ y (τ k n c) < y (τ n m c) + ε) ↔
        ∀ b' < ((mwalk γ z i c n).merger (mwalk γ z i c m)).1,
          ∃ k, (s < mark z c k ∧ mark z c k < mark z c n) ∧ b' < ((mwalk γ z i c k).merger (mwalk γ z i c n)).2) := by
    intro n m hsn hnm
    obtain ⟨-, -, hM, hn, -⟩ := N.land n m hnm
    rw [← hy] at hn
    have hex : ∃ k, s < mark z c k ∧ mark z c k < mark z c n := N.dense s _ hsn
    rw [← exists_gt_iff_len _ (N.atoms n) (N.full n) (N.fin n) _ hM.1
      (fun k => s < mark z c k ∧ mark z c k < mark z c n) (fun k => ((mwalk γ z i c k).merger (mwalk γ z i c n)).2)
      (fun k hk => (N.land k n hk.2).2.2.1.2) hex]
    refine forall₂_congr fun ε _ => exists_congr fun k => and_congr_right fun hk => ?_
    have hk' := (N.land k n hk.2).2.2.2.2
    rw [← hy] at hk'
    rw [hk', hn]
    constructor <;> intro H <;> linarith
  -- the values at the landing times approximate the minimum over `[s, s_n]`
  have min_iff : ∀ n, s < mark z c n → ∀ w : ℝ,
      (∃ v ∈ Icc s (mark z c n), y v ≤ w) ↔
        ∀ ε > (0 : ℝ), ∃ k, (s < mark z c k ∧ mark z c k < mark z c n) ∧ y (τ k n c) < w + ε := by
    intro n hsn w
    constructor
    · rintro ⟨v, hv, hvw⟩ ε hε
      have hopen : IsOpen {x | y x < w + ε} := isOpen_lt N.cont continuous_const
      rcases hv.1.lt_or_eq with hsv | rfl
      · obtain ⟨k, hk⟩ := N.dense s (min v (mark z c n)) (lt_min hsv hsn)
        have hkn : mark z c k < mark z c n := hk.2.trans_le (min_le_right _ _)
        refine ⟨k, ⟨hk.1, hkn⟩, ?_⟩
        have := (N.land k n hkn).2.1 v ⟨hk.2.le.trans (min_le_left _ _), hv.2⟩
        rw [← hy] at this
        linarith
      · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen s (show y s < w + ε by linarith)
        obtain ⟨k, hk⟩ := N.dense s (min (s + δ) (mark z c n)) (lt_min (by linarith) hsn)
        have hkn : mark z c k < mark z c n := hk.2.trans_le (min_le_right _ _)
        refine ⟨k, ⟨hk.1, hkn⟩, ?_⟩
        have := (N.land k n hkn).2.1 (mark z c k) ⟨le_rfl, hkn.le⟩
        rw [← hy] at this
        refine this.trans_lt (hball ?_)
        have h2 := hk.2.trans_le (min_le_left _ _)
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hk.1], by linarith⟩
    · intro H
      obtain ⟨v, hv, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hsn.le) N.cont.continuousOn
      refine ⟨v, hv, le_of_forall_pos_lt_add fun ε hε => ?_⟩
      obtain ⟨k, hk, hlt⟩ := H ε hε
      have hτ := (N.land k n hk.2).1
      exact (hmin ⟨hk.1.le.trans hτ.1, hτ.2⟩ : y v ≤ y (τ k n c)).trans_lt hlt
  constructor
  · intro H _ n m hsn hnm hmt
    refine (key n m hsn hnm).1 ((min_iff n hsn _).1 ⟨s, left_mem_Icc.2 hsn.le, H _ ?_⟩)
    have hτ := (N.land n m hnm).1
    exact ⟨hsn.le.trans hτ.1, hτ.2.trans hmt.le⟩
  · intro H u hu
    rcases hu.1.lt_or_eq with hsu | rfl
    swap
    · exact le_rfl
    have hst : s < t := hsu.trans_le hu.2
    have inner : ∀ u ∈ Ioo s t, y s ≤ y u := by
      intro u hu
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      have hopen : IsOpen {x | y s - ε < y x} := isOpen_lt continuous_const N.cont
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen s (show y s - ε < y s by linarith)
      obtain ⟨n, hn⟩ := N.dense s (min (s + δ) u) (lt_min (by linarith) hu.1)
      obtain ⟨m, hm⟩ := N.dense u t hu.2
      have hnu : mark z c n < u := hn.2.trans_le (min_le_right _ _)
      have hnm : mark z c n < mark z c m := hnu.trans hm.1
      obtain ⟨v, hv, hvw⟩ := (min_iff n hn.1 _).2 ((key n m hn.1 hnm).2 (H hst n m hn.1 hnm hm.2))
      have h1 := (N.land n m hnm).2.1 u ⟨hnu.le, hm.1.le⟩
      rw [← hy] at h1
      have h2 : y s - ε < y v := hball (by
        have h3 := hn.2.trans_le (min_le_left _ _)
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hv.1], by linarith [hv.2]⟩)
      linarith
    have huc : u ∈ closure (Ioo s t) := by rw [closure_Ioo hst.ne]; exact hu
    exact closure_minimal (s := Ioo s t) (t := {x | y s ≤ y x}) inner (isClosed_le continuous_const N.cont) huc

theorem right_iff (N : Nice γ z i τ h c) {s t : ℝ} :
    (∀ u ∈ Icc s t, lengthAt γ i h c t ≤ lengthAt γ i h c u) ↔ (s < t → RightW γ z i c s t) := by
  set y := lengthAt γ i h c with hy
  have key : ∀ n m, mark z c n < mark z c m → mark z c m < t →
      ((∀ ε > (0 : ℝ), ∃ k, (mark z c m < mark z c k ∧ mark z c k < t) ∧ y (τ m k c) < y (τ n m c) + ε) ↔
        ∀ b' < ((mwalk γ z i c n).merger (mwalk γ z i c m)).2,
          ∃ k, (mark z c m < mark z c k ∧ mark z c k < t) ∧ b' < ((mwalk γ z i c m).merger (mwalk γ z i c k)).1) := by
    intro n m hnm hmt
    obtain ⟨-, -, hM, -, hm⟩ := N.land n m hnm
    rw [← hy] at hm
    have hex : ∃ k, mark z c m < mark z c k ∧ mark z c k < t := N.dense _ t hmt
    rw [← exists_gt_iff_len _ (N.atoms m) (N.full m) (N.fin m) _ hM.2
      (fun k => mark z c m < mark z c k ∧ mark z c k < t) (fun k => ((mwalk γ z i c m).merger (mwalk γ z i c k)).1)
      (fun k hk => (N.land m k hk.1).2.2.1.1) hex]
    refine forall₂_congr fun ε _ => exists_congr fun k => and_congr_right fun hk => ?_
    have hk' := (N.land m k hk.1).2.2.2.1
    rw [← hy] at hk'
    rw [hk', hm]
    constructor <;> intro H <;> linarith
  have min_iff : ∀ m, mark z c m < t → ∀ w : ℝ,
      (∃ v ∈ Icc (mark z c m) t, y v ≤ w) ↔
        ∀ ε > (0 : ℝ), ∃ k, (mark z c m < mark z c k ∧ mark z c k < t) ∧ y (τ m k c) < w + ε := by
    intro m hmt w
    constructor
    · rintro ⟨v, hv, hvw⟩ ε hε
      have hopen : IsOpen {x | y x < w + ε} := isOpen_lt N.cont continuous_const
      rcases hv.2.lt_or_eq with hvt | rfl
      · obtain ⟨k, hk⟩ := N.dense (max v (mark z c m)) t (max_lt hvt hmt)
        have hmk : mark z c m < mark z c k := (le_max_right _ _).trans_lt hk.1
        refine ⟨k, ⟨hmk, hk.2⟩, ?_⟩
        have := (N.land m k hmk).2.1 v ⟨hv.1, (le_max_left _ _).trans hk.1.le⟩
        rw [← hy] at this
        linarith
      · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen v (show y v < w + ε by linarith)
        obtain ⟨k, hk⟩ := N.dense (max (v - δ) (mark z c m)) v (max_lt (by linarith) hmt)
        have hmk : mark z c m < mark z c k := (le_max_right _ _).trans_lt hk.1
        refine ⟨k, ⟨hmk, hk.2⟩, ?_⟩
        have := (N.land m k hmk).2.1 (mark z c k) ⟨hmk.le, le_rfl⟩
        rw [← hy] at this
        refine this.trans_lt (hball ?_)
        have h2 := (le_max_left _ _).trans_lt hk.1
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith [hk.2]⟩
    · intro H
      obtain ⟨v, hv, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hmt.le) N.cont.continuousOn
      refine ⟨v, hv, le_of_forall_pos_lt_add fun ε hε => ?_⟩
      obtain ⟨k, hk, hlt⟩ := H ε hε
      have hτ := (N.land m k hk.1).1
      exact (hmin ⟨hτ.1, hτ.2.trans hk.2.le⟩ : y v ≤ y (τ m k c)).trans_lt hlt
  constructor
  · intro H _ n m hsn hnm hmt
    refine (key n m hnm hmt).1 ((min_iff m hmt _).1 ⟨t, right_mem_Icc.2 hmt.le, H _ ?_⟩)
    have hτ := (N.land n m hnm).1
    exact ⟨hsn.le.trans hτ.1, hτ.2.trans hmt.le⟩
  · intro H u hu
    rcases hu.2.lt_or_eq with hut | rfl
    swap
    · exact le_rfl
    have hst : s < t := hu.1.trans_lt hut
    have inner : ∀ u ∈ Ioo s t, y t ≤ y u := by
      intro u hu
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      have hopen : IsOpen {x | y t - ε < y x} := isOpen_lt continuous_const N.cont
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen t (show y t - ε < y t by linarith)
      obtain ⟨m, hm⟩ := N.dense (max (t - δ) u) t (max_lt (by linarith) hu.2)
      obtain ⟨n, hn⟩ := N.dense s u hu.1
      have hum : u < mark z c m := (le_max_right _ _).trans_lt hm.1
      have hnm : mark z c n < mark z c m := hn.2.trans hum
      obtain ⟨v, hv, hvw⟩ := (min_iff m hm.2 _).2 ((key n m hnm hm.2).2 (H hst n m hn.1 hnm hm.2))
      have h1 := (N.land n m hnm).2.1 u ⟨hn.2.le, hum.le⟩
      rw [← hy] at h1
      have h2 : y t - ε < y v := hball (by
        have h3 := (le_max_left _ _).trans_lt hm.1
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hv.1], by linarith [hv.2]⟩)
      linarith
    have huc : u ∈ closure (Ioo s t) := by rw [closure_Ioo hst.ne]; exact hu
    exact closure_minimal (s := Ioo s t) (t := {x | y t ≤ y x}) inner (isClosed_le continuous_const N.cont) huc

theorem treeRel_symm {y : ℝ → ℝ} {s t : ℝ} (hp : (s, t) ∈ treeRel y) : (t, s) ∈ treeRel y :=
  ⟨hp.1.symm, fun u hu => hp.1 ▸ hp.2 u (by rwa [uIcc_comm])⟩

theorem mem_treeRel_iff {y : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) :
    (s, t) ∈ treeRel y ↔ (∀ u ∈ Icc s t, y s ≤ y u) ∧ (∀ u ∈ Icc s t, y t ≤ y u) := by
  unfold treeRel
  simp only [mem_setOf_eq, uIcc_of_le hst]
  refine ⟨fun H => ⟨H.2, fun u hu => H.1 ▸ H.2 u hu⟩, fun H => ⟨?_, H.1⟩⟩
  exact le_antisymm (H.1 t (right_mem_Icc.2 hst)) (H.2 s (left_mem_Icc.2 hst))

theorem treeRel_indep {τ' : ℕ → ℕ → Contour → ℝ} (N : Nice γ z i τ h c) (N' : Nice γ z i τ' h' c) :
    treeRel (lengthAt γ i h c) = treeRel (lengthAt γ i h' c) := by
  have key : ∀ s t : ℝ, s ≤ t → ((s, t) ∈ treeRel (lengthAt γ i h c) ↔ (s, t) ∈ treeRel (lengthAt γ i h' c)) := by
    intro s t hst
    rw [mem_treeRel_iff hst, mem_treeRel_iff hst, left_iff N, right_iff N, left_iff N', right_iff N']
  ext ⟨s, t⟩
  rcases le_total s t with h1 | h1
  · exact key s t h1
  · exact ⟨fun H => treeRel_symm ((key t s h1).1 (treeRel_symm H)),
      fun H => treeRel_symm ((key t s h1).2 (treeRel_symm H))⟩

/-- One point of `[s,t]` is a minimiser for every good field. -/
theorem common_min (N : Nice γ z i τ h c) {s t : ℝ} (hst : s < t) :
    ∃ v ∈ Icc s t, ∀ h', Nice γ z i τ h' c → ∀ u ∈ Icc s t, lengthAt γ i h' c v ≤ lengthAt γ i h' c u := by
  set d : ℕ → ℝ := fun j => (t - s) / (j + 3) with hd
  have hd0 : ∀ j, 0 < d j := fun j => div_pos (sub_pos.2 hst) (by positivity)
  have hdlim : Tendsto d atTop (𝓝 0) := by
    have h0 := (tendsto_add_atTop_iff_nat 2).2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h1 := h0.const_mul (t - s)
    rw [mul_zero] at h1
    refine h1.congr fun j => ?_
    simp only [hd]
    push_cast
    ring
  have hd3 : ∀ j, 3 * d j ≤ t - s := fun j => by
    have : (3 : ℝ) ≤ j + 3 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    calc 3 * d j ≤ (j + 3) * d j := mul_le_mul_of_nonneg_right this (hd0 j).le
      _ = t - s := by simp only [hd]; field_simp
  choose n hn using fun j => N.dense s (s + d j) (by linarith [hd0 j])
  choose m hm using fun j => N.dense (t - d j) t (by linarith [hd0 j])
  have hnm : ∀ j, mark z c (n j) < mark z c (m j) := fun j => by
    linarith [(hn j).2, (hm j).1, hd3 j, hd0 j]
  have hmem : ∀ j, τ (n j) (m j) c ∈ Icc s t := fun j => by
    have := (N.land _ _ (hnm j)).1
    exact ⟨(hn j).1.le.trans this.1, this.2.trans (hm j).2.le⟩
  obtain ⟨v, hv, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  refine ⟨v, hv, fun h' N' => ?_⟩
  set y := lengthAt γ i h' c with hy
  have inner : ∀ u ∈ Ioo s t, y v ≤ y u := by
    intro u hu
    refine le_of_tendsto ((N'.cont.tendsto v).comp hlim) ?_
    have h1 : ∀ᶠ j in atTop, d j < min (u - s) (t - u) :=
      hdlim.eventually (eventually_lt_nhds (lt_min (sub_pos.2 hu.1) (sub_pos.2 hu.2)))
    filter_upwards [hφ.tendsto_atTop.eventually h1] with j hj
    have hu1 := hj.trans_le (min_le_left _ _)
    have hu2 := hj.trans_le (min_le_right _ _)
    refine (N'.land _ _ (hnm (φ j))).2.1 u ⟨?_, ?_⟩
    · linarith [(hn (φ j)).2]
    · linarith [(hm (φ j)).1]
  intro u hu
  have huc : u ∈ closure (Ioo s t) := by rw [closure_Ioo hst.ne]; exact hu
  exact closure_minimal (s := Ioo s t) (t := {x | y v ≤ y x}) inner (isClosed_le continuous_const N'.cont) huc

/-- The relation of the average of `arctan` over the fields is the relation of any one good field. -/
theorem treeRel_average (ν : Measure PlaneField) [IsProbabilityMeasure ν] (A : ℝ → ℝ)
    (hA : ∀ t, A t = ∫ h, Real.arctan (lengthAt γ i h c t) ∂ν)
    (hm : ∀ t, AEStronglyMeasurable (fun h => lengthAt γ i h c t) ν) (hN : ∀ᵐ h ∂ν, Nice γ z i τ h c)
    (h₀ : PlaneField) (N₀ : Nice γ z i τ h₀ c) : treeRel (lengthAt γ i h₀ c) = treeRel A := by
  have hint : ∀ t, Integrable (fun h => Real.arctan (lengthAt γ i h c t)) ν := fun t => by
    refine Integrable.of_bound (Real.continuous_arctan.comp_aestronglyMeasurable (hm t)) (π / 2)
      (ae_of_all _ fun h => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  have mono : ∀ a b : ℝ, (∀ᵐ h ∂ν, lengthAt γ i h c a ≤ lengthAt γ i h c b) → A a ≤ A b := fun a b H => by
    rw [hA, hA]
    exact integral_mono_ae (hint a) (hint b) (H.mono fun h hh => Real.arctan_strictMono.monotone hh)
  have key : ∀ s t : ℝ, s ≤ t → ((s, t) ∈ treeRel (lengthAt γ i h₀ c) ↔ (s, t) ∈ treeRel A) := by
    intro s t hst
    constructor
    · intro H
      have all : ∀ᵐ h ∂ν, (s, t) ∈ treeRel (lengthAt γ i h c) :=
        hN.mono fun h N => by rw [treeRel_indep N N₀]; exact H
      have all' := all.mono fun h hh => (mem_treeRel_iff hst).1 hh
      rw [mem_treeRel_iff hst]
      exact ⟨fun u hu => mono s u (all'.mono fun h hh => hh.1 u hu),
        fun u hu => mono t u (all'.mono fun h hh => hh.2 u hu)⟩
    · intro H
      rcases hst.lt_or_eq with hlt | rfl
      swap
      · exact ⟨rfl, fun u hu => by
          rw [uIcc_self, mem_singleton_iff] at hu
          rw [hu]⟩
      rw [mem_treeRel_iff hst] at H
      obtain ⟨v, hv, hmin⟩ := common_min N₀ hlt
      have eqA : ∀ a ∈ Icc s t, (∀ u ∈ Icc s t, A a ≤ A u) →
          ∀ᵐ h ∂ν, lengthAt γ i h c a = lengthAt γ i h c v := by
        intro a ha Ha
        have hle : ∀ᵐ h ∂ν, Real.arctan (lengthAt γ i h c v) ≤ Real.arctan (lengthAt γ i h c a) :=
          hN.mono fun h N => Real.arctan_strictMono.monotone (hmin h N a ha)
        have h0 : ∫ h, (Real.arctan (lengthAt γ i h c a) - Real.arctan (lengthAt γ i h c v)) ∂ν = 0 := by
          rw [integral_sub (hint a) (hint v), ← hA, ← hA]
          have h1 := Ha v hv
          have h2 : A v ≤ A a := mono v a (hN.mono fun h N => hmin h N a ha)
          linarith
        have h3 := (integral_eq_zero_iff_of_nonneg_ae (hle.mono fun h hh => sub_nonneg.2 hh)
          ((hint a).sub (hint v))).1 h0
        exact h3.mono fun h hh => Real.arctan_injective (sub_eq_zero.1 hh)
      obtain ⟨h₁, ⟨N₁, e1⟩, e2⟩ := ((hN.and (eqA s (left_mem_Icc.2 hst) H.1)).and
        (eqA t (right_mem_Icc.2 hst) H.2)).exists
      rw [treeRel_indep N₀ N₁, mem_treeRel_iff hst, e1, e2]
      exact ⟨fun u hu => hmin h₁ N₁ u hu, fun u hu => hmin h₁ N₁ u hu⟩
  ext ⟨s, t⟩
  rcases le_total s t with h1 | h1
  · exact key s t h1
  · exact ⟨fun H => treeRel_symm ((key t s h1).1 (treeRel_symm H)),
      fun H => treeRel_symm ((key t s h1).2 (treeRel_symm H))⟩

/-! ### A coupled pair is good -/

theorem ae_nice (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (z : ℕ → ℂ) (hz : DenseRange z) :
    ∃ τ : Side → ℕ → ℕ → Contour → ℝ, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
      (ξ : Ω → Contour), Coupled γ P h ξ → ∀ᵐ x ∂P, (∀ i, Nice γ z i (τ i) (h x) (ξ x)) ∧
        (StrictMono (quantumTime γ (h x) (ξ x)) ∧ Continuous (quantumTime γ (h x) (ξ x)) ∧
          Function.Surjective (quantumTime γ (h x) (ξ x))) ∧ Continuous (ξ x).η ∧ ∀ i, Walky γ z i (h x) (ξ x) := by
  choose τ hτm hτ using fun i n m => MoT.Pf.S20_N2.n20_2 γ hγ z hz n m i
  refine ⟨τ, fun Ω _ P h ξ hC => ?_⟩
  have := hC.prob
  have hξ : ∀ {p : Contour → Prop}, (∀ᵐ c ∂curveLaw γ, p c) → ∀ᵐ x ∂P, p (ξ x) := fun H =>
    ae_of_ae_map hC.curve.1 (by rwa [hC.curve.2])
  have hG : ∀ᵐ x ∂P, GoodWalks γ (h x) (quantumCurve γ (h x) (ξ x))
      (markTimes (quantumCurve γ (h x) (ξ x)) z ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range Fin.elim0) := by
    have H := (MoT.SkB.lemma18_1 γ hγ P h ξ hC z (fun _ => 0) 0).1
    filter_upwards [H] with x hx
    obtain ⟨s, hs⟩ := hx.exists
    rwa [Subsingleton.elim s Fin.elim0] at hs
  have hZ : ∀ᵐ x ∂P, IsPair γ (h x) (quantumCurve γ (h x) (ξ x))
      (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) := by
    obtain ⟨σ, r, -, -, H⟩ := MoT.SkB.thm19_3 γ hγ
    exact (H P h ξ hC).2.1
  have hτP : ∀ᵐ x ∂P, ∀ i n m, (ξ x).through (z n) < (ξ x).through (z m) →
      τ i n m (ξ x) ∈ Icc ((ξ x).through (z n)) ((ξ x).through (z m)) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
    refine ae_of_ae_map (p := fun c : Contour => c.through (z n) < c.through (z m) →
      τ i n m c ∈ Icc (c.through (z n)) (c.through (z m))) hC.curve.1 ?_
    rw [hC.curve.2]
    filter_upwards [hτ i n m] with c hc hlt
    exact (hc hlt).1
  have hN : ∀ᵐ x ∂P, ∀ i n m,
      let η := quantumCurve γ (h x) (ξ x)
      (ξ x).through (z n) < (ξ x).through (z m) →
        coord i (lengthPair γ (h x) η (clock (planeArea γ (h x)) (ξ x) (τ i n m (ξ x)))) =
          coord i (lengthPair γ (h x) η (η.through (z n))) -
            (wallLen γ (h x) (walk (γ ^ 2) η (η.through (z n)) i)
              (Icc 0 ((walk (γ ^ 2) η (η.through (z n)) i).merger (walk (γ ^ 2) η (η.through (z m)) i)).1)).toReal := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
    filter_upwards [MoT.Pf.S20_N20_3.n20_3 γ hγ P h ξ hC z hz n m i (τ i n m) (hτm i n m) (hτ i n m)]
      with x hx η hlt
    exact hx.2 hlt
  have hat : ∀ᵐ x ∂P, ∀ n, (quantumCurve γ (h x) (ξ x)).atMark (z n) :=
    ae_all_iff.2 fun n => MoT.Pf.S17_N17_3.n17_3_once γ hγ P h ξ hC (z n)
  have hcont : ∀ᵐ x ∂P, Continuous (ξ x).η :=
    hξ ((MoT.Pf.S17_N1.n17_1 γ hγ).mono fun c hc => hc.1.1.1)
  filter_upwards [hG, hZ, hτP, hN, hat, hcont, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC,
    MoT.Pf.S17_N17_3.n17_3_area γ hγ P h ξ hC, MoT.Pf.S18_WalkTime.walk_quantum γ hγ P h ξ hC,
    MoT.Pf.S20_N20_4c.n20_4 γ hγ P h ξ hC z hz, n23_4_clock γ hγ Ω P h ξ hC]
    with x G hZx hL hNx hatx hcx hclk harea hwalk h4 hq
  obtain ⟨⟨hqm, hqc, hqs, -⟩, -⟩ := hq
  suffices H : ∀ i, Nice γ z i (τ i) (h x) (ξ x) ∧ Walky γ z i (h x) (ξ x) from
    ⟨fun i => (H i).1, ⟨hqm, hqc, hqs⟩, hcx, fun i => (H i).2⟩
  intro i
  obtain ⟨-, -, -, -, -, θ, hθ, -, hθr⟩ := hclk
  set η : Contour := quantumCurve γ (h x) (ξ x) with hη
  have hcf : MoT.ContourFacts η := harea.2.1
  have hθq : ∀ t, quantumTime γ (h x) (ξ x) t = θ t := fun t => (hθ t).symm
  have hthrough : ∀ k, η.through (z k) = θ (mark z (ξ x) k) := fun k => by
    have e : (ξ x).η ⁻¹' {z k} = {θ.symm (η.through (z k))} := by
      ext r
      have h1 : (ξ x).η r = η.η (θ r) := by rw [hθr]; rfl
      have h2 : θ r ∈ η.η ⁻¹' {z k} ↔ θ r = η.through (z k) := by rw [hatx k]; rfl
      rw [mem_preimage, mem_singleton_iff, h1]
      exact h2.trans ⟨fun hh => (by rw [← hh, θ.symm_apply_apply] : r = θ.symm (η.through (z k))),
        fun hh => by rw [show r = θ.symm (η.through (z k)) from hh, θ.apply_symm_apply]⟩
    have : mark z (ξ x) k = θ.symm (η.through (z k)) := by
      change sInf ((ξ x).η ⁻¹' {z k}) = _
      rw [e, csInf_singleton]
    rw [this, θ.apply_symm_apply]
  have hw : ∀ k, walk (γ ^ 2) η (η.through (z k)) i = mwalk γ z i (ξ x) k := fun k => by
    have e1 : η.η (η.through (z k)) = z k := by
      have : η.through (z k) ∈ η.η ⁻¹' {z k} := by rw [hatx k]; rfl
      exact this
    have := hwalk (η.through (z k)) (by rw [e1]; exact hatx k) i
    rwa [e1] at this
  set S : Set ℝ := markTimes η z ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range Fin.elim0 with hS
  have hmarkS : ∀ k, η.through (z k) ∈ S := fun k => Or.inl (Or.inl ⟨k, rfl⟩)
  have hy : ∀ t, lengthAt γ i (h x) (ξ x) t = coord i (lengthPair γ (h x) η (θ t)) := fun t => by
    rw [← hθq]
    rfl
  have W : Walky γ z i (h x) (ξ x) := by
    refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, fun n m hnm => ?_⟩
    · rw [← hw n, (G.ends _ (hmarkS n) i).1]
      exact OnePoint.coe_ne_infty _
    · rw [← hw n]
      exact (G.ends _ (hmarkS n) i).2.1
    · rw [← hw n]
      exact (G.common _ (hmarkS n) i).1
    · have hst : η.through (z n) < η.through (z m) := by
        rw [hthrough, hthrough]
        exact θ.strictMono hnm
      rw [← hw n, ← hw m]
      exact G.merge _ (hmarkS n) _ (hmarkS m) hst.ne i
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, W⟩
  · have h1 : Continuous fun v => coord i (lengthPair γ (h x) η v) := by
      cases i
      · exact continuous_fst.comp hZx.1
      · exact continuous_snd.comp hZx.1
    refine (h1.comp hqc).congr fun t => ?_
    rfl
  · intro a b hab
    obtain ⟨a', ha1, ha2⟩ := exists_between hab
    obtain ⟨b', hb1, hb2⟩ := exists_between ha2
    obtain ⟨k, hk⟩ := MoT.Pf.S20_N20_4.dense_visits hcf hz hatx (θ.strictMono hb1)
    rw [hthrough] at hk
    exact ⟨k, ha1.trans_le (θ.le_iff_le.1 hk.1), (θ.le_iff_le.1 hk.2).trans_lt hb2⟩
  · intro n a
    rw [← hw n]
    exact (G.common _ (hmarkS n) i).2.1 a
  · intro n a b ha hab hb
    rw [← hw n]
    exact (G.common _ (hmarkS n) i).2.2.1 a b ha hab hb
  · intro n b hb
    rw [← hw n]
    exact (G.common _ (hmarkS n) i).2.2.2.1 b hb
  · intro n m hnm
    have hst : η.through (z n) < η.through (z m) := by
      rw [hthrough, hthrough]
      exact θ.strictMono hnm
    have hτI := hL i n m hnm
    have hmAB := (G.merge _ (hmarkS n) _ (hmarkS m) hst.ne i).1
    have h4' := h4 n m i hst
    have h3 := hNx i n m hnm
    rw [← hθ] at h3
    rw [hw n, hw m] at hmAB h4' h3
    have hτv : lengthAt γ i (h x) (ξ x) (τ i n m (ξ x)) =
        lengthAt γ i (h x) (ξ x) (mark z (ξ x) n) -
          (wallLen γ (h x) (mwalk γ z i (ξ x) n)
            (Icc 0 ((mwalk γ z i (ξ x) n).merger (mwalk γ z i (ξ x) m)).1)).toReal := by
      rw [hy, hy, h3, hthrough n]
    refine ⟨hτI, fun u hu => ?_, ⟨hmAB.1, hmAB.2.1⟩, hτv, ?_⟩
    · have hmem : θ u ∈ Icc (η.through (z n)) (η.through (z m)) := by
        rw [hthrough, hthrough]
        exact ⟨θ.monotone hu.1, θ.monotone hu.2⟩
      have := h4'.1.2 ⟨θ u, hmem, rfl⟩
      rw [hτv, hy, hy, ← hthrough n]
      exact this
    · rw [hτv, hy, hy, ← hthrough n, ← hthrough m]
      exact h4'.2

/-! ### The common minimiser as a measurable continuous function of the curve -/

/-- The rational grid point below `t`. -/
def grid (n : ℕ) (t : ℝ) : ℚ := (⌊t * (n + 1)⌋ : ℚ) / (n + 1)

theorem tendsto_grid (t : ℝ) : Tendsto (fun n => (grid n t : ℝ)) atTop (𝓝 t) := by
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 : Tendsto (fun n : ℕ => t - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_) (fun n => ?_)
  all_goals
    have hn : (0 : ℝ) < n + 1 := by positivity
    have e : (grid n t : ℝ) = (⌊t * (n + 1)⌋ : ℝ) / (n + 1) := by
      simp only [grid]; push_cast; ring
    rw [e]
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn]
    exact (Int.lt_floor_add_one _).le
  · rw [div_le_iff₀ hn]
    exact Int.floor_le _

/-- A measurable continuous function of `c` that agrees with `f c` whenever `f c` is continuous and agrees with the
measurable `a c` on the rationals. -/
theorem exists_cont_version {X : Type} [MeasurableSpace X] (a : ℚ → X → ℝ × ℝ) (ha : ∀ q, Measurable (a q)) :
    ∃ A : X → ℝ → ℝ × ℝ, Measurable A ∧ (∀ x, Continuous (A x)) ∧
      ∀ x (f : ℝ → ℝ × ℝ), Continuous f → (∀ q : ℚ, a q x = f q) → A x = f := by
  set G : Set X := {x | ∀ K m : ℕ, ∃ d : ℕ, ∀ p q : ℚ, |(p : ℝ)| ≤ K → |(q : ℝ)| ≤ K →
    |(p : ℝ) - q| < 1 / (d + 1) → dist (a p x) (a q x) ≤ 1 / (m + 1)} with hG
  have hGm : MeasurableSet G := by
    have e : G = ⋂ K : ℕ, ⋂ m : ℕ, ⋃ d : ℕ, ⋂ p : ℚ, ⋂ q : ℚ, {x | |(p : ℝ)| ≤ K → |(q : ℝ)| ≤ K →
        |(p : ℝ) - q| < 1 / (d + 1) → dist (a p x) (a q x) ≤ 1 / (m + 1)} := by
      ext x
      simp [hG]
    rw [e]
    refine .iInter fun K => .iInter fun m => .iUnion fun d => .iInter fun p => .iInter fun q => ?_
    by_cases h1 : |(p : ℝ)| ≤ K
    swap
    · simp [h1]
    by_cases h2 : |(q : ℝ)| ≤ K
    swap
    · simp [h2]
    by_cases h3 : |(p : ℝ) - q| < 1 / (d + 1)
    swap
    · simp only [h3, IsEmpty.forall_iff, implies_true, setOf_true, MeasurableSet.univ]
    simp only [h1, h2, h3, true_implies]
    exact measurableSet_le ((ha p).dist (ha q)) measurable_const
  have gridK : ∀ t : ℝ, ∀ K : ℕ, |t| + 1 < K → ∀ᶠ n in atTop, |(grid n t : ℝ)| ≤ K := fun t K hK => by
    have := (tendsto_grid t).abs.eventually (eventually_lt_nhds (show |t| < (K : ℝ) by linarith))
    exact this.mono fun n hn => hn.le
  have cauchy : ∀ x ∈ G, ∀ t : ℝ, ∃ l, Tendsto (fun n => a (grid n t) x) atTop (𝓝 l) := by
    intro x hx t
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨K, hK⟩ := exists_nat_gt (|t| + 1)
    obtain ⟨d, hd⟩ := hx K m
    have hclose : ∀ᶠ n in atTop, |(grid n t : ℝ)| ≤ K ∧ |(grid n t : ℝ) - t| < 1 / (d + 1) / 2 := by
      refine (gridK t K hK).and ?_
      have := Metric.tendsto_nhds.1 (tendsto_grid t) (1 / (d + 1) / 2) (by positivity)
      simpa [Real.dist_eq] using this
    obtain ⟨N, hN⟩ := eventually_atTop.1 hclose
    refine ⟨N, fun p hp q hq => ?_⟩
    refine (hd _ _ (hN p hp).1 (hN q hq).1 ?_).trans_lt hm
    have h1 := abs_sub_lt_iff.1 (hN p hp).2
    have h2 := abs_sub_lt_iff.1 (hN q hq).2
    rw [abs_sub_lt_iff]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  set A : X → ℝ → ℝ × ℝ := fun x t => if x ∈ G then limUnder atTop (fun n => a (grid n t) x) else 0 with hA
  have hlim : ∀ x ∈ G, ∀ t, Tendsto (fun n => a (grid n t) x) atTop (𝓝 (A x t)) := by
    intro x hx t
    simp only [hA, if_pos hx]
    exact tendsto_nhds_limUnder (cauchy x hx t)
  refine ⟨A, ?_, ?_, ?_⟩
  · refine measurable_pi_iff.2 fun t => ?_
    refine measurable_of_tendsto_metrizable (f := fun n x => if x ∈ G then a (grid n t) x else 0)
      (fun n => (ha _).ite hGm measurable_const) (tendsto_pi_nhds.2 fun x => ?_)
    by_cases hx : x ∈ G
    · simpa only [if_pos hx] using hlim x hx t
    · simp only [hA, if_neg hx]
      exact tendsto_const_nhds
  · intro x
    by_cases hx : x ∈ G
    swap
    · have : A x = fun _ => 0 := funext fun t => by simp only [hA, if_neg hx]
      rw [this]
      exact continuous_const
    refine Metric.continuous_iff.2 fun t ε hε => ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨K, hK⟩ := exists_nat_gt (|t| + 2)
    obtain ⟨d, hd⟩ := hx K m
    have hd0 : (0 : ℝ) < 1 / (d + 1) := by positivity
    refine ⟨min 1 (1 / (d + 1) / 2), lt_min one_pos (by positivity), fun t' ht' => ?_⟩
    rw [Real.dist_eq] at ht'
    have ht1 := ht'.trans_le (min_le_left _ _)
    have ht2 := ht'.trans_le (min_le_right _ _)
    have hK' : |t'| + 1 < K := by
      have := abs_sub_abs_le_abs_sub t' t
      linarith
    have hK0 : |t| + 1 < K := by linarith
    refine lt_of_le_of_lt (le_of_tendsto ((hlim x hx t').dist (hlim x hx t)) ?_) hm
    have hsub : Tendsto (fun n => |(grid n t' : ℝ) - grid n t|) atTop (𝓝 |t' - t|) :=
      ((tendsto_grid t').sub (tendsto_grid t)).abs
    filter_upwards [gridK t' K hK', gridK t K hK0,
      hsub.eventually (eventually_lt_nhds (show |t' - t| < 1 / (d + 1) by linarith))] with n h1 h2 h3
    exact hd _ _ h1 h2 h3
  · intro x f hf hq
    have hxG : x ∈ G := by
      intro K m
      have huc : UniformContinuousOn f (Icc (-(K : ℝ)) K) :=
        isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
      obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff_le.1 huc (1 / (m + 1)) (by positivity)
      obtain ⟨d, hd⟩ := exists_nat_one_div_lt hδ
      refine ⟨d, fun p q hp hq' hpq => ?_⟩
      rw [hq, hq]
      refine H _ (abs_le.1 hp) _ (abs_le.1 hq') ?_
      rw [Real.dist_eq]
      exact (hpq.trans hd).le
    funext t
    refine tendsto_nhds_unique (hlim x hxG t) ?_
    simp only [hq]
    exact (hf.tendsto t).comp (tendsto_grid t)

theorem prob_cone (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : IsProbabilityMeasure (coneField γ (4 - γ ^ 2)) := by
  obtain ⟨P, hC⟩ := exists_coupled hγ
  have := hC.prob
  rw [← hC.field.2]
  exact (Measure.isProbabilityMeasure_map_iff hC.field.1).2 inferInstance

/-- The length at an area time is measurable in the pair of curve and field. -/
theorem aemeas_lengthAt (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (i : Side) (t : ℝ) (P : Measure (Contour × PlaneField))
    (hC : Coupled γ P Prod.snd Prod.fst) (hc : ∀ᵐ p ∂P, Continuous p.1.η) :
    AEMeasurable (fun p : Contour × PlaneField => lengthAt γ i p.2 p.1 t) P := by
  obtain ⟨σ, r, -, -, H⟩ := MoT.SkB.thm19_3 γ hγ
  have HP := H P Prod.snd Prod.fst hC
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → Contour × PlaneField → ℝ × ℝ,
      ∀ u p, Z u p = lengthPair γ p.2 (quantumCurve γ p.2 p.1) u := ⟨_, fun _ _ => rfl⟩
  have eZ : (fun u p => Z u p) = fun u (p : Contour × PlaneField) => lengthPair γ p.2 (quantumCurve γ p.2 p.1) u :=
    funext fun u => funext fun p => hZ u p
  have hB : BrownianPair σ r Z P := by
    have e : Z = fun u (p : Contour × PlaneField) => lengthPair γ p.2 (quantumCurve γ p.2 p.1) u := eZ
    rw [e]
    exact HP.1
  have hZm : ∀ u, AEMeasurable (Z u) P := fun u => hB.meas u
  have hZc : ∀ᵐ p ∂P, Continuous fun u => Z u p := hB.cont
  obtain ⟨q, hq⟩ : ∃ q : Contour × PlaneField → ℝ,
      q = fun p => Pf.S17_N7.qclock (planeArea γ p.2) (fun r => p.1.η r) t := ⟨_, rfl⟩
  have hcm : ∀ r : ℚ, Measurable fun p : Contour × PlaneField => p.1.η (r : ℝ) := fun r =>
    (IGBlueprint.Lib.N32_2Fin.meas_eval (r : ℝ)).comp (measurable_fst : Measurable (Prod.fst : Contour × PlaneField → Contour))
  have hgm : Measurable fun p : Contour × PlaneField => p.2 := measurable_snd
  have hqm0 := Pf.S17_N7.measurable_qclock (α := Contour × PlaneField) (γ := γ) hγ (fun p => p.2) hgm
    (fun p r => p.1.η (r : ℝ)) hcm t
  have hqm : Measurable q := by
    rw [hq]
    exact hqm0
  have h1 : ∀ n : ℕ, AEMeasurable (fun p => Z (grid n (q p)) p) P := by
    intro n
    set Zm : ℤ → Contour × PlaneField → ℝ × ℝ :=
      fun k => (hZm (((k : ℚ) / (n + 1) : ℚ) : ℝ)).mk _ with hZmk
    have hm : Measurable fun w : ℤ × (Contour × PlaneField) => Zm w.1 w.2 :=
      measurable_from_prod_countable_right fun k =>
        show Measurable ((hZm (((k : ℚ) / (n + 1) : ℚ) : ℝ)).mk _) from (hZm _).measurable_mk
    have hK : Measurable fun p => ⌊q p * (n + 1)⌋ := Int.measurable_floor.comp (hqm.mul_const _)
    refine (hm.comp (hK.prodMk measurable_id)).aemeasurable.congr ?_
    have : ∀ᵐ p ∂P, ∀ k : ℤ, Z (((k : ℚ) / (n + 1) : ℚ) : ℝ) p = Zm k p :=
      ae_all_iff.2 fun k => (hZm _).ae_eq_mk
    exact this.mono fun p hp => (hp _).symm
  have h2 : AEMeasurable (fun p => Z (q p) p) P :=
    aemeasurable_of_tendsto_metrizable_ae atTop h1
      (hZc.mono fun p hp => (hp.tendsto (q p)).comp (tendsto_grid (q p)))
  have h3 : AEMeasurable (fun p => coord i (Z (q p) p)) P := by
    cases i
    · exact h2.fst
    · exact h2.snd
  refine h3.congr (hc.mono fun p hp => ?_)
  have e : q p = quantumTime γ p.2 p.1 t := by
    rw [hq]
    exact Pf.S17_N7.qclock_eq _ _ hp t
  show coord i (Z (q p) p) = lengthAt γ i p.2 p.1 t
  rw [hZ, e]
  rfl

/-- The relation in area time is the tree relation of the length read in area time. -/
theorem areaRel_eq_treeRel (γ : ℝ) (i : Side) (h : PlaneField) (c : Contour) (hqm : StrictMono (quantumTime γ h c))
    (hqc : Continuous (quantumTime γ h c)) : areaRel γ i h c = treeRel (lengthAt γ i h c) := by
  set q := quantumTime γ h c with hqdef
  set Z : ℝ → ℝ := fun u => coord i (lengthPair γ h (quantumCurve γ h c) u) with hZ
  have e1 : areaRel γ i h c = {p | (q p.1, q p.2) ∈ treeRel Z} := rfl
  have e2 : lengthAt γ i h c = Z ∘ q := rfl
  rw [e1, e2]
  ext ⟨s, t⟩
  have himg : q '' uIcc s t = uIcc (q s) (q t) := by
    have key : ∀ a b : ℝ, a ≤ b → q '' Icc a b = Icc (q a) (q b) := fun a b hab => by
      refine subset_antisymm ?_ (intermediate_value_Icc hab hqc.continuousOn)
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨hqm.monotone hv.1, hqm.monotone hv.2⟩
    rcases le_total s t with h1 | h1
    · rw [uIcc_of_le h1, uIcc_of_le (hqm.monotone h1), key s t h1]
    · rw [uIcc_of_ge h1, uIcc_of_ge (hqm.monotone h1), key t s h1]
  simp only [treeRel, mem_setOf_eq, Function.comp_apply, ← himg, forall_mem_image]

/-- **23.4 (a).** The two relations are those of one measurable continuous version of the common minimiser. -/
theorem min_main (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ A : Contour → ℝ → ℝ × ℝ, Measurable A ∧ (∀ c, Continuous (A c)) ∧ (∀ᵐ c ∂Sfc.curveLaw γ, A c = pairA γ c) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour),
        Sfc.Coupled γ P h ξ → ∀ᵐ x ∂P, ∀ i, areaRel γ i (h x) (ξ x) = relOf A i (ξ x) := by
  have := prob_cone γ hγ
  have := prob_curveLaw γ hγ
  set ν := coneField γ (4 - γ ^ 2) with hνdef
  set μ := curveLaw γ with hμdef
  obtain ⟨z, hz⟩ := TopologicalSpace.exists_dense_seq ℂ
  obtain ⟨τ, hτ⟩ := ae_nice γ hγ z hz
  have hC : Coupled γ (μ.prod ν) Prod.snd Prod.fst := by
    refine ⟨inferInstance, ⟨measurable_snd.aemeasurable, ?_⟩, ⟨measurable_fst.aemeasurable, ?_⟩,
      (indepFun_prod measurable_id measurable_id).symm⟩
    · simp [Measure.map_snd_prod, ν]
    · simp [Measure.map_fst_prod, μ]
  have hN := hτ _ (μ.prod ν) Prod.snd Prod.fst hC
  have hym : ∀ (i : Side) (t : ℝ), AEMeasurable (fun p : Contour × PlaneField => lengthAt γ i p.2 p.1 t) (μ.prod ν) :=
    fun i t => aemeas_lengthAt γ hγ i t _ hC (hN.mono fun p hp => hp.2.2.1)
  -- the average on the rationals, measurable in the curve
  set f : Side → ℚ → Contour × PlaneField → ℝ := fun i r => (hym i r).mk _ with hf
  set a : Side → ℚ → Contour → ℝ := fun i r c => ∫ h, Real.arctan (f i r (c, h)) ∂ν with ha
  have ham : ∀ i r, Measurable (a i r) := fun i r =>
    ((Real.continuous_arctan.measurable.comp (hym i r).measurable_mk).stronglyMeasurable.integral_prod_right').measurable
  obtain ⟨A, hAm, hAc, hAf⟩ := exists_cont_version (fun r c => (a .left r c, a .right r c))
    (fun r => (ham .left r).prodMk (ham .right r))
  have good : ∀ᵐ c ∂μ, (∀ (i : Side) (r : ℚ), ∀ᵐ h ∂ν, lengthAt γ i h c r = f i r (c, h)) ∧
      ∀ᵐ h ∂ν, (∀ i, Nice γ z i (τ i) h c) ∧ Continuous (quantumTime γ h c) := by
    have h1 : ∀ i : Side, ∀ r : ℚ, ∀ᵐ c ∂μ, ∀ᵐ h ∂ν, lengthAt γ i h c r = f i r (c, h) := fun i r =>
      Measure.ae_ae_of_ae_prod (hym i r).ae_eq_mk
    have h2 : ∀ᵐ c ∂μ, ∀ (i : Side) (r : ℚ), ∀ᵐ h ∂ν, lengthAt γ i h c r = f i r (c, h) := by
      have hl := ae_all_iff.2 (h1 .left)
      have hr := ae_all_iff.2 (h1 .right)
      filter_upwards [hl, hr] with c h3 h4 i
      cases i
      exacts [h3, h4]
    refine h2.and (Measure.ae_ae_of_ae_prod (p := fun p : Contour × PlaneField =>
      (∀ i, Nice γ z i (τ i) p.2 p.1) ∧ Continuous (quantumTime γ p.2 p.1)) (hN.mono fun p hp => ⟨hp.1, hp.2.1.2.1⟩))
  have main : ∀ᵐ c ∂μ, A c = pairA γ c ∧
      ∀ (i : Side) (h₀ : PlaneField), Nice γ z i (τ i) h₀ c → treeRel (lengthAt γ i h₀ c) = treeRel (fun t => coord i (A c t)) := by
    filter_upwards [good] with c hc
    obtain ⟨hrat, hgood⟩ := hc
    have hyc : ∀ i t, AEStronglyMeasurable (fun h => lengthAt γ i h c t) ν := by
      intro i t
      refine (aemeasurable_of_tendsto_metrizable_ae (f := fun n h => lengthAt γ i h c (grid n t)) atTop
        (fun n => ?_) (hgood.mono fun h hh => ((hh.1 i).cont.tendsto t).comp (tendsto_grid t))).aestronglyMeasurable
      have : AEMeasurable (fun h => f i (grid n t) (c, h)) ν :=
        ((hym i _).measurable_mk.comp measurable_prodMk_left).aemeasurable
      exact this.congr ((hrat i _).mono fun h hh => hh.symm)
    have hcont : ∀ i, Continuous fun t => ∫ h, Real.arctan (lengthAt γ i h c t) ∂ν := by
      intro i
      refine continuous_of_dominated (bound := fun _ => π / 2)
        (fun t => Real.continuous_arctan.comp_aestronglyMeasurable (hyc i t))
        (fun t => ae_of_all _ fun h => ?_) (integrable_const _)
        (hgood.mono fun h hh => Real.continuous_arctan.comp (hh.1 i).cont)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    have hAeq : A c = pairA γ c := by
      refine hAf c (pairA γ c) ((hcont .left).prodMk (hcont .right)) fun r => ?_
      have e : ∀ i, a i r c = ∫ h, Real.arctan (lengthAt γ i h c r) ∂ν := fun i =>
        integral_congr_ae ((hrat i r).mono fun h hh => by simp only [hh])
      exact Prod.ext (e .left) (e .right)
    refine ⟨hAeq, fun i h₀ N₀ => ?_⟩
    refine treeRel_average ν _ (fun t => ?_) (hyc i) (hgood.mono fun h hh => hh.1 i) h₀ N₀
    rw [hAeq]
    cases i <;> rfl
  refine ⟨A, hAm, hAc, main.mono fun c hc => hc.1, fun Ω _ P h ξ hC' => ?_⟩
  have hξ : ∀ᵐ x ∂P, A (ξ x) = pairA γ (ξ x) ∧ ∀ (i : Side) (h₀ : PlaneField), Nice γ z i (τ i) h₀ (ξ x) →
      treeRel (lengthAt γ i h₀ (ξ x)) = treeRel (fun t => coord i (A (ξ x) t)) :=
    ae_of_ae_map (p := fun c => A c = pairA γ c ∧ ∀ (i : Side) (h₀ : PlaneField), Nice γ z i (τ i) h₀ c →
      treeRel (lengthAt γ i h₀ c) = treeRel (fun t => coord i (A c t))) hC'.curve.1 (by rw [hC'.curve.2]; exact main)
  filter_upwards [hτ Ω P h ξ hC', hξ] with x hx hxA i
  obtain ⟨hNx, ⟨hqm, hqc, hqs⟩, -, -⟩ := hx
  change _ = treeRel (fun t => coord i (A (ξ x) t))
  rw [← hxA.2 i (h x) (hNx i)]
  rw [areaRel_eq_treeRel γ i (h x) (ξ x) hqm hqc]

end MoT.N23
