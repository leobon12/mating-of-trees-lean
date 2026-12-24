import MoT.S35S2B
import MoT.Pf.S27_F5

/-!
# Piece 35.S2, part C: a pinch seen from the other bank (deterministic)

* `fill`: a place `w` of a bank which lies on no open bank of a bead is the sum of the banks of the beads before it.
* `cross`: the contour of the forest at the time `t` and the place `w` of the real bank are one pinch iff `y` is at its minimum at `t` and
  `w = -y_t`.
* `left_inf`: the infimum of the left limits. `low_iff`: the added forest is on its line iff its left limit is at the minimum.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S2

open MoT.Lev MoT.S33J1

variable {x y : ℝ≥0 → ℝ} {J : Set ℕ} {lo hi d l h : ℕ → ℝ} {s t t' : ℝ≥0} {w : ℝ}

/-- The null complement gives density. -/
theorem dense_of_null (hn : volume (Ioi (0 : ℝ) \ ⋃ i ∈ J, Ioo (l i) (h i)) = 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ i ∈ J, a < h i ∧ l i < b := by
  by_contra hc
  push Not at hc
  have h1 : Ioo a b ⊆ Ioi (0 : ℝ) \ ⋃ i ∈ J, Ioo (l i) (h i) := fun z hz => by
    refine ⟨ha.trans_lt hz.1, fun h2 => ?_⟩
    simp only [mem_iUnion] at h2
    obtain ⟨i, hi, h3⟩ := h2
    linarith [hc i hi (hz.1.trans h3.2), h3.1, hz.2]
  have h2 := measure_mono_null h1 hn
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
  linarith

theorem ind_le {S T : Set ℕ} {f : ℕ → ℝ} (h : S ⊆ T) (h0 : ∀ j ∈ T, 0 ≤ f j) (j : ℕ) : S.indicator f j ≤ T.indicator f j := by
  by_cases h1 : j ∈ S
  · rw [indicator_of_mem h1, indicator_of_mem (h h1)]
  · rw [indicator_of_notMem h1]; exact indicator_nonneg h0 j

/-- **A place on no open bank is the sum of the banks before it.** -/
theorem fill (hl : ∀ i ∈ J, 0 ≤ l i) (hlt : ∀ i ∈ J, l i < h i) (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → h i ≤ l j ∨ h j ≤ l i)
    (hn : volume (Ioi (0 : ℝ) \ ⋃ i ∈ J, Ioo (l i) (h i)) = 0) (hw : 0 ≤ w) (ho : ∀ i ∈ J, w ≤ l i ∨ h i ≤ w) :
    HasSum ({i | i ∈ J ∧ h i ≤ w}.indicator fun i => h i - l i) w := by
  set A : ℕ → Set ℝ := fun i => if i ∈ J ∧ h i ≤ w then Ioo (l i) (h i) else ∅ with hA
  have hAm : ∀ i, MeasurableSet (A i) := fun i => by simp only [hA]; split_ifs <;> measurability
  have hAd : Pairwise (Function.onFun Disjoint A) := fun i j hij => by
    simp only [Function.onFun, hA]
    split_ifs with h1 h2 h2
    · refine disjoint_left.2 fun z hz hz' => ?_
      rcases hd i h1.1 j h2.1 hij with h3 | h3 <;> linarith [hz.1, hz.2, hz'.1, hz'.2]
    all_goals simp
  have h1 : volume (⋃ i, A i) = ENNReal.ofReal w := by
    refine le_antisymm ?_ ?_
    · refine (measure_mono (t := Ioo 0 w) (iUnion_subset fun i => ?_)).trans (by rw [Real.volume_Ioo, sub_zero])
      simp only [hA]
      split_ifs with h1
      · exact Ioo_subset_Ioo (hl i h1.1) h1.2
      · exact empty_subset _
    · have h2 : Ioo 0 w ⊆ (⋃ i, A i) ∪ (Ioi (0 : ℝ) \ ⋃ i ∈ J, Ioo (l i) (h i)) := fun z hz => by
        by_cases h3 : z ∈ ⋃ i ∈ J, Ioo (l i) (h i)
        · left
          simp only [mem_iUnion] at h3 ⊢
          obtain ⟨i, hi, h4⟩ := h3
          refine ⟨i, ?_⟩
          rcases ho i hi with h5 | h5
          · linarith [h4.1, hz.2]
          · simp only [hA]; rw [ite_eq_left ⟨hi, h5⟩]; exact h4
        · exact .inr ⟨hz.1, h3⟩
      calc ENNReal.ofReal w = volume (Ioo 0 w) := by rw [Real.volume_Ioo, sub_zero]
        _ ≤ _ := measure_mono h2
        _ ≤ _ := measure_union_le _ _
        _ = _ := by rw [hn, add_zero]
  rw [measure_iUnion hAd hAm] at h1
  have h2 : ∀ i, volume (A i) = ENNReal.ofReal ({i | i ∈ J ∧ h i ≤ w}.indicator (fun i => h i - l i) i) := fun i => by
    simp only [hA, indicator, mem_ofPred_eq]
    split_ifs with h3
    · exact Real.volume_Ioo
    · simp
  have h0 : ∀ i, 0 ≤ {i | i ∈ J ∧ h i ≤ w}.indicator (fun i => h i - l i) i := fun i =>
    indicator_nonneg (fun i hi => (sub_pos.2 (hlt i hi.1)).le) i
  have h4 : ∑' i, volume (A i) ≠ ⊤ := by rw [h1]; exact ENNReal.ofReal_ne_top
  have h5 := (ENNReal.summable_toReal h4).hasSum
  rw [← ENNReal.tsum_toReal_eq fun i => ENNReal.ne_top_of_tsum_ne_top h4 i, h1, ENNReal.toReal_ofReal hw] at h5
  exact h5.congr_fun fun i => by rw [h2, ENNReal.toReal_ofReal (h0 i)]

/-- **The pinches of the two banks.** `(l i, h i)` are the real banks of the beads on the whole real bank. -/
theorem Reads.cross (R : Reads x y J lo hi d) (hl : ∀ i ∈ J, HasSum ({j | j ∈ J ∧ hi j ≤ lo i}.indicator d) (l i))
    (hh : ∀ i ∈ J, h i = l i + d i)
    (hf : (∀ i ∈ J, w ≤ l i ∨ h i ≤ w) → HasSum ({i | i ∈ J ∧ h i ≤ w}.indicator d) w) (t : ℝ≥0) :
    ((∀ v ∈ jumps x, height x v t = 0 ∨ height x v t = jump x v) ∧
      ∀ i ∈ J, (lineCoord x t ≤ lo i ∧ w ≤ l i) ∨ (hi i ≤ lineCoord x t ∧ h i ≤ w)) ↔ y t = infOn y 0 t ∧ w = -y t := by
  have hset : {i | i ∈ J ∧ lineTime x (hi i) ≤ t} = {i | i ∈ J ∧ hi i ≤ lineCoord x t} := by
    ext i
    exact and_congr_right fun hi' => by rw [← not_lt, ← not_lt, R.line_lt hi']
  have hrem := R.removed t
  rw [hset] at hrem
  have hd0 : ∀ i ∈ J, 0 ≤ d i := fun i hi' => (R.d_pos i hi').le
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : y t = infOn y 0 t := (R.pinch_iff t).2 ⟨h1, fun i hi' => (h2 i hi').imp And.left And.left⟩
    refine ⟨h3, ?_⟩
    have h4 := hf fun i hi' => (h2 i hi').imp And.right And.right
    have h5 : {i | i ∈ J ∧ h i ≤ w} = {i | i ∈ J ∧ hi i ≤ lineCoord x t} := by
      ext i
      refine and_congr_right fun hi' => ?_
      have a1 := R.lo_lt i hi'
      have a2 := R.d_pos i hi'
      have a3 := hh i hi'
      rcases h2 i hi' with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨fun h6 => by linarith, fun h6 => by linarith⟩
      · exact ⟨fun _ => a, fun _ => b⟩
    rw [h5] at h4
    rw [h3]; exact h4.unique hrem
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := (R.pinch_iff t).1 h1
    rw [← h1, ← h2] at hrem
    refine ⟨h3, fun i hi' => ?_⟩
    rcases h4 i hi' with h5 | h5
    · refine .inl ⟨h5, hasSum_le (fun j => ?_) hrem (hl i hi')⟩
      exact ind_le (S := {i | i ∈ J ∧ hi i ≤ lineCoord x t}) (T := {j | j ∈ J ∧ hi j ≤ lo i}) (fun j hj => ⟨hj.1, hj.2.trans h5⟩) (fun j hj => hd0 j hj.1) j
    · refine .inr ⟨h5, ?_⟩
      rw [hh i hi']
      refine hasSum_le (fun j => ?_) ((hl i hi').add (hasSum_ite_eq i (d i))) hrem
      have a1 := R.lo_lt i hi'
      by_cases hj : j = i
      · subst hj
        rw [indicator_of_notMem fun h6 => absurd h6.2 (not_le.2 a1), indicator_of_mem (s := {i | i ∈ J ∧ hi i ≤ lineCoord x t}) ⟨hi', h5⟩]
        simp
      · rw [ite_eq_right hj, add_zero]
        exact ind_le (S := {j | j ∈ J ∧ hi j ≤ lo i}) (T := {i | i ∈ J ∧ hi i ≤ lineCoord x t}) (fun j hj => ⟨hj.1, hj.2.trans (a1.le.trans h5)⟩) (fun j hj => hd0 j hj.1) j

/-! ## The added forest -/

variable {g : ℝ≥0 → ℝ}

/-- The infimum of the left limits on `(s,t]` is the infimum of the values on `[s,t]`. -/
theorem left_inf (hg : IsGoodPath g) (hst : s < t) : IsGLB (Function.leftLim g '' Ioc s t) (infOn g s t) := by
  constructor
  · rintro _ ⟨q, hq, rfl⟩
    exact le_left hg.cadlag hq.1 fun r hr => inf_le hg.cadlag ⟨hr.1, hr.2.le.trans hq.2⟩
  · intro m hm
    refine le_csInf ⟨_, s, ⟨le_rfl, hst.le⟩, rfl⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    rcases hq.2.eq_or_lt with rfl | h1
    · have h2 : 0 ≤ g q - Function.leftLim g q := hg.up q
      linarith [hm ⟨q, ⟨hst, le_rfl⟩, rfl⟩]
    · by_contra h2
      obtain ⟨c, c1, c2⟩ := exists_between (not_le.1 h2)
      have h3 : ∀ᶠ r in 𝓝[>] q, g r < c := (hg.cadlag.isRightContinuous q).eventually (gt_mem_nhds c1)
      obtain ⟨b, hb, hb'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' h1).1 h3
      obtain ⟨r, r1, r2⟩ := exists_between (lt_min hb h1)
      have h4 : Function.leftLim g r ≤ c := by
        have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨q, r1⟩
        refine le_of_tendsto (hg.cadlag.tendsto_nhdsLT_leftLim r) ?_
        filter_upwards [Ioo_mem_nhdsLT r1] with z hz
        exact (show g z < c from hb' ⟨hz.1, hz.2.trans (r2.trans_le (min_le_left _ _))⟩).le
      linarith [hm ⟨r, ⟨hq.1.trans_lt r1, (r2.trans_le (min_le_right _ _)).le⟩, rfl⟩]

/-- **The forest is on its line** iff the left limit is the minimum. -/
theorem low_iff (hg : IsGoodPath g) (t : ℝ≥0) :
    (∀ v ∈ jumps g, height g v t = 0 ∨ height g v t = jump g v) ↔ Function.leftLim g t = infOn g 0 t := by
  have h1 := MoT.Pf.S27_F5.f5_vertical_left hg t
  have h0 : ∀ r : jumps g, 0 ≤ if (r : ℝ≥0) < t then height g r t else 0 := fun r => by
    split_ifs
    · exact (height_mem hg.cadlag r.2).1
    · exact le_rfl
  constructor
  · intro h
    have h2 := (_root_.hasSum_zero : HasSum (fun _ : jumps g => (0 : ℝ)) 0).unique (h1.congr_fun fun r => ?_)
    · linarith
    · split_ifs with h3
      · rcases h r r.2 with h4 | h4
        · exact h4.symm
        · exfalso
          have hj : 0 < jump g r := r.2
          have h5 := hg.fall r r.2 (t - r) (tsub_pos_of_lt h3)
          rw [add_tsub_cancel_of_le h3.le] at h5
          rw [height_after h3.le] at h4
          have h6 : max (infOn g r t - Function.leftLim g r) 0 < jump g r := max_lt (by unfold jump; linarith) hj
          exact h6.ne h4
      · rfl
  · intro h v hv
    rw [h, sub_self] at h1
    have h2 := congrFun ((hasSum_zero_iff_of_nonneg h0).1 h1) ⟨v, hv⟩
    rcases lt_trichotomy v t with h3 | rfl | h3
    · left; simpa [h3] using h2
    · right; exact height_self hv
    · left; exact height_before h3

end MoT.S35S2
