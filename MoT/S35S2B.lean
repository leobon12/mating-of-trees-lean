import MoT.S35S2A

/-!
# Piece 35.S2, part B: the height of `y` above its minimum, and the fibres at positive times (deterministic)

* `total`: `y_t - inf_{[0,t]} y` is the sum of the swept parts of the circles in progress and of the passed part of the bead in progress.
* `fibre_pos`: for `t < t'` the looptree distance is zero iff `y_t = y_{t'} = inf_{[t,t')} y`.
* `pinch_iff`: `y` is at its minimum iff the contour is at a pinch: on no open circle and on no open glued bank.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S2

open MoT.Lev MoT.S33J1

variable {x y : ℝ≥0 → ℝ} {J : Set ℕ} {lo hi d : ℕ → ℝ} {v t t' : ℝ≥0} {i j : ℕ}

/-- The parts of all pieces at the time `t`. -/
def part (x : ℝ≥0 → ℝ) (J : Set ℕ) (lo hi : ℕ → ℝ) (t : ℝ≥0) : (jumps x) ⊕ J → ℝ :=
  Sum.elim (fun v => swept x v t) fun i => passed x lo hi i t

theorem swept_zero (h : height x v t = 0) : swept x v t = 0 := by unfold swept; rw [h]; simp

namespace Reads

variable (R : Reads x y J lo hi d)
include R

theorem part_nonneg (k : (jumps x) ⊕ J) : 0 ≤ part x J lo hi t k := by
  rcases k with v | i
  · exact R.swept_nonneg v.2
  · exact passed_nonneg

theorem time_mono {i j : ℕ} (hi' : i ∈ J) (hj : j ∈ J) (h : lineTime x (hi j) < lineTime x (hi i)) : hi j < hi i := by
  by_contra h1
  rcases (not_lt.1 h1).eq_or_lt with h2 | h2
  · rw [h2] at h; exact lt_irrefl _ h
  · exact lt_asymm h (S35S3A.line_strict R.good (R.hi_nonneg hi') h2)

theorem inf_at (hj : j ∈ J) (h : t ≤ lineTime x (hi j)) : infOn y t (lineTime x (hi j)) = y (lineTime x (hi j)) := by
  refine le_antisymm (inf_le R.cadlag ⟨h, le_rfl⟩) (le_csInf ⟨_, t, ⟨le_rfl, h⟩, rfl⟩ ?_)
  rintro _ ⟨w, hw, rfl⟩
  rcases hw.2.lt_or_eq with h1 | h1
  · linarith [R.bead_min j hj w h1, R.d_pos j hj]
  · rw [h1]

/-- **The height above the minimum.** -/
theorem total (t : ℝ≥0) : HasSum (part x J lo hi t) (y t - infOn y 0 t) := by
  obtain ⟨j, hj, hj1, _⟩ := R.dense (lineCoord x t) (lineCoord x t + 1) (coord_nonneg R.good t) (by linarith)
  have hjt := (R.line_lt hj).1 hj1
  set T := lineTime x (hi j) with hT
  let ρ : (jumps x) ⊕ J → ℝ≥0 := Sum.elim (fun v => circleTime x v 0) fun i => lineTime x (hi i)
  have hρ : Function.Injective ρ := by
    rintro (v | i) (w | k) h
    · exact congrArg Sum.inl (Subtype.ext (R.circle_inj v v.2 w w.2 h))
    · exact absurd h (R.apart v v.2 k k.2)
    · exact absurd h.symm (R.apart w w.2 i i.2)
    · exact congrArg Sum.inr (Subtype.ext (R.bead_inj i i.2 k k.2 h))
  have h1 : HasSum ({r : ℝ≥0 | t < r ∧ r ≤ T ∧ jump y r < 0}.indicator fun r => gapLen y r t) (y t - infOn y t T) :=
    hasSum_subtype_iff_indicator.1 (R.sumd t T hjt.le)
  have h2 := (hρ.hasSum_iff (fun r hr => by
    refine indicator_of_notMem (fun h => hr ?_) _
    rcases R.only r h.2.2 with ⟨v, hv, h3⟩ | ⟨i, hi', h3⟩
    · exact ⟨.inl ⟨v, hv⟩, h3.symm⟩
    · exact ⟨.inr ⟨i, hi'⟩, h3.symm⟩)).2 h1
  -- the real banks which are completed between `t` and `T`
  have h3 := (R.removed T).sub (R.removed t)
  have h4 : HasSum ((Sum.elim (fun _ => 0) fun i : J => if t < lineTime x (hi i) ∧ lineTime x (hi i) ≤ T then d i else 0 :
      (jumps x) ⊕ J → ℝ)) (-infOn y 0 T - -infOn y 0 t) := by
    refine (Sum.inr_injective.hasSum_iff fun k hk => ?_).1 ?_
    · rcases k with v | i
      · rfl
      · exact absurd ⟨i, rfl⟩ hk
    · refine ((Subtype.val_injective.hasSum_iff (f := fun i : ℕ => ({i | i ∈ J ∧ lineTime x (hi i) ≤ T}.indicator d i -
        {i | i ∈ J ∧ lineTime x (hi i) ≤ t}.indicator d i)) fun k hk => ?_).2 h3).congr_fun fun i => ?_
      · have hk : k ∉ J := fun h => hk ⟨⟨k, h⟩, rfl⟩
        simp only [indicator_of_notMem (fun h : k ∈ {i | i ∈ J ∧ lineTime x (hi i) ≤ T} => hk h.1),
          indicator_of_notMem (fun h : k ∈ {i | i ∈ J ∧ lineTime x (hi i) ≤ t} => hk h.1), sub_zero]
      · obtain ⟨i, hi'⟩ := i
        simp only [Function.comp_apply, Sum.elim_inr, indicator, mem_ofPred_eq, hi', true_and]
        rcases lt_or_ge t (lineTime x (hi i)) with a | a
        · rw [ite_eq_right (not_le.2 a), sub_zero]
          simp only [a, true_and]
        · rw [ite_eq_left a, ite_eq_left (a.trans hjt.le), sub_self, ite_eq_right fun h => not_lt.2 a h.1]
  have h5 := h2.sub h4
  have e : y t - infOn y t T - (-infOn y 0 T - -infOn y 0 t) = y t - infOn y 0 t := by
    rw [R.inf_at hj hjt.le, R.inf_at hj zero_le]; ring
  rw [e] at h5
  refine h5.congr_fun fun k => ?_
  rcases k with ⟨v, hv⟩ | ⟨i, hi'⟩
  · show swept x v t = indicator _ _ (circleTime x v 0) - 0
    rw [sub_zero]
    by_cases hm : t < circleTime x v 0 ∧ circleTime x v 0 ≤ T
    · rw [indicator_of_mem, R.gap_circle hv hm.1]
      exact ⟨hm.1, hm.2, by rw [R.circle_jump v hv]; exact neg_lt_zero.2 hv⟩
    · rw [indicator_of_notMem fun h => hm ⟨h.1, h.2.1⟩]
      refine swept_zero ?_
      rcases le_or_gt (circleTime x v 0) t with a | a
      · exact R.height_done hv a
      · rcases lt_or_ge t v with b | b
        · exact height_before b
        · exfalso
          have c : T < circleTime x v 0 := not_le.1 fun h => hm ⟨a, h⟩
          have h6 := (R.pass0 hv).above T ⟨b.trans hjt.le, c⟩
          rw [(S31B4.line_time R.good (R.hi_nonneg hj)).1] at h6
          have h7 : infOn x 0 t ≤ Function.leftLim x v :=
            (inf_anti R.good.cadlag zero_le b).trans (le_left R.good.cadlag (jump_pos hv) fun q hq => inf_le R.good.cadlag ⟨hq.1, hq.2.le⟩)
          unfold lineCoord at hj1
          linarith
  · show passed x lo hi i t = indicator _ _ (lineTime x (hi i)) - ite _ _ _
    by_cases hm : t < lineTime x (hi i) ∧ lineTime x (hi i) ≤ T
    · rw [indicator_of_mem, R.gap_bead hi' hm.1, ite_eq_left hm]
      · ring
      · exact ⟨hm.1, hm.2, by rw [R.bead_jump i hi']; linarith [R.d_pos i hi', R.lo_lt i hi']⟩
    · rw [indicator_of_notMem fun h => hm ⟨h.1, h.2.1⟩, ite_eq_right hm, sub_zero]
      unfold passed
      split_ifs with a
      · have c : T < lineTime x (hi i) := not_le.1 fun h => hm ⟨a, h⟩
        have h6 := R.time_mono hi' hj c
        rcases R.disj i hi' j hj (fun h => by subst h; exact lt_irrefl _ h6) with h7 | h7
        · linarith [R.lo_lt j hj]
        · exact max_eq_right (by linarith)
      · rfl

/-- Without a bead between two times the minimum is the same. -/
theorem same_min (h : t ≤ t') (hn : ∀ i ∈ J, t < lineTime x (hi i) → t' < lineTime x (hi i)) : infOn y 0 t' = infOn y 0 t := by
  have h1 : {i | i ∈ J ∧ lineTime x (hi i) ≤ t'} = {i | i ∈ J ∧ lineTime x (hi i) ≤ t} := by
    ext i
    exact ⟨fun h2 => ⟨h2.1, not_lt.1 fun h3 => not_le.2 (hn i h2.1 h3) h2.2⟩, fun h2 => ⟨h2.1, h2.2.trans h⟩⟩
  have h2 := R.removed t'
  rw [h1] at h2
  linarith [h2.unique (R.removed t)]

omit R in
theorem flat (hx : IsCadlag x) {s : ℝ≥0} {a : ℝ} (hs : s ≤ t) (h : t ≤ t') (h1 : infOn x s t ≤ a) (h2 : ∀ q ∈ Icc t t', a ≤ x q) : infOn x s t' = infOn x s t := by
  refine le_antisymm (inf_anti hx hs h) (le_csInf ⟨_, s, ⟨le_rfl, hs.trans h⟩, rfl⟩ ?_)
  rintro _ ⟨q, hq, rfl⟩
  rcases le_total q t with h3 | h3
  · exact inf_le hx ⟨hq.1, h3⟩
  · exact h1.trans (h2 q ⟨h3, hq.2⟩)

omit R in
theorem inf_le_left (hx : IsCadlag x) (t : ℝ≥0) : infOn x 0 t ≤ Function.leftLim x t := by
  rcases eq_or_ne t 0 with rfl | h
  · rw [leftLim_eq_of_eq_bot _ (by simp)]; exact inf_le hx ⟨le_rfl, le_rfl⟩
  · exact le_left hx (pos_iff_ne_zero.2 h) fun q hq => inf_le hx ⟨hq.1, hq.2.le⟩

/-- **Between two times at one point of the looptree** all parts are at least what they are at that point. -/
theorem rise (h : t < t') (h0 : Function.leftLim x t = Function.leftLim x t') (h1 : Function.leftLim x t' = infOn x t t') :
    (∀ q ∈ Icc t t', infOn y 0 q = infOn y 0 t ∧ ∀ k, part x J lo hi t k ≤ part x J lo hi q k) ∧
      ∀ k, part x J lo hi t' k = part x J lo hi t k := by
  have hx := R.good.cadlag
  have ha : ∀ q ∈ Icc t t', Function.leftLim x t ≤ x q := fun q hq => by rw [h0, h1]; exact inf_le hx hq
  have hb : ∀ q ∈ Icc t t', lineCoord x q = lineCoord x t := fun q hq => by
    unfold lineCoord
    rw [flat hx zero_le hq.1 (inf_le_left hx t) fun r hr => ha r ⟨hr.1, hr.2.trans hq.2⟩]
  have hn : ∀ q ∈ Icc t t', ∀ i ∈ J, t < lineTime x (hi i) → q < lineTime x (hi i) := fun q hq i hi' h2 => by
    rw [← R.line_lt hi', hb q hq, R.line_lt hi']; exact h2
  have hp : ∀ q ∈ Icc t t', ∀ i ∈ J, passed x lo hi i q = passed x lo hi i t := fun q hq i hi' => by
    unfold passed
    rw [hb q hq]
    by_cases h2 : t < lineTime x (hi i)
    · rw [ite_eq_left h2, ite_eq_left (hn q hq i hi' h2)]
    · rw [ite_eq_right h2, ite_eq_right fun h3 => h2 (hq.1.trans_lt h3)]
  have hold : ∀ v < t, ∀ q ∈ Icc t t', height x v q = height x v t := fun v hv q hq => by
    rw [height_after hv.le, height_after (hv.le.trans hq.1), flat hx hv.le hq.1 (le_left hx hv fun r hr => inf_le hx ⟨hr.1, hr.2.le⟩)
      fun r hr => ha r ⟨hr.1, hr.2.trans hq.2⟩]
  refine ⟨fun q hq => ⟨R.same_min hq.1 (hn q hq), ?_⟩, ?_⟩
  · rintro (⟨v, hv⟩ | ⟨i, hi'⟩)
    · show swept x v t ≤ swept x v q
      rcases lt_trichotomy v t with h2 | rfl | h2
      · unfold swept; rw [hold v h2 q hq]
      · refine le_trans (le_of_eq ?_) (R.swept_nonneg hv)
        unfold swept; rw [height_self hv]; simp
      · rw [swept_zero (height_before h2)]; exact R.swept_nonneg hv
    · exact (hp q hq i hi').ge
  · rintro (⟨v, hv⟩ | ⟨i, hi'⟩)
    · show swept x v t' = swept x v t
      rcases lt_trichotomy v t with h2 | rfl | h2
      · unfold swept; rw [hold v h2 t' ⟨h.le, le_rfl⟩]
      · have e1 : height x v t' = 0 := by rw [height_after h.le, ← h1, h0]; simp
        rw [swept_zero e1]
        unfold swept; rw [height_self hv]; simp
      · rw [swept_zero (height_before h2)]
        rcases lt_trichotomy v t' with h3 | rfl | h3
        · refine swept_zero ?_
          rw [height_after h3.le]
          refine max_eq_right (sub_nonpos.2 ?_)
          have h4 : infOn x v t' ≤ Function.leftLim x t' := le_left hx h3 fun r hr => inf_le hx ⟨hr.1, hr.2.le⟩
          have h5 : Function.leftLim x t ≤ Function.leftLim x v := le_left hx h2 fun r hr => ha r ⟨hr.1, hr.2.le.trans h3.le⟩
          linarith
        · unfold swept; rw [height_self hv]; simp
        · exact swept_zero (height_before h3)
    · exact hp t' ⟨h.le, le_rfl⟩ i hi'

/-- The value at the disconnection of a circle is the one at its first encounter, and lies below all values between them. -/
theorem circle_dip (hv : v ∈ jumps x) (h1 : v < t) (h2 : t < circleTime x v 0) : y (circleTime x v 0) < y t := by
  have hx := R.good.cadlag
  have p0 := R.pass0 hv
  have h := R.lt_end hv
  set r := circleTime x v 0
  have e1 : infOn x v r = Function.leftLim x v := by rw [p0.inf_self hx, add_zero]
  have e2 : Function.leftLim x r = Function.leftLim x v := by
    refine le_antisymm ?_ (le_left hx h fun q hq => by simpa using p0.above q hq)
    have h3 : 0 ≤ x r - Function.leftLim x r := R.good.up r
    rw [p0.val] at h3; linarith
  obtain ⟨a, b⟩ := R.rise h e2.symm (e2.trans e1.symm)
  obtain ⟨m1, l1⟩ := a t ⟨h1.le, h2.le⟩
  obtain ⟨m2, -⟩ := a r ⟨h.le, le_rfl⟩
  have s1 := R.total v
  have s2 : HasSum (part x J lo hi v) (y r - infOn y 0 r) := (R.total r).congr_fun fun k => (b k).symm
  have hH := (R.inside hv h1.le).2 h2
  have s3 : y v - infOn y 0 v < y t - infOn y 0 t := by
    refine hasSum_lt (i := Sum.inl ⟨v, hv⟩) l1 ?_ s1 (R.total t)
    show swept x v v < swept x v t
    unfold swept
    rw [height_self hv, ite_eq_left hH, sub_self, ite_self]
    exact sub_pos.2 (R.height_lt hv h1)
  have := s1.unique s2
  linarith

/-- **The fibres at positive times.** -/
theorem fibre_pos (hc : IsLooptreeCore x) (h : t < t') : loopDist x t t' = 0 ↔ y t = y t' ∧ y t' = sInf (y '' Ico t t') := by
  constructor
  · intro h0
    obtain ⟨a1, a2⟩ := (hc.zero t t' h).1 h0
    obtain ⟨a, b⟩ := R.rise h a1 a2
    have e : y t = y t' := by
      have := (R.total t).unique ((R.total t').congr_fun fun k => (b k).symm)
      linarith [(a t' ⟨h.le, le_rfl⟩).1]
    refine ⟨e, ?_⟩
    rw [← e]
    suffices hL : y t ∈ lowerBounds (y '' Ico t t') from
      (IsLeast.csInf_eq ⟨mem_image_of_mem y (show t ∈ Ico t t' from ⟨le_rfl, h⟩), hL⟩).symm
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨m, l⟩ := a q ⟨hq.1, hq.2.le⟩
    linarith [hasSum_le l (R.total t) (R.total q)]
  · rintro ⟨e, he⟩
    have hlow : ∀ w, t < w → w ≤ t' → y t ≤ y w := fun w h1 h2 => by
      rcases h2.lt_or_eq with h3 | h3
      · rw [e, he]; exact csInf_le (R.bdd_ico t t') ⟨w, ⟨h1.le, h3⟩, rfl⟩
      · rw [h3, e]
    have hn : ∀ i ∈ J, t < lineTime x (hi i) → t' < lineTime x (hi i) := fun i hi' h1 => by
      by_contra h2
      linarith [hlow _ h1 (not_lt.1 h2), R.bead_min i hi' t h1, R.d_pos i hi']
    have hcirc : ∀ v ∈ jumps x, v < t → 0 < height x v t → 0 < height x v t' := fun v hv h1 h2 => by
      have h3 := (R.inside hv h1.le).1 h2
      refine (R.inside hv (h1.le.trans h.le)).2 ?_
      by_contra h4
      exact absurd (hlow _ h3 (not_lt.1 h4)) (not_le.2 (R.circle_dip hv h1 h3))
    have hbm := coord_mono R.good.cadlag h.le
    have hle : ∀ k, part x J lo hi t k ≤ part x J lo hi t' k := by
      rintro (⟨v, hv⟩ | ⟨i, hi'⟩)
      · show swept x v t ≤ swept x v t'
        rcases lt_trichotomy v t with h2 | rfl | h2
        · by_cases h3 : 0 < height x v t
          · unfold swept
            rw [ite_eq_left h3, ite_eq_left (hcirc v hv h2 h3)]
            linarith [height_anti R.good.cadlag h3 h.le]
          · refine le_trans (le_of_eq (ite_eq_right h3)) (R.swept_nonneg hv)
        · refine le_trans (le_of_eq ?_) (R.swept_nonneg hv)
          unfold swept; rw [height_self hv]; simp
        · rw [swept_zero (height_before h2)]; exact R.swept_nonneg hv
      · show passed x lo hi i t ≤ passed x lo hi i t'
        by_cases h1 : t < lineTime x (hi i)
        · unfold passed
          rw [ite_eq_left h1, ite_eq_left (hn i hi' h1)]
          exact max_le_max_right _ (by linarith)
        · exact le_trans (le_of_eq (ite_eq_right h1)) passed_nonneg
    have hM := R.same_min h.le hn
    have heq : ∀ k, part x J lo hi t k = part x J lo hi t' k := fun k => by
      refine (hle k).antisymm (not_lt.1 fun h1 => ?_)
      linarith [hasSum_lt hle h1 (R.total t) (R.total t')]
    have hb : lineCoord x t = lineCoord x t' := by
      refine hbm.antisymm (not_lt.1 fun h1 => ?_)
      obtain ⟨i, hi', i1, i2⟩ := R.dense _ _ (coord_nonneg R.good t) h1
      have h2 : passed x lo hi i t = passed x lo hi i t' := heq (.inr ⟨i, hi'⟩)
      have h3 := (R.line_lt hi').1 i1
      unfold passed at h2
      rw [ite_eq_left h3, ite_eq_left (hn i hi' h3), max_eq_left (a := lineCoord x t' - lo i) (by linarith)] at h2
      rcases max_choice (lineCoord x t - lo i) 0 with h4 | h4 <;> rw [h4] at h2 <;> linarith
    unfold loopDist
    rw [hb, sub_self, abs_zero, zero_add]
    refine (tsum_congr fun v => ?_).trans tsum_zero
    obtain ⟨v, hv⟩ := v
    have h1 : swept x v t = swept x v t' := heq (.inl ⟨v, hv⟩)
    have hl : 0 < jump x v := hv
    have m1 := height_mem R.good.cadlag hv (t := t)
    have m2 := height_mem R.good.cadlag hv (t := t')
    show circDist (jump x v) (height x v t) (height x v t') = 0
    unfold swept at h1
    unfold circDist
    split_ifs at h1 with a b b
    · rw [show height x v t = height x v t' by linarith]; simp [hl.le]
    · rw [le_antisymm (not_lt.1 b) m2.1, show height x v t = jump x v by linarith, sub_zero, abs_of_pos hl, sub_self]; exact min_eq_right hl.le
    · rw [le_antisymm (not_lt.1 a) m1.1, show height x v t' = jump x v by linarith, zero_sub, abs_neg, abs_of_pos hl, sub_self]; exact min_eq_right hl.le
    · rw [le_antisymm (not_lt.1 a) m1.1, le_antisymm (not_lt.1 b) m2.1]; simp [hl.le]

/-- **The pinches** are the times at which `y` is at its minimum. -/
theorem pinch_iff (t : ℝ≥0) : y t = infOn y 0 t ↔
    (∀ v ∈ jumps x, height x v t = 0 ∨ height x v t = jump x v) ∧ ∀ i ∈ J, lineCoord x t ≤ lo i ∨ hi i ≤ lineCoord x t := by
  have h1 : y t = infOn y 0 t ↔ ∀ k, part x J lo hi t k = 0 := by
    constructor
    · intro h
      have h2 := R.total t
      rw [h, sub_self] at h2
      exact fun k => congrFun ((hasSum_zero_iff_of_nonneg fun k => R.part_nonneg k).1 h2) k
    · intro h
      have h2 := (_root_.hasSum_zero : HasSum (fun _ : (jumps x) ⊕ J => (0 : ℝ)) 0).unique ((R.total t).congr_fun fun k => (h k).symm)
      linarith
  rw [h1, Sum.forall]
  refine and_congr ⟨fun h v hv => ?_, fun h v => ?_⟩ ⟨fun h i hi' => ?_, fun h i => ?_⟩
  · have h2 : swept x v t = 0 := h ⟨v, hv⟩
    unfold swept at h2
    split_ifs at h2 with h3
    · right; linarith
    · left; exact le_antisymm (not_lt.1 h3) (height_mem R.good.cadlag hv).1
  · obtain ⟨v, hv⟩ := v
    show swept x v t = 0
    rcases h v hv with h2 | h2
    · exact swept_zero h2
    · unfold swept; rw [h2]; simp
  · have h2 : passed x lo hi i t = 0 := h ⟨i, hi'⟩
    unfold passed at h2
    split_ifs at h2 with h3
    · left; linarith [le_max_left (lineCoord x t - lo i) 0]
    · right; exact not_lt.1 fun h4 => h3 ((R.line_lt hi').1 h4)
  · obtain ⟨i, hi'⟩ := i
    show passed x lo hi i t = 0
    unfold passed
    split_ifs with h3
    · rcases h i hi' with h2 | h2
      · exact max_eq_right (by linarith)
      · exact absurd ((R.line_lt hi').2 h3) (not_lt.2 h2)
    · rfl

end Reads

end MoT.S35S2
